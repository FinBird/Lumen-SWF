//! AS1/2 script diffing.
//!
//! AS1/2 has no class pack: each action block is its own unit, keyed by export path, and the
//! view is the rendered action list rather than a method body. The verdict rules are shared
//! with AS3 through `compare_unit`.

use super::*;

pub(super) fn diff_as2(
    old: &Swf,
    new: &Swf,
    id_map: &IdMap,
    opts: &DiffOptions,
    parallel: bool,
    report: &mut DiffReport,
) {
    let (a, b) = join(
        parallel,
        || script_index::as2_index(old, Side::Old, id_map, opts.deobfuscate, opts.show_non_semantic),
        || script_index::as2_index(new, Side::New, id_map, opts.deobfuscate, opts.show_non_semantic),
    );
    let fingerprint = |entry: &As2Entry, swf: &Swf| {
        let actions = entry.source.actions_with(swf, opts.deobfuscate);
        let mut f = ScriptFingerprint::default();
        as2_fingerprint(&actions, &mut f.opcodes, &mut f.constants);
        let lines = format_as2_pcode(&actions, false, as2_record(swf, entry));
        if !lines.is_empty() {
            let mut bytes = Vec::new();
            let mut out = CanonEncoder::new(&mut bytes, 7);
            if let Some(header) = &entry.source.header {
                out.byte(1);
                out.text(header);
            } else {
                out.byte(0);
            }
            out.u64(lines.len() as u64);
            for line in lines {
                out.text(&line);
            }
            f.exact = Some(bytes);
        }
        f
    };
    let pairs = align::align(
        &a,
        &b,
        opts.rename_threshold_bps,
        parallel,
        |_, entry| fingerprint(entry, old),
        |_, entry| fingerprint(entry, new),
        |a, b| a.kind == b.kind,
    );
    let old_names: OnceLock<Names> = OnceLock::new();
    let new_names: OnceLock<Names> = OnceLock::new();
    let old_fields: OnceLock<Uninitialized> = OnceLock::new();
    let new_fields: OnceLock<Uninitialized> = OnceLock::new();

    let active: Vec<_> = pairs
        .into_iter()
        .filter(|pair| {
            let (old_key, new_key) = pair.keys();
            if !old_key.into_iter().chain(new_key).any(|key| matches_filter(opts, &key.display())) {
                return false;
            }
            let (ae, be) = (old_key.map(|key| &a[key]), new_key.map(|key| &b[key]));
            !(matches!(pair, Pair::Same(_)) && ae.zip(be).is_some_and(|(x, y)| x.digest == y.digest))
        })
        .collect();

    struct As2Outcome {
        diff: Option<ScriptDiff>,
        non_semantic_suppressed: usize,
        fallback_to_pcode: usize,
    }

    let process = |pair: Pair<'_, script_index::As2Key>| -> As2Outcome {
        let (old_key, new_key) = pair.keys();
        let (ae, be) = (old_key.map(|key| &a[key]), new_key.map(|key| &b[key]));
        let a_unit = ae.map(|entry| as2_unit(old, entry, &old_names, &old_fields, opts));
        let b_unit = be.map(|entry| as2_unit(new, entry, &new_names, &new_fields, opts));
        let a_ref = a_unit.as_ref().map(UnitOwned::as_unit);
        let b_ref = b_unit.as_ref().map(UnitOwned::as_unit);
        let mut non_semantic_suppressed = 0usize;
        let mut fallback_to_pcode = 0usize;
        let body = BodyChange {
            raw: ae.zip(be).is_some_and(|(a, b)| a.digest != b.digest),
            normalized: None,
            metadata_drift: false,
        };
        let units: Vec<_> =
            compare_unit(a_ref.as_ref(), b_ref.as_ref(), body, opts, &mut non_semantic_suppressed, &mut fallback_to_pcode)
                .into_iter()
                .collect();
        let key = new_key.or(old_key).expect("aligned script key").display();
        let change = match pair {
            Pair::Same(_) if units.is_empty() => {
                return As2Outcome {
                    diff: None,
                    non_semantic_suppressed,
                    fallback_to_pcode,
                };
            }
            Pair::Same(_) => ScriptChange::Modified {
                structure: Vec::new(),
                units,
            },
            Pair::Renamed(ak, _, similarity_bps) => ScriptChange::Renamed {
                old_key: ak.display(),
                new_key: key.clone(),
                similarity_bps,
                structure: Vec::new(),
                units,
            },
            Pair::Added(_) => ScriptChange::Added {
                hunks: unit_hunks(units).collect(),
            },
            Pair::Removed(_) => ScriptChange::Removed {
                hunks: unit_hunks(units).collect(),
            },
        };
        As2Outcome {
            diff: Some(ScriptDiff {
                key,
                language: ScriptLanguage::As2,
                change,
                // AS2 frame events live in the timeline, not in `addFrameScript` calls.
                frame_event_shifts: Vec::new(),
            }),
            non_semantic_suppressed,
            fallback_to_pcode,
        }
    };

    let outcomes: Vec<As2Outcome> = if parallel && active.len() > 1 {
        active.into_par_iter().map(process).collect()
    } else {
        active.into_iter().map(process).collect()
    };

    for out in outcomes {
        report.summary.non_semantic_suppressed += out.non_semantic_suppressed;
        report.summary.fallback_to_pcode += out.fallback_to_pcode;
        if let Some(sd) = out.diff {
            // AS2 frame events live in the timeline, not in `addFrameScript` calls, so
            // there is never anything to pair.
            record(sd.key, sd.language, sd.change, Vec::new(), report);
        }
    }
}

pub(super) fn as2_record<'a>(swf: &'a Swf, entry: &As2Entry) -> Option<(usize, &'a [u8])> {
    let source = &entry.source;
    let tag = swf.tag(&source.tag)?;
    let bytes = tag.body.get(source.start..source.end.min(tag.body.len()))?;
    Some((source.start, bytes))
}

pub(super) fn as2_unit(
    swf: &Swf,
    entry: &As2Entry,
    names_cell: &OnceLock<Names>,
    fields: &OnceLock<Uninitialized>,
    opts: &DiffOptions,
) -> UnitOwned {
    let source = &entry.source;
    let actions = source.actions_with(swf, opts.deobfuscate);
    let record = as2_record(swf, entry);
    let ast = if opts.strict && opts.script_mode == ScriptMode::Pcode {
        None
    } else {
        let empty = Uninitialized::default();
        let names = names_cell.get_or_init(|| Names::new(swf));
        let uninit = if decomp::is_class_source(swf, names, source) {
            fields.get_or_init(|| decomp::swf_uninitialized_with(swf, opts.deobfuscate))
        } else {
            &empty
        };
        Some(ast::as2_body(&actions, source, uninit, opts))
    };
    let code = Code {
        raw: if opts.strict || opts.show_non_semantic {
            format_as2_pcode(&actions, true, record)
        } else {
            Vec::new()
        },
        normalized: if opts.strict {
            Vec::new()
        } else {
            format_as2_pcode(&actions, false, record)
        },
    };
    UnitOwned {
        name: source.header.as_deref().unwrap_or(&source.export_name).to_owned(),
        signature: source.header.as_deref().unwrap_or_default().to_owned(),
        metadata: String::new(),
        has_body: true,
        code,
        ast,
    }
}
