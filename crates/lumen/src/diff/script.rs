use std::collections::{BTreeMap, BTreeSet};

use crate::abc::decomp::inspection::{BodyState, Owner};
use crate::action::decomp::{self, uninit::Uninitialized};
use crate::export::inspection::{InputId, InputView, PackId, Selection};
use crate::export::Exporter;
use crate::Swf;

use super::ast::{self, AstBody};
use super::index::scripts::{self as script_index, As2Entry, As3Index, MethodEntry, PackEntry, PackKey, UnitKey};
use super::line_diff::diff_lines;
use super::match_::{self, Pair, ScriptFingerprint};
use super::pcode_norm::{as2_fingerprint, format_as2_pcode, pcode_similarity_bps};
use super::{
    matches_filter, CodeViewDiff, CodeViewKind, DiffOptions, DiffReport, FallbackReason, FieldChange, ScriptChange, ScriptDiff,
    ScriptLanguage, ScriptMode, SemanticVerdict, TextHunk, UnitDiff,
};

pub(super) fn diff_scripts(old: &Swf, new: &Swf, opts: &DiffOptions, parallel: bool, report: &mut DiffReport) {
    diff_as3(old, new, opts, parallel, report);
    diff_as2(old, new, opts, parallel, report);
}

fn join<A: Send, B: Send>(parallel: bool, a: impl FnOnce() -> A + Send, b: impl FnOnce() -> B + Send) -> (A, B) {
    if parallel {
        rayon::join(a, b)
    } else {
        (a(), b())
    }
}

impl<'a, K> Pair<'a, K> {
    fn keys(&self) -> (Option<&'a K>, Option<&'a K>) {
        match *self {
            Self::Same(key) => (Some(key), Some(key)),
            Self::Renamed(old, new, _) => (Some(old), Some(new)),
            Self::Removed(old) => (Some(old), None),
            Self::Added(new) => (None, Some(new)),
        }
    }
}

fn diff_as3(old: &Swf, new: &Swf, opts: &DiffOptions, parallel: bool, report: &mut DiffReport) {
    // Diagnostic locations are part of the report. Use stable side IDs across diff runs.
    let (old, new) = join(
        parallel,
        || As3Index::build(old, opts, InputId(0)),
        || As3Index::build(new, opts, InputId(1)),
    );
    script_index::record_incomplete_scripts(&old, &new, report);
    let pairs = match_::align(
        &old.packs,
        &new.packs,
        opts.rename_threshold_bps,
        |pack| old.abc(pack).map_or_else(ScriptFingerprint::default, |abc| pack.fingerprint(abc)),
        |pack| new.abc(pack).map_or_else(ScriptFingerprint::default, |abc| pack.fingerprint(abc)),
        |a, b| a.kind.is_some() && a.kind == b.kind,
    );
    let pairs: Vec<_> = pairs
        .into_iter()
        .filter(|pair| {
            let (a, b) = pair.keys();
            a.into_iter().chain(b).any(|key| matches_filter(opts, &key.display()))
        })
        .collect();
    let (mut old_requests, mut new_requests) = (BTreeMap::new(), BTreeMap::new());
    for pair in &pairs {
        let (a, b) = pair.keys();
        let (a_pack, b_pack) = (a.map(|key| &old.packs[key]), b.map(|key| &new.packs[key]));
        for key in changed_units(a_pack, b_pack) {
            if let Some((name, _)) = a.zip(a_pack).filter(|(_, pack)| pack.units.contains_key(key)) {
                old_requests.entry(name).or_insert_with(BTreeSet::new).insert(key);
            }
            if let Some((name, _)) = b.zip(b_pack).filter(|(_, pack)| pack.units.contains_key(key)) {
                new_requests.entry(name).or_insert_with(BTreeSet::new).insert(key);
            }
        }
    }
    let (mut old_code, mut new_code) = join(
        parallel,
        || as3_code(&old, &old_requests, opts),
        || as3_code(&new, &new_requests, opts),
    );
    let (mut old_ast, mut new_ast) = join(
        parallel,
        || inspect(old.inventory, &old_code, opts, "old"),
        || inspect(new.inventory, &new_code, opts, "new"),
    );
    report.warnings.append(&mut old_ast.warnings);
    report.warnings.append(&mut new_ast.warnings);

    for pair in pairs {
        let (old_key, new_key) = pair.keys();
        let a = old_key.map(|key| &old.packs[key]);
        let b = new_key.map(|key| &new.packs[key]);
        let mut units = Vec::new();
        for key in changed_units(a, b) {
            let a = a.zip(old_key).and_then(|(pack, pack_key)| take_unit(pack, pack_key, key, &mut old_code, &mut old_ast.bodies));
            let b = b.zip(new_key).and_then(|(pack, pack_key)| take_unit(pack, pack_key, key, &mut new_code, &mut new_ast.bodies));
            if let Some(unit) = compare_unit(a.as_ref(), b.as_ref(), opts, report) {
                units.push(unit);
            }
        }
        units.sort_by(|a, b| a.name.cmp(&b.name));
        let structure = structure_changes(a.map(|p| &p.structure), b.map(|p| &p.structure));
        let key = new_key.or(old_key).expect("aligned script key").display();
        let change = match pair {
            Pair::Same(_) if structure.is_empty() && units.is_empty() => continue,
            Pair::Same(_) => ScriptChange::Modified { structure, units },
            Pair::Renamed(old_key, _, similarity_bps) => ScriptChange::Renamed {
                old_key: old_key.display(),
                new_key: key.clone(),
                similarity_bps,
                structure,
                units,
            },
            Pair::Added(_) => ScriptChange::Added {
                hunks: pack_hunks(structure, units, true, opts),
            },
            Pair::Removed(_) => ScriptChange::Removed {
                hunks: pack_hunks(structure, units, false, opts),
            },
        };
        record(key, ScriptLanguage::As3, change, report);
    }
}

fn changed_units<'a>(a: Option<&'a PackEntry>, b: Option<&'a PackEntry>) -> impl Iterator<Item = &'a UnitKey> {
    let keys: BTreeSet<_> = a.into_iter().chain(b).flat_map(|pack| pack.units.keys()).collect();
    keys.into_iter().filter(move |key| {
        let a = a.and_then(|pack| pack.units.get(key));
        let b = b.and_then(|pack| pack.units.get(key));
        match a.zip(b) {
            Some((a, b)) => {
                a.raw_digest != b.raw_digest || a.signature != b.signature || a.metadata != b.metadata || a.has_body != b.has_body
            }
            None => true,
        }
    })
}

fn structure_changes(a: Option<&BTreeMap<String, String>>, b: Option<&BTreeMap<String, String>>) -> Vec<FieldChange> {
    let keys: BTreeSet<_> = a.into_iter().chain(b).flat_map(BTreeMap::keys).collect();
    keys.into_iter()
        .filter_map(|key| {
            let old = a.and_then(|a| a.get(key));
            let new = b.and_then(|b| b.get(key));
            (old != new).then(|| FieldChange {
                field: key.clone(),
                old: old.cloned().unwrap_or_default(),
                new: new.cloned().unwrap_or_default(),
            })
        })
        .collect()
}

type PackCode<'a> = BTreeMap<&'a PackKey, (PackId, BTreeMap<UnitKey, Code>)>;

fn as3_code<'a>(index: &As3Index<'_>, requests: &BTreeMap<&'a PackKey, BTreeSet<&UnitKey>>, opts: &DiffOptions) -> PackCode<'a> {
    requests.iter().filter_map(|(&name, keys)| {
            let pack = &index.packs[name];
            let abc = index.abc(pack)?;
            let units = keys
                .iter()
                .map(|&key| {
                    let unit = &pack.units[key];
                    let raw = script_index::as3_pcode(abc, unit, true);
                    let normalized = if opts.strict {
                        Vec::new()
                    } else {
                        script_index::as3_pcode(abc, unit, false)
                    };
                    (key.clone(), Code { raw, normalized })
                })
                .collect();
            Some((name, (pack.id, units)))
        })
        .collect()
}

type PackBodies = BTreeMap<PackId, Vec<(Owner, AstBody)>>;

struct Inspection {
    bodies: PackBodies,
    warnings: Vec<String>,
}

fn inspect(inventory: InputView<'_>, requests: &PackCode<'_>, opts: &DiffOptions, side: &str) -> Inspection {
    let warnings = |diagnostics: &[crate::export::inspection::Diagnostic]| {
        diagnostics
            .iter()
            .map(|d| format!("{side} {:?}: {}", d.location, d.message))
            .collect()
    };
    if requests.is_empty() || (opts.strict && opts.script_mode == ScriptMode::Pcode) {
        return Inspection {
            bodies: BTreeMap::new(),
            warnings: warnings(inventory.diagnostics()),
        };
    }
    let requested: BTreeSet<_> = requests.values().map(|(id, _)| *id).collect();
    let swf = inventory.swf();
    let outcome = Exporter::with_deobfuscate(swf, opts.deobfuscate).inspect_as3_inventory(
        inventory,
        |view| Selection::only(view.packs().map(|pack| pack.id()).filter(|id| requested.contains(id))),
        |_, pack| ast::as3_bodies(pack, opts.strict),
    );
    Inspection {
        bodies: outcome.packs.into_iter().filter_map(|pack| Some((pack.id, pack.value?))).collect(),
        warnings: warnings(&outcome.diagnostics),
    }
}

fn take_unit<'a>(pack: &'a PackEntry, pack_key: &PackKey, key: &UnitKey, code: &mut PackCode<'_>, ast: &mut PackBodies) -> Option<Unit<'a>> {
    let MethodEntry {
        owner,
        name,
        signature,
        metadata,
        raw_digest,
        has_body,
        ..
    } = pack.units.get(key)?;
    let code = code.get_mut(pack_key)?.1.remove(key)?;
    let ast = ast.get_mut(&pack.id).and_then(|bodies| {
        let i = bodies.iter().position(|(candidate, _)| candidate == owner)?;
        Some(bodies.swap_remove(i).1)
    });
    Some(Unit {
        name,
        signature,
        metadata,
        digest: *raw_digest,
        has_body: *has_body,
        code,
        ast,
    })
}

struct Code {
    raw: Vec<String>,
    normalized: Vec<String>,
}

struct Unit<'a> {
    name: &'a str,
    signature: &'a str,
    metadata: &'a str,
    digest: [u8; 32],
    has_body: bool,
    code: Code,
    ast: Option<AstBody>,
}

impl Unit<'_> {
    fn state(&self) -> BodyState {
        self.ast
            .as_ref()
            .map_or(if self.has_body { BodyState::InFlight } else { BodyState::Ok }, |ast| ast.state)
    }

    fn source(&self, raw: bool) -> &[String] {
        self.ast.as_ref().map_or(&[], |ast| if raw { &ast.lines } else { &ast.normalized })
    }

    fn lines(&self, kind: CodeViewKind, raw_source: bool) -> Vec<String> {
        let mut lines = Vec::new();
        if !self.signature.is_empty() {
            lines.push(format!("signature {}", self.signature));
        }
        if !self.metadata.is_empty() {
            lines.push(format!("metadata {}", self.metadata));
        }
        match kind {
            CodeViewKind::As if self.ast.is_none() && self.has_body => lines.push("// ActionScript unavailable".into()),
            CodeViewKind::As => lines.extend_from_slice(self.source(raw_source)),
            CodeViewKind::RawPcode => lines.extend_from_slice(&self.code.raw),
            CodeViewKind::NormalizedPcode => lines.extend_from_slice(&self.code.normalized),
        }
        lines
    }
}

fn fallback(old: Option<&Unit<'_>>, new: Option<&Unit<'_>>) -> Option<FallbackReason> {
    let old = old.map_or(BodyState::Ok, Unit::state);
    let new = new.map_or(BodyState::Ok, Unit::state);
    if old == BodyState::PrintPanic || new == BodyState::PrintPanic {
        return Some(FallbackReason::PrintPanic);
    }
    match (old == BodyState::Ok, new == BodyState::Ok) {
        (true, true) => None,
        (false, true) => Some(FallbackReason::OldDegraded),
        (true, false) => Some(FallbackReason::NewDegraded),
        (false, false) => Some(FallbackReason::BothDegraded),
    }
}

fn compare_unit(old: Option<&Unit<'_>>, new: Option<&Unit<'_>>, opts: &DiffOptions, report: &mut DiffReport) -> Option<UnitDiff> {
    let name = new.or(old)?.name.to_owned();
    let degradation = fallback(old, new);
    let verdict = match (old, new) {
        (Some(a), Some(b)) => {
            let signature = a.signature != b.signature;
            let metadata = a.metadata != b.metadata;
            let code_changed = if opts.strict {
                a.code.raw != b.code.raw
            } else {
                !equivalent(a, b, degradation.is_none())
            };
            let body = a.has_body != b.has_body || (a.digest != b.digest && code_changed);
            if signature || metadata || body {
                SemanticVerdict::Changed { signature, metadata, body }
            } else if a.digest != b.digest {
                if !opts.show_cosmetic {
                    report.summary.cosmetic_suppressed += 1;
                    return None;
                }
                SemanticVerdict::CosmeticOnly
            } else {
                return None;
            }
        }
        (None, Some(_)) => SemanticVerdict::Added,
        (Some(_), None) => SemanticVerdict::Removed,
        (None, None) => return None,
    };
    let cosmetic = verdict == SemanticVerdict::CosmeticOnly;
    let degraded_auto = opts.script_mode == ScriptMode::Auto && degradation.is_some();
    let pcode = if opts.strict || (cosmetic && !degraded_auto) {
        CodeViewKind::RawPcode
    } else {
        CodeViewKind::NormalizedPcode
    };
    let needs_raw_view = (opts.strict || cosmetic)
        && old
            .zip(new)
            .is_some_and(|(a, b)| a.source(true) == b.source(true) && a.digest != b.digest);
    let (kinds, fallback) = match opts.script_mode {
        ScriptMode::As => (vec![CodeViewKind::As], None),
        ScriptMode::Pcode => (vec![pcode], None),
        ScriptMode::Both => (vec![CodeViewKind::As, pcode], None),
        ScriptMode::Auto if degradation.is_some() || needs_raw_view => (vec![pcode], degradation),
        ScriptMode::Auto => (vec![CodeViewKind::As], None),
    };
    report.summary.fallback_to_pcode += usize::from(fallback.is_some());
    let views = kinds
        .into_iter()
        .map(|kind| {
            let raw_source = opts.strict || cosmetic;
            let a = old.map_or_else(Vec::new, |unit| unit.lines(kind, raw_source));
            let b = new.map_or_else(Vec::new, |unit| unit.lines(kind, raw_source));
            let pcode_similarity_bps = if kind == CodeViewKind::As && a != b && pcode_similarity_bps(&a, &b) < 7500 {
                old.zip(new).and_then(|(a, b)| {
                    let (a, b) = if opts.strict {
                        (&a.code.raw, &b.code.raw)
                    } else {
                        (&a.code.normalized, &b.code.normalized)
                    };
                    let score = pcode_similarity_bps(a, b);
                    (score >= 9000 && !a.is_empty() && !b.is_empty()).then_some(score)
                })
            } else {
                None
            };
            CodeViewDiff {
                kind,
                fallback,
                pcode_similarity_bps,
                hunks: diff_lines(&a, &b, opts.context_lines, None),
            }
        })
        .collect();
    Some(UnitDiff { name, verdict, views })
}

fn pack_hunks(structure: Vec<FieldChange>, units: Vec<UnitDiff>, added: bool, opts: &DiffOptions) -> Vec<TextHunk> {
    let lines: Vec<_> = structure
        .into_iter()
        .map(|field| format!("{}: {}", field.field, if added { field.new } else { field.old }))
        .collect();
    let (a, b) = if added { (&[][..], &lines[..]) } else { (&lines[..], &[][..]) };
    let mut hunks = diff_lines(a, b, opts.context_lines, Some("structure".into()));
    hunks.extend(unit_hunks(units));
    hunks
}

fn unit_hunks(units: Vec<UnitDiff>) -> impl Iterator<Item = TextHunk> {
    units.into_iter().flat_map(|unit| {
        unit.views.into_iter().flat_map(move |view| {
            let name = unit.name.clone();
            view.hunks.into_iter().map(move |mut hunk| {
                let kind = match view.kind {
                    CodeViewKind::As => "as",
                    CodeViewKind::NormalizedPcode => "normalized p-code",
                    CodeViewKind::RawPcode => "raw p-code",
                };
                let mut note = format!("{name} [{kind}]");
                if let Some(fallback) = view.fallback {
                    note.push_str(&format!(" (fallback: {fallback:?})"));
                }
                if let Some(extra) = hunk.header_note.take() {
                    note.push_str(&format!(" ({extra})"));
                }
                hunk.header_note = Some(note);
                hunk
            })
        })
    })
}

fn record(key: String, language: ScriptLanguage, change: ScriptChange, report: &mut DiffReport) {
    match &change {
        ScriptChange::Added { .. } => report.summary.added += 1,
        ScriptChange::Removed { .. } => report.summary.removed += 1,
        ScriptChange::Modified { .. } => report.summary.modified += 1,
        ScriptChange::Renamed { .. } => report.summary.renamed += 1,
    }
    report.scripts.push(ScriptDiff { key, language, change });
}

fn diff_as2(old: &Swf, new: &Swf, opts: &DiffOptions, parallel: bool, report: &mut DiffReport) {
    let (a, b) = join(
        parallel,
        || script_index::as2_index(old, opts.deobfuscate),
        || script_index::as2_index(new, opts.deobfuscate),
    );
    let fingerprint = |entry: &As2Entry, swf| {
        let actions = entry.source.actions_with(swf, opts.deobfuscate);
        let mut f = ScriptFingerprint::default();
        as2_fingerprint(&actions, &mut f.opcodes, &mut f.constants);
        f
    };
    let pairs = match_::align(
        &a,
        &b,
        opts.rename_threshold_bps,
        |entry| fingerprint(entry, old),
        |entry| fingerprint(entry, new),
        |a, b| a.kind == b.kind,
    );
    let (old_fields, new_fields) = (std::cell::OnceCell::new(), std::cell::OnceCell::new());
    for pair in pairs {
        let (old_key, new_key) = pair.keys();
        if !old_key.into_iter().chain(new_key).any(|key| matches_filter(opts, &key.display())) {
            continue;
        }
        let (a, b) = (old_key.map(|key| &a[key]), new_key.map(|key| &b[key]));
        if matches!(pair, Pair::Same(_)) && a.zip(b).is_some_and(|(a, b)| a.digest == b.digest) {
            continue;
        }
        let a = a.map(|entry| as2_unit(old, entry, &old_fields, opts));
        let b = b.map(|entry| as2_unit(new, entry, &new_fields, opts));
        let units: Vec<_> = compare_unit(a.as_ref(), b.as_ref(), opts, report).into_iter().collect();
        let key = new_key.or(old_key).expect("aligned script key").display();
        let change = match pair {
            Pair::Same(_) if units.is_empty() => continue,
            Pair::Same(_) => ScriptChange::Modified {
                structure: Vec::new(),
                units,
            },
            Pair::Renamed(a, _, similarity_bps) => ScriptChange::Renamed {
                old_key: a.display(),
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
        record(key, ScriptLanguage::As2, change, report);
    }
}

fn as2_unit<'a>(swf: &Swf, entry: &'a As2Entry, fields: &std::cell::OnceCell<Uninitialized>, opts: &DiffOptions) -> Unit<'a> {
    let source = &entry.source;
    let actions = source.actions_with(swf, opts.deobfuscate);
    let record = swf.tag(&source.tag).and_then(|tag| tag.body.get(source.start..source.end.min(tag.body.len())).map(|body| (source.start, body)));
    let ast = if opts.strict && opts.script_mode == ScriptMode::Pcode {
        None
    } else {
        let empty = Uninitialized::default();
        let names = crate::names::Names::new(swf);
        let uninit = if decomp::is_class_source(swf, &names, source) {
            fields.get_or_init(|| decomp::swf_uninitialized_with(swf, opts.deobfuscate))
        } else {
            &empty
        };
        Some(ast::as2_body(&actions, source, uninit, opts))
    };
    let code = Code {
        raw: format_as2_pcode(&actions, true, record),
        normalized: if opts.strict {
            Vec::new()
        } else {
            format_as2_pcode(&actions, false, record)
        },
    };
    Unit {
        name: source.header.as_deref().unwrap_or(&source.export_name),
        signature: source.header.as_deref().unwrap_or_default(),
        metadata: "",
        digest: entry.digest,
        has_body: true,
        code,
        ast,
    }
}

fn equivalent(a: &Unit<'_>, b: &Unit<'_>, ast_healthy: bool) -> bool {
    if a.code.normalized == b.code.normalized {
        return true;
    }
    // The source printer can omit these structures even when both bodies render successfully.
    let structural = |line: &String| {
        line.starts_with("activation ")
            || line.starts_with("referenced method ")
            || line.starts_with("catch ")
            || line.starts_with("Jump invalid-")
            || line.starts_with("If invalid-")
    };
    ast_healthy
        && a.source(false) == b.source(false)
        && a.code
            .normalized
            .iter()
            .filter(|line| structural(line))
            .eq(b.code.normalized.iter().filter(|line| structural(line)))
}
