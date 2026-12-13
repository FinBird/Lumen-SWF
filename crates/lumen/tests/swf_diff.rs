use lumen::abc::decomp::BigStackPool;
use lumen::abc::{
    ns_kind, pool, Abc, Class, Exception, Instance, MethodBody, MethodInfo, Script, Trait,
    TraitData,
};
use lumen::diff::{
    diff_swfs, diff_swfs_with_pool, write_stat, write_unified, AssetChange, CodeViewKind, DiffKind,
    DiffOptions, DiffReport, FallbackReason, RenderOptions, ScriptChange, ScriptMode,
    SemanticVerdict, UnitDiff,
};
use lumen::export::Kind;
use lumen::tags::code;
use lumen::types::Rect;
use lumen::{Compression, SaveOptions, Swf, Tag};

fn swf(rate: f32, mut tags: Vec<Tag>) -> Swf {
    tags.extend([
        Tag::new(code::SHOW_FRAME, vec![]),
        Tag::new(code::END, vec![]),
    ]);
    let swf = Swf::new(
        10,
        Rect {
            x_min: 0,
            x_max: 800,
            y_min: 0,
            y_max: 600,
        },
        rate,
        1,
        tags,
    );
    let bytes = swf
        .save(&SaveOptions {
            compression: Compression::None,
            encrypt: false,
        })
        .unwrap();
    Swf::parse(&bytes).unwrap()
}

fn binary(id: u16, data: &[u8]) -> Tag {
    let mut body = id.to_le_bytes().to_vec();
    body.extend([0; 4]);
    body.extend_from_slice(data);
    Tag::new(code::DEFINE_BINARY_DATA, body)
}

fn export_name(id: u16, name: &str) -> Tag {
    let mut body = 1u16.to_le_bytes().to_vec();
    body.extend(id.to_le_bytes());
    body.extend_from_slice(name.as_bytes());
    body.push(0);
    Tag::new(code::EXPORT_ASSETS, body)
}

#[test]
fn compares_header_and_aligns_binary_assets_by_name_and_content() {
    let old = swf(
        24.0,
        vec![
            binary(3, b"same"),
            binary(7, b"old bytes"),
            export_name(7, "payload"),
        ],
    );
    let new = swf(
        30.0,
        vec![
            binary(4, b"same"),
            binary(8, b"new bytes"),
            export_name(8, "payload"),
        ],
    );
    let report = diff_swfs(&old, &new, &DiffOptions::default()).unwrap();
    assert!(
        report
            .header
            .iter()
            .any(|field| field.old == "24" && field.new == "30"),
        "{:?}",
        report.header
    );
    assert_eq!(report.summary.non_semantic_suppressed, 1);
    assert_eq!(report.assets.len(), 1);
    assert_eq!(report.assets[0].key, "payload");
    assert!(matches!(
        report.assets[0].change,
        AssetChange::Modified {
            old_id: Some(7),
            new_id: Some(8),
            ..
        }
    ));
    let opts = DiffOptions {
        kinds: [DiffKind::Export(Kind::BinaryData)].into(),
        show_non_semantic: true,
        ..Default::default()
    };
    let shown = diff_swfs(&old, &new, &opts).unwrap();
    assert!(shown.header.is_empty());
    assert!(shown.assets.iter().any(|asset| matches!(
        asset.change,
        AssetChange::IdShifted {
            old_id: 3,
            new_id: 4,
            ..
        }
    )));
}

fn method(abc: &mut Abc, bytes: &[u8]) -> usize {
    let method = abc.methods.len();
    abc.methods.push(MethodInfo {
        param_types: vec![],
        return_type: 0,
        name: 0,
        flags: 0,
        optional: vec![],
        param_names: vec![],
    });
    abc.body_of.push(Some(abc.bodies.len()));
    abc.bodies.push(MethodBody {
        method,
        max_stack: 4,
        max_regs: 4,
        init_scope_depth: 0,
        max_scope_depth: 2,
        code: bytes.to_vec(),
        exceptions: vec![],
        traits: vec![],
    });
    method
}

fn as3(class: &str, body: &[u8], reorder_methods: bool) -> Swf {
    let mut abc = Abc::empty();
    let early = reorder_methods.then(|| method(&mut abc, body));
    let script_init = method(&mut abc, &[0x47]);
    let cinit = method(&mut abc, &[0x47]);
    let iinit = method(&mut abc, &[0x47]);
    let run = early.unwrap_or_else(|| method(&mut abc, body));
    let package = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
    let name = pool::qname(&mut abc, package, class);
    let run_name = pool::qname(&mut abc, package, "run");
    abc.instances.push(Instance {
        name,
        super_name: 0,
        flags: 0,
        protected_ns: 0,
        interfaces: vec![],
        iinit,
        traits: vec![],
    });
    abc.classes.push(Class {
        cinit,
        traits: vec![Trait {
            name: run_name,
            attrs: 0,
            data: TraitData::Method {
                disp_id: 0,
                method: run,
            },
            metadata: vec![],
        }],
    });
    abc.scripts.push(Script {
        init: script_init,
        traits: vec![Trait {
            name,
            attrs: 0,
            data: TraitData::Class {
                slot_id: 0,
                class: 0,
            },
            metadata: vec![],
        }],
    });
    let mut bytes = vec![0; 5];
    bytes.extend(abc.to_bytes());
    swf(24.0, vec![Tag::new(code::DO_ABC2, bytes)])
}

fn scripts() -> DiffOptions {
    DiffOptions {
        kinds: [DiffKind::Export(Kind::Scripts)].into(),
        ..Default::default()
    }
}

fn only_unit(report: &DiffReport) -> &UnitDiff {
    assert_eq!(report.scripts.len(), 1, "{report:#?}");
    let ScriptChange::Modified { units, .. } = &report.scripts[0].change else {
        panic!("{report:#?}")
    };
    assert_eq!(units.len(), 1, "{report:#?}");
    &units[0]
}

#[test]
fn skips_relocated_method_indices_and_normalizes_registers_and_offsets() {
    let code = [0x24, 7, 0xd5, 0x10, 0, 0, 0, 0xd1, 0x48];
    let old = as3("Test", &code, false);
    let reordered = as3("Test", &code, true);
    let opts = scripts();
    let same = diff_swfs(&old, &reordered, &opts).unwrap();
    assert!(!same.has_differences(), "{same:#?}");
    assert_eq!(same.summary.non_semantic_suppressed, 0);

    let new_code = [0x02, 0x24, 7, 0xd6, 0x10, 1, 0, 0, 0x02, 0xd2, 0x48];
    let new = as3("Test", &new_code, true);
    let hidden = diff_swfs(&old, &new, &opts).unwrap();
    assert!(!hidden.has_differences(), "{hidden:#?}");
    assert_eq!(hidden.summary.non_semantic_suppressed, 1);

    let shown = diff_swfs(
        &old,
        &new,
        &DiffOptions {
            show_non_semantic: true,
            ..opts.clone()
        },
    )
    .unwrap();
    assert_eq!(only_unit(&shown).verdict, SemanticVerdict::NonSemantic);
    assert!(only_unit(&shown)
        .views
        .iter()
        .any(|view| !view.hunks.is_empty()));
    let strict = diff_swfs(
        &old,
        &new,
        &DiffOptions {
            script_mode: ScriptMode::Pcode,
            ..opts
        },
    )
    .unwrap();
    let unit = only_unit(&strict);
    assert_eq!(unit.name, "static run");
    assert_eq!(unit.views[0].kind, CodeViewKind::RawPcode);
    assert!(!unit.views[0].hunks.is_empty());
}

#[test]
fn auto_emits_actionscript_for_a_healthy_changed_body() {
    let old = as3("Test", &[0x24, 7, 0x48], false);
    let new = as3("Test", &[0x24, 8, 0x48], true);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    let unit = only_unit(&report);
    assert_eq!(unit.name, "static run");
    assert_eq!(
        unit.verdict,
        SemanticVerdict::Changed {
            signature: false,
            metadata: false,
            body: true
        }
    );
    assert_eq!(unit.views[0].kind, CodeViewKind::As);
    assert_eq!(unit.views[0].fallback, None);
    let mut text = Vec::new();
    write_unified(&report, &mut text, &RenderOptions::default()).unwrap();
    let text = String::from_utf8(text).unwrap();
    assert!(
        text.lines().any(|line| line
            .strip_prefix('-')
            .is_some_and(|s| s.trim() == "return 7;")),
        "{text}"
    );
    assert!(
        text.lines().any(|line| line
            .strip_prefix('+')
            .is_some_and(|s| s.trim() == "return 8;")),
        "{text}"
    );
}

#[test]
fn degraded_body_falls_back_and_parallel_text_is_identical() {
    let old = as3("Test", &[0x24, 7, 0x48], false);
    let new = as3("Test", &[0xd0, 0x30, 0x2d, 0x80], false);
    let opts = scripts();
    let one = BigStackPool::new(1, 32 << 20).unwrap();
    let four = BigStackPool::new(4, 32 << 20).unwrap();
    let report = diff_swfs_with_pool(&one, &old, &new, &opts).unwrap();
    let unit = only_unit(&report);
    assert_eq!(unit.views[0].kind, CodeViewKind::NormalizedPcode);
    assert_eq!(unit.views[0].fallback, Some(FallbackReason::NewDegraded));
    assert_eq!(report.summary.fallback_to_pcode, 1);
    for pool in [&one, &four, &four] {
        let repeated = diff_swfs_with_pool(pool, &old, &new, &opts).unwrap();
        assert_eq!(report, repeated);
        for render in [
            |r: &DiffReport, out: &mut Vec<u8>| write_unified(r, out, &RenderOptions::default()),
            |r: &DiffReport, out: &mut Vec<u8>| write_stat(r, out, &RenderOptions::default()),
        ] {
            let (mut a, mut b) = (Vec::new(), Vec::new());
            render(&report, &mut a).unwrap();
            render(&repeated, &mut b).unwrap();
            assert_eq!(a, b);
            assert!(!a.contains(&b'\r') && !a.contains(&0x1b));
        }
    }
    fn public_payload<T: Send + Sync + serde::Serialize>(_: &T) {}
    public_payload(&report);
}

#[test]
fn fuzzy_renames_can_be_disabled_and_filters_follow_both_names() {
    let old = as3("Before", &[0x24, 7, 0x48], false);
    let new = as3("After", &[0x24, 8, 0x48], true);
    let opts = DiffOptions {
        filter: Some("demo.Bef*".into()),
        ..scripts()
    };
    let paired = diff_swfs(&old, &new, &opts).unwrap();
    assert_eq!(paired.summary.renamed, 1, "{paired:#?}");
    assert!(
        matches!(&paired.scripts[0].change, ScriptChange::Renamed { old_key, new_key, similarity_bps: 10_000, .. } if old_key == "demo.Before" && new_key == "demo.After")
    );
    let split = diff_swfs(
        &old,
        &new,
        &DiffOptions {
            rename_threshold_bps: 0,
            ..scripts()
        },
    )
    .unwrap();
    assert_eq!(
        (
            split.summary.removed,
            split.summary.added,
            split.summary.renamed
        ),
        (1, 1, 0)
    );
}

#[test]
fn avm1_compares_all_reachable_pools_at_a_branch_merge() {
    let action = |code: u8, payload: &[u8]| {
        let mut record = vec![code];
        record.extend_from_slice(&(payload.len() as u16).to_le_bytes());
        record.extend_from_slice(payload);
        record
    };
    let pool = |value: &str| {
        let mut payload = vec![1, 0];
        payload.extend_from_slice(value.as_bytes());
        payload.push(0);
        action(0x88, &payload)
    };
    let movie = |alternate: &str| {
        let mut code = pool("first");
        code.extend(action(0x96, b" chooseAlt "));
        code.push(0x1c); // GetVariable
        let mut merge = action(0x96, &[8, 0]); // Push constant0
        merge.extend([0x26, 0x00]); // Trace; End
        let alternate = pool(alternate);
        code.extend(action(0x9d, &(merge.len() as i16).to_le_bytes()));
        let back = -((merge.len() + alternate.len() + 5) as i16);
        code.extend(merge);
        code.extend(alternate);
        code.extend(action(0x99, &back.to_le_bytes()));
        swf(24.0, vec![Tag::new(code::DO_ACTION, code)])
    };
    let old = movie("alpha");
    let new = movie("bravo");
    for opts in [
        scripts(),
        DiffOptions {
            show_non_semantic: true,
            ..scripts()
        },
        DiffOptions {
            script_mode: ScriptMode::Pcode,
            ..scripts()
        },
    ] {
        let opts = DiffOptions {
            script_mode: ScriptMode::Pcode,
            ..opts
        };
        let report = diff_swfs(&old, &new, &opts).unwrap();
        let unit = only_unit(&report);
        assert!(
            matches!(unit.verdict, SemanticVerdict::Changed { body: true, .. }),
            "{report:#?}"
        );
        let text = unified_text(&report);
        assert!(text.contains("alpha") && text.contains("bravo"), "{text}");
    }
}

#[test]
fn exact_rename_matching_distinguishes_reversed_operands() {
    let combined = |items: [(&str, u8, u8); 2]| {
        let tags = items
            .into_iter()
            .flat_map(|(name, left, right)| {
                as3(name, &[0x24, left, 0x24, right, 0xa1, 0x48], false)
                    .timeline
                    .tags
                    .into_iter()
                    .filter(|tag| tag.code == code::DO_ABC2)
            })
            .collect();
        swf(24.0, tags)
    };
    let old = combined([("A", 7, 2), ("B", 2, 7)]);
    let new = combined([("C", 2, 7), ("D", 7, 2)]);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    let mut pairs: Vec<_> = report
        .scripts
        .iter()
        .map(|script| match &script.change {
            ScriptChange::Renamed {
                old_key,
                new_key,
                units,
                ..
            } => {
                assert!(units.is_empty(), "{units:#?}");
                (old_key.as_str(), new_key.as_str())
            }
            other => panic!("{other:#?}"),
        })
        .collect();
    pairs.sort_unstable();
    assert_eq!(pairs, [("demo.A", "demo.D"), ("demo.B", "demo.C")]);
}

#[test]
fn rename_matching_handles_recursive_method_references() {
    let old = as3("Before", &[0x40, 3, 0x48], false);
    let new = as3("After", &[0x40, 0, 0x48], true);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert_eq!(report.summary.renamed, 1, "{report:#?}");
}

#[test]
fn clip_action_edits_do_not_also_change_frame_assets() {
    use lumen::action::compile::{compile, Target};

    let movie = |text: &str, depth: u16| {
        let actions = compile(text, 10, Target::Actions, &[], None)
            .unwrap()
            .actions
            .to_bytes();
        let load = (1u32 << 24).to_be_bytes();
        let mut place = vec![0x81]; // Move an existing placement with clip actions.
        place.extend(depth.to_le_bytes());
        place.extend([0, 0]); // Reserved.
        place.extend(load); // All clip events.
        place.extend(load); // onClipEvent(load).
        place.extend((actions.len() as u32).to_le_bytes());
        place.extend(actions);
        place.extend([0; 4]);
        swf(24.0, vec![Tag::new(code::PLACE_OBJECT2, place)])
    };
    let old = movie("trace(\"before\");", 1);
    let new = movie("trace(\"a longer replacement\");", 1);
    let report = diff_swfs(&old, &new, &DiffOptions::default()).unwrap();
    assert_eq!(report.scripts.len(), 1, "{report:#?}");
    assert!(report.assets.is_empty(), "{report:#?}");
    let moved = movie("trace(\"a longer replacement\");", 2);
    let report = diff_swfs(&new, &moved, &DiffOptions::default()).unwrap();
    assert!(
        report.assets.iter().any(|asset| asset.kind == Kind::Frames),
        "{report:#?}"
    );
}

#[test]
fn matches_avm1_frame_scripts_and_renders_the_actionscript_view() {
    use lumen::action::compile::{compile, Target};
    let movie = |text: &str| {
        let actions = compile(text, 10, Target::Actions, &[], None)
            .unwrap()
            .actions
            .to_bytes();
        swf(24.0, vec![Tag::new(code::DO_ACTION, actions)])
    };
    let old = movie("trace(\"before\");");
    let new = movie("trace(\"after\");");
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    let unit = only_unit(&report);
    assert_eq!(report.scripts[0].key, "frame_1/DoAction");
    assert_eq!(
        unit.views.iter().map(|v| v.kind).collect::<Vec<_>>(),
        [CodeViewKind::As]
    );
    assert!(unit.views.iter().all(|v| !v.hunks.is_empty()));
}

// ---------------------------------------------------------------------------
// Real-SWF corpus determinism (`LUMEN_DIFF_CORPUS_DIR`).
// ---------------------------------------------------------------------------

/// Every `.swf` under `dir`, recursively, sorted by path so pairings are stable. Symlinks
/// and Windows reparse points are skipped: they can loop and a corpus has no business
/// pointing outside its own root.
fn corpus_files(dir: &std::path::Path) -> Vec<std::path::PathBuf> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in entries.flatten() {
            let is_link = e.file_type().map(|t| t.is_symlink()).unwrap_or(true);
            if is_link {
                continue;
            }
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x.eq_ignore_ascii_case("swf")) {
                out.push(p);
            }
        }
    }
    out.sort();
    out
}

fn unified_text(report: &DiffReport) -> String {
    let mut text = Vec::new();
    write_unified(report, &mut text, &RenderOptions::default()).unwrap();
    String::from_utf8(text).unwrap()
}

/// With `LUMEN_DIFF_CORPUS_DIR` set to a folder of real SWFs, every file diffed against
/// itself reports no differences and no incomplete scripts, and every non-overlapping pair
/// of files produces byte-identical text on repeated runs of the same direction — the report
/// is a pure function of its inputs, independent of run order and worker count. Ignored by
/// default: run with `cargo test -- --ignored` and the variable set.
#[test]
#[ignore = "requires LUMEN_DIFF_CORPUS_DIR"]
fn real_swf_corpus_diffs_are_deterministic() {
    let dir = std::env::var("LUMEN_DIFF_CORPUS_DIR").unwrap_or_else(|_| {
        panic!("LUMEN_DIFF_CORPUS_DIR is not set: this run explicitly asked for the real-SWF corpus test (--ignored), so the missing variable is an error, not a skip")
    });
    let dir = std::path::PathBuf::from(dir);
    let files = corpus_files(&dir);
    assert!(!files.is_empty(), "no .swf files under {}", dir.display());
    let swfs: Vec<_> = files
        .iter()
        .map(|f| {
            let bytes = std::fs::read(f).unwrap_or_else(|e| panic!("{}: {e}", f.display()));
            (
                f,
                Swf::parse(&bytes).unwrap_or_else(|e| panic!("{}: {e}", f.display())),
            )
        })
        .collect();

    // Self-diff: the whole corpus, single-threaded.
    let opts = DiffOptions::default();
    for (path, swf) in &swfs {
        let report = diff_swfs(swf, swf, &opts).unwrap();
        assert!(
            report.is_complete(),
            "incomplete self-diff for {}: {:?}",
            path.display(),
            report.incomplete
        );
        assert!(
            !report.has_differences(),
            "self-diff of {} has differences: {report:#?}",
            path.display()
        );
    }

    // Adjacent-pair diffs, same direction, run twice: the rendered text must be identical.
    let pool = BigStackPool::new(4, 32 << 20).unwrap();
    for pair in swfs.chunks(2) {
        let [(ap, a), (bp, b)] = pair else { continue };
        let opts = DiffOptions::default();
        let one = diff_swfs(a, b, &opts).unwrap();
        let two = diff_swfs(a, b, &opts).unwrap();
        assert_eq!(
            one,
            two,
            "{} vs {}: the repeated report differs",
            ap.display(),
            bp.display()
        );
        assert_eq!(
            unified_text(&one),
            unified_text(&two),
            "{} vs {}",
            ap.display(),
            bp.display()
        );
        // Sampled: a multi-worker run of the same pair must agree with the single-thread run.
        if unified_text(&one).len() < 200_000 {
            let parallel = diff_swfs_with_pool(&pool, a, b, &opts).unwrap();
            assert_eq!(
                unified_text(&parallel),
                unified_text(&one),
                "{} vs {}: the parallel run differs from the serial run",
                ap.display(),
                bp.display()
            );
        }
    }
}

// ---------------------------------------------------------------------------
// AS3 exception tables.
// ---------------------------------------------------------------------------

fn as3_with_exceptions(class: &str, body: &[u8], exceptions: Vec<Exception>) -> Swf {
    let mut abc = Abc::empty();
    let script_init = method(&mut abc, &[0x47]);
    let cinit = method(&mut abc, &[0x47]);
    let iinit = method(&mut abc, &[0x47]);
    let run = method(&mut abc, body);
    abc.bodies[run].exceptions = exceptions;
    let package = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
    let name = pool::qname(&mut abc, package, class);
    let run_name = pool::qname(&mut abc, package, "run");
    abc.instances.push(Instance {
        name,
        super_name: 0,
        flags: 0,
        protected_ns: 0,
        interfaces: vec![],
        iinit,
        traits: vec![],
    });
    abc.classes.push(Class {
        cinit,
        traits: vec![Trait {
            name: run_name,
            attrs: 0,
            data: TraitData::Method {
                disp_id: 0,
                method: run,
            },
            metadata: vec![],
        }],
    });
    abc.scripts.push(Script {
        init: script_init,
        traits: vec![Trait {
            name,
            attrs: 0,
            data: TraitData::Class {
                slot_id: 0,
                class: 0,
            },
            metadata: vec![],
        }],
    });
    let mut bytes = vec![0; 5];
    bytes.extend(abc.to_bytes());
    swf(24.0, vec![Tag::new(code::DO_ABC2, bytes)])
}

/// Changing a catch handler's type, variable, bounds, or target is a body change, not a
/// non-semantic one: the exception table is part of the method's semantics.
#[test]
fn exception_table_edits_are_semantic_changes() {
    use lumen::abc::pool as p;
    let plain = as3_with_exceptions("Test", &[0x47], vec![]);
    let with_catch = |type_name: usize, var_name: usize, target: usize| {
        as3_with_exceptions(
            "Test",
            // getlocal0; pushscope; throw; pushbyte 1; returnvalue; catch: pushbyte 2; returnvalue
            &[0xd0, 0x30, 0x03, 0x24, 1, 0x48, 0x24, 2, 0x48],
            vec![Exception {
                start: 2,
                end: 5,
                target,
                type_name,
                var_name,
            }],
        )
    };
    let package = |abc: &mut Abc| p::ns(abc, ns_kind::PACKAGE, "demo");

    let mut base = Abc::empty();
    let _ = package(&mut base);
    let typed = with_catch(0, 0, 5);
    let opts = scripts();

    // Same code, an exception row appearing: a body change.
    let report = diff_swfs(&plain, &typed, &opts).unwrap();
    let unit = only_unit(&report);
    assert_eq!(
        unit.verdict,
        SemanticVerdict::Changed {
            signature: false,
            metadata: false,
            body: true
        },
        "{report:#?}"
    );
    assert!(
        unit.views.iter().flat_map(|v| &v.hunks).any(|h| h
            .lines
            .iter()
            .any(|l| matches!(l, lumen::diff::DiffLine::Insert(t) if t.contains("catch")))),
        "{report:#?}"
    );

    // Changing only the catch type name: still a body change, visible in the catch line.
    let mut abc = Abc::empty();
    let ns = package(&mut abc);
    let error = p::qname(&mut abc, ns, "Error");
    let typed_name = as3_with_exceptions(
        "Test",
        &[0xd0, 0x30, 0x03, 0x24, 1, 0x48, 0x24, 2, 0x48],
        vec![Exception {
            start: 2,
            end: 5,
            target: 5,
            type_name: error,
            var_name: 0,
        }],
    );
    let report = diff_swfs(&typed, &typed_name, &opts).unwrap();
    let unit = only_unit(&report);
    assert_eq!(
        unit.verdict,
        SemanticVerdict::Changed {
            signature: false,
            metadata: false,
            body: true
        },
        "{report:#?}"
    );
    assert!(unit.views.iter().flat_map(|v| &v.hunks).any(|h| h
        .lines
        .iter()
        .any(|l| { matches!(l, lumen::diff::DiffLine::Insert(t) if t.contains("catch")) })));

    // Moving only the handler target: still a body change.
    let moved = as3_with_exceptions(
        "Test",
        &[0xd0, 0x30, 0x03, 0x24, 1, 0x48, 0x24, 2, 0x48],
        vec![Exception {
            start: 2,
            end: 5,
            target: 8,
            type_name: 0,
            var_name: 0,
        }],
    );
    let report = diff_swfs(&typed, &moved, &opts).unwrap();
    let unit = only_unit(&report);
    assert_eq!(
        unit.verdict,
        SemanticVerdict::Changed {
            signature: false,
            metadata: false,
            body: true
        },
        "{report:#?}"
    );
}

/// Two bodies whose only difference is where the shared catch target lands (an inserted
/// erased `nop` before the handler) normalize to the same text: the catch row's target label
/// follows the handler, not the raw offset, so the pair reads as a suppressed non-semantic
/// difference at most — the inserted nop never surfaces as an exception-table change.
#[test]
fn exception_catch_target_label_follows_handler_across_inserted_nops() {
    // throw; returnvalue ; handler: returnvalue — target at 2.
    let old = as3_with_exceptions(
        "Test",
        &[0x03, 0x48, 0x48],
        vec![Exception {
            start: 0,
            end: 2,
            target: 2,
            type_name: 0,
            var_name: 0,
        }],
    );
    // The same, with a real `nop` inserted before the handler: the catch target moves to 3.
    let new = as3_with_exceptions(
        "Test",
        &[0x03, 0x48, 0x02, 0x48],
        vec![Exception {
            start: 0,
            end: 2,
            target: 3,
            type_name: 0,
            var_name: 0,
        }],
    );
    let opts = scripts();
    let report = diff_swfs(&old, &new, &opts).unwrap();
    // The catch row must name the same label on both sides (the handler's normalized
    // position), so the inserted nop does not surface as an exception-table change: the
    // whole pair normalizes equal and only the suppressed-non-semantic counter moves.
    assert!(
        !report.has_differences(),
        "the moved handler surfaced as a difference: {report:#?}"
    );
    assert_eq!(report.summary.non_semantic_suppressed, 1, "{report:#?}");
}

// ---------------------------------------------------------------------------
// AS1/2 illegal jumps.
// ---------------------------------------------------------------------------

fn avm1(actions: Vec<u8>) -> Swf {
    swf(24.0, vec![Tag::new(code::DO_ACTION, actions)])
}

fn push_str(s: &str) -> Vec<u8> {
    // Push (0x96) + u16 content length; content = type 0 (string) + the null-terminated text.
    let content: Vec<u8> = [0].iter().copied().chain(s.bytes()).chain([0]).collect();
    let mut v = vec![0x96];
    v.extend((content.len() as u16).to_le_bytes());
    v.extend(content);
    v
}

/// An AVM1 `Jump` whose target lies outside the action list must stay visible in the diff
/// output (damaged bytecode is kept visible, never silently normalized to a legal shape), and
/// the two encodings of "legal target = next action" vs "illegal target past the end" must
/// remain distinguishable in both normalized and strict views.
#[test]
fn avm1_illegal_jumps_stay_visible_and_distinguishable() {
    // Push "a"; Jump +100 (past the end); Push "b"; End.
    let mut illegal = push_str("a");
    illegal.extend([0x99, 0x02, 0x00, 0x64, 0x00]); // Jump, offset +100
    illegal.extend(push_str("b"));
    illegal.push(0x00);
    // Push "a"; Jump +0 (to the next action); Push "b"; End.
    let mut legal = push_str("a");
    legal.extend([0x99, 0x02, 0x00, 0x00, 0x00]); // Jump, offset 0
    legal.extend(push_str("b"));
    legal.push(0x00);

    // The SWF pair must not read as identical in either tier. Raw p-code carries the jump
    // lines themselves; the semantic tier reports the change through its ActionScript view.
    let pcode_opts = DiffOptions {
        script_mode: ScriptMode::Pcode,
        ..scripts()
    };
    let (old, new) = (avm1(legal.clone()), avm1(illegal.clone()));
    let report = diff_swfs(&old, &new, &pcode_opts).unwrap();
    assert!(report.has_differences(), "{report:#?}");
    let text = unified_text(&report);
    assert!(
        text.lines().any(|l| l.contains("Jump")),
        "the jump lines vanished from the p-code diff: {text}"
    );
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert!(report.has_differences(), "{report:#?}");
    // The reverse direction and the self case stay clean: no panic, no bogus difference.
    let (old, new) = (avm1(illegal.clone()), avm1(legal.clone()));
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert!(report.has_differences(), "{report:#?}");
    let report = diff_swfs(&avm1(illegal.clone()), &avm1(illegal), &scripts()).unwrap();
    assert!(
        !report.has_differences(),
        "an illegal jump is not stable under self-diff: {report:#?}"
    );
}

#[test]
fn avm1_distinguishes_bad_targets_in_nonzero_action_records() {
    let movie = |offset: i16| {
        let mut body = vec![1, 0, 0x99, 2, 0];
        body.extend(offset.to_le_bytes());
        body.extend(push_str("next"));
        body.push(0);
        swf(24.0, vec![Tag::new(code::DO_INIT_ACTION, body)])
    };
    for (old, new, expected) in [
        (256, 512, "invalid-ofs"),
        (-12, -13, "invalid-neg-"),
        (1, 2, "invalid-mid"),
    ] {
        // P-code tier: the jump target renders verbatim, whichever direction it moved.
        let opts = DiffOptions {
            script_mode: ScriptMode::Pcode,
            ..scripts()
        };
        let report = diff_swfs(&movie(old), &movie(new), &opts).unwrap();
        assert!(report.has_differences(), "{old} vs {new}: {report:#?}");
        let output = unified_text(&report);
        assert!(
            output
                .lines()
                .any(|line| line.starts_with('-') && line.contains(expected)),
            "{output}"
        );
        assert!(
            output
                .lines()
                .any(|line| line.starts_with('+') && line.contains(expected)),
            "{output}"
        );
    }
}

// ---------------------------------------------------------------------------
// Implicit `arguments`/`rest` slots.
// ---------------------------------------------------------------------------

fn as3_flags(class: &str, body: &[u8], flags: u8, params: usize) -> Swf {
    let mut abc = Abc::empty();
    let script_init = method(&mut abc, &[0x47]);
    let cinit = method(&mut abc, &[0x47]);
    let iinit = method(&mut abc, &[0x47]);
    let run = method(&mut abc, body);
    abc.methods[run].flags = flags;
    abc.methods[run].param_types = vec![0; params];
    let package = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
    let name = pool::qname(&mut abc, package, class);
    let run_name = pool::qname(&mut abc, package, "run");
    abc.instances.push(Instance {
        name,
        super_name: 0,
        flags: 0,
        protected_ns: 0,
        interfaces: vec![],
        iinit,
        traits: vec![],
    });
    abc.classes.push(Class {
        cinit,
        traits: vec![Trait {
            name: run_name,
            attrs: 0,
            data: TraitData::Method {
                disp_id: 0,
                method: run,
            },
            metadata: vec![],
        }],
    });
    abc.scripts.push(Script {
        init: script_init,
        traits: vec![Trait {
            name,
            attrs: 0,
            data: TraitData::Class {
                slot_id: 0,
                class: 0,
            },
            metadata: vec![],
        }],
    });
    let mut bytes = vec![0; 5];
    bytes.extend(abc.to_bytes());
    swf(24.0, vec![Tag::new(code::DO_ABC2, bytes)])
}

/// The register that carries `arguments` (NEED_ARGUMENTS) or `...rest` (NEED_REST) is part of
/// the activation layout: normalized p-code must name it after the declared parameters, and
/// two methods that differ only in that flag must not compare equal.
#[test]
fn implicit_arguments_and_rest_slots_are_named_and_distinguished() {
    // getlocal2; returnvalue — the slot after one declared parameter.
    let body = [0xd2, 0x48];
    let (need_arguments, need_rest) = (0x01, 0x04);
    let opts = scripts();

    let plain = as3_flags("Test", &body, 0, 1);
    let args = as3_flags("Test", &body, need_arguments, 1);
    let rest = as3_flags("Test", &body, need_rest, 1);

    // Same raw slot, different implicit flag: a real difference (signature flags change).
    let report = diff_swfs(&plain, &args, &opts).unwrap();
    let unit = only_unit(&report);
    assert_eq!(
        unit.verdict,
        SemanticVerdict::Changed {
            signature: true,
            metadata: false,
            body: false
        },
        "{report:#?}"
    );

    // arguments vs rest on the same slot: signatures differ.
    let report = diff_swfs(&args, &rest, &opts).unwrap();
    let unit = only_unit(&report);
    assert_eq!(
        unit.verdict,
        SemanticVerdict::Changed {
            signature: true,
            metadata: false,
            body: false
        },
        "{report:#?}"
    );

    // Sanity of the fixture itself: the implicit-slot bodies survive the SWF round-trip.
    let read_slot = |swf: &Swf| {
        let mut abcs = Vec::new();
        swf.walk(|_, t| {
            if let Some((data, _)) = lumen::abc::tag_abc(t) {
                abcs.push(lumen::abc::Abc::parse(data).unwrap());
            }
        });
        let abc = &abcs[0];
        let body = abc
            .body(abc.body_of.iter().flatten().copied().max().unwrap())
            .unwrap();
        body.code.to_vec()
    };
    assert_eq!(read_slot(&args), body);
    assert_eq!(read_slot(&rest), body);

    // The semantic tier names the implicit slot directly: the new side reads its register
    // as `arguments` (plain keeps a plain temporary), and plain-vs-rest names it `rest`.
    let report = diff_swfs(&plain, &args, &opts).unwrap();
    let text = unified_text(&report);
    assert!(
        text.contains("arguments"),
        "implicit slot not named in the semantic view: {text}"
    );
    let report = diff_swfs(&plain, &rest, &opts).unwrap();
    let text = unified_text(&report);
    assert!(
        text.contains("rest"),
        "implicit rest slot not named in the semantic view: {text}"
    );

    // The raw p-code tier keeps the raw register id on both sides, so the flag change is
    // what the signature hunks carry.
    let raw_opts = DiffOptions {
        script_mode: ScriptMode::Pcode,
        ..scripts()
    };
    let report = diff_swfs(&plain, &args, &raw_opts).unwrap();
    let text = unified_text(&report);
    assert!(
        text.contains("getlocal2"),
        "the raw register stays verbatim: {text}"
    );
    assert_eq!(report.mode, lumen::diff::ReportMode::Pcode, "{report:#?}");
}

/// Register renumbering must not absorb an implicit-slot move: a body that reads the
/// `arguments` slot (params + 1) is not interchangeable with one that reads the slot after
/// `arguments` (params + 2), even though both are "a register after the parameters".
#[test]
fn implicit_slot_shift_is_not_absorbed_by_register_normalization() {
    let need_arguments = 0x01;
    // One parameter: getlocal2 reads the `arguments` slot.
    let args_body = [0xd2, 0x48];
    // Two parameters: the `arguments` slot is register 3, so getlocal 4 reads the slot
    // after `arguments` — a different slot, so the texts must differ.
    let after_args_body = [0x62, 0x04, 0x48];
    let old = as3_flags("Test", &args_body, need_arguments, 1);
    let new = as3_flags("Test", &after_args_body, need_arguments, 2);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    let unit = only_unit(&report);
    assert_eq!(
        unit.verdict,
        SemanticVerdict::Changed {
            signature: true,
            metadata: false,
            body: true
        },
        "{report:#?}"
    );
    assert!(
        unit.views.iter().all(|v| !v.hunks.is_empty()),
        "the implicit-slot shift produced no hunks: {unit:#?}"
    );
}
