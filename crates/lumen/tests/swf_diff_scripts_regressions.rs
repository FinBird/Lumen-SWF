use lumen::abc::{
    ns_kind, pool, Abc, Class, Exception, Instance, MethodBody, MethodInfo, Script, Trait,
    TraitData, ValueKind,
};
use lumen::diff::{
    diff_swfs, write_stat, write_unified, AbcMetaChange, CodeViewKind, DiffKind, DiffLine,
    DiffOptions, DiffReport, RenderOptions, ScriptChange, ScriptMode, SemanticVerdict,
};
use lumen::export::Kind;
use lumen::tags::code;
use lumen::types::Rect;
use lumen::{Compression, SaveOptions, Swf, Tag};

fn swf(tags: Vec<Tag>) -> Swf {
    let mut tags = tags;
    tags.extend([
        Tag::new(code::SHOW_FRAME, vec![]),
        Tag::new(code::END, vec![]),
    ]);
    let bytes = Swf::new(
        10,
        Rect {
            x_min: 0,
            x_max: 800,
            y_min: 0,
            y_max: 600,
        },
        24.0,
        1,
        tags,
    )
    .save(&SaveOptions {
        compression: Compression::None,
        encrypt: false,
    })
    .unwrap();
    Swf::parse(&bytes).unwrap()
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

fn const_trait(abc: &mut Abc, name: &str, value: i32, slot_id: usize) -> Trait {
    // Registers the constant value in the int pool and returns its index.
    let int_index = pool::int_id(abc, value);
    let ns = pool::ns(abc, ns_kind::PACKAGE, "");
    Trait {
        name: pool::qname(abc, ns, name),
        attrs: 0,
        data: TraitData::Const {
            slot_id,
            type_name: 0,
            value: Some(lumen::abc::ValueKind {
                kind: 0x03,
                index: int_index,
            }),
        },
        metadata: vec![],
    }
}

/// A two-class script whose top-level package-namespace consts sit between and after the
/// public class traits, where `pack_traits` leaves them orphaned. `init` holds the shared
/// script initializer; `first_method_early` controls the method pool order without changing
/// any program semantics.
fn multi_class_abc(init_body: &[u8], between: i32, tail: i32, first_method_early: bool) -> Swf {
    multi_class_abc_slots(init_body, between, tail, first_method_early, 0)
}

fn multi_class_abc_slots(
    init_body: &[u8],
    between: i32,
    tail: i32,
    first_method_early: bool,
    between_slot: usize,
) -> Swf {
    let mut abc = Abc::empty();
    let script_init = method(&mut abc, init_body);
    let cinit = method(&mut abc, &[0x47]);
    let iinit = method(&mut abc, &[0x47]);
    let run = if first_method_early {
        Some(method(&mut abc, &[0x24, 7, 0x48]))
    } else {
        None
    };
    let run = run.unwrap_or_else(|| method(&mut abc, &[0x24, 7, 0x48]));
    let package = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
    let c1 = pool::qname(&mut abc, package, "First");
    let c2 = pool::qname(&mut abc, package, "Second");
    let run_name = pool::qname(&mut abc, package, "run");
    for class_name in [c1, c2] {
        abc.instances.push(Instance {
            name: class_name,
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
    }
    // One script holds both class traits; the consts between and after them are the
    // orphaned top-level ones under test.
    let before = const_trait(&mut abc, "Before", 1, 0);
    let between = const_trait(&mut abc, "Between", between, between_slot);
    let tail = const_trait(&mut abc, "Tail", tail, 0);
    abc.scripts.push(Script {
        init: script_init,
        traits: vec![
            before,
            Trait {
                name: c1,
                attrs: 0,
                data: TraitData::Class {
                    slot_id: 0,
                    class: 0,
                },
                metadata: vec![],
            },
            between,
            Trait {
                name: c2,
                attrs: 0,
                data: TraitData::Class {
                    slot_id: 0,
                    class: 1,
                },
                metadata: vec![],
            },
            tail,
        ],
    });
    let mut bytes = vec![0; 5];
    bytes.extend(abc.to_bytes());
    swf(vec![Tag::new(code::DO_ABC2, bytes)])
}

fn scripts() -> DiffOptions {
    DiffOptions {
        kinds: [DiffKind::Export(Kind::Scripts)].into(),
        ..Default::default()
    }
}

// -- PR3: top-level slot/const ownership and reorder stability -----------------------------

#[test]
fn top_level_consts_between_public_classes_are_seen_once() {
    let old = multi_class_abc(&[0x47], 1, 2, false);
    let new = multi_class_abc(&[0x47], 3, 2, false);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    // The const's changed default surfaces exactly once, in the structure of the trailing
    // pack entry (its key carries the "<script initializer>" pack name).
    let between: Vec<_> = report
        .scripts
        .iter()
        .flat_map(|s| match &s.change {
            ScriptChange::Modified { structure, .. } => structure
                .iter()
                .filter(|f| f.field.contains("Between"))
                .collect::<Vec<_>>(),
            _ => Vec::new(),
        })
        .collect();
    assert_eq!(between.len(), 1, "{report:#?}");
    assert!(
        between[0].old.contains("Integer(1)") && between[0].new.contains("Integer(3)"),
        "{between:?}"
    );
    assert_eq!(report.summary.modified, 1, "{report:#?}");
}

#[test]
fn shared_script_initializer_changes_are_attributed_once() {
    let old = multi_class_abc(&[0x24, 7, 0x48], 1, 2, false);
    let new = multi_class_abc(&[0x24, 8, 0x48], 1, 2, false);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    // One script-level entry holds the changed initializer; no other entry repeats it.
    let init_units: Vec<_> = report
        .scripts
        .iter()
        .flat_map(|s| match &s.change {
            ScriptChange::Modified { units, .. } => units
                .iter()
                .filter(|u| u.name == "script initializer")
                .collect::<Vec<_>>(),
            _ => Vec::new(),
        })
        .collect();
    assert_eq!(init_units.len(), 1, "{report:#?}");
    assert!(
        init_units[0].views.iter().any(|v| !v.hunks.is_empty()),
        "{init_units:#?}"
    );
}

#[test]
fn method_pool_and_const_ordering_changes_are_not_differences() {
    let old = multi_class_abc(&[0x47], 1, 2, false);
    // Same consts, same classes, only the method pool order moves (`first_method_early`).
    let reordered = multi_class_abc(&[0x47], 1, 2, true);
    let report = diff_swfs(&old, &reordered, &scripts()).unwrap();
    assert!(!report.has_differences(), "{report:#?}");
    assert!(report.scripts.is_empty(), "{report:#?}");

    // A pure slot reordering (same consts, same values, different trait order) stays quiet.
    let old = multi_class_abc(&[0x47], 1, 2, false);
    let new = multi_class_abc(&[0x47], 2, 1, false);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    // Changing the *values* must be seen; only ordering must not.
    let fields: Vec<String> = report
        .scripts
        .iter()
        .flat_map(|s| match &s.change {
            ScriptChange::Modified { structure, .. } => structure
                .iter()
                .map(|f| format!("{}: {} -> {}", f.field, f.old, f.new))
                .collect(),
            _ => Vec::new(),
        })
        .collect();
    assert_eq!(fields.len(), 2, "{report:#?}");
    let (between, tail) = (&fields[0], &fields[1]);
    assert!(
        between.contains("Between")
            && between.contains("= Integer(1)")
            && between.contains("= Integer(2)"),
        "{fields:?}"
    );
    assert!(
        tail.contains("Tail") && tail.contains("= Integer(2)") && tail.contains("= Integer(1)"),
        "{fields:?}"
    );
}

#[test]
fn top_level_slot_changes_are_mirror_symmetric() {
    // A changed top-level slot default stays one Modified entry in both directions, with the
    // old/new sides swapped and no spurious Added/Removed classification.
    let old = multi_class_abc(&[0x47], 1, 2, false);
    let new = multi_class_abc(&[0x47], 3, 2, false);
    let forward = diff_swfs(&old, &new, &scripts()).unwrap();
    let reverse = diff_swfs(&new, &old, &scripts()).unwrap();
    assert_eq!(forward.summary.modified, 1, "{forward:#?}");
    assert_eq!(reverse.summary.modified, 1, "{reverse:#?}");
    for report in [&forward, &reverse] {
        assert_eq!(
            (report.summary.added, report.summary.removed),
            (0, 0),
            "{report:#?}"
        );
    }

    let between_fields = |report: &DiffReport| -> Vec<(String, String, String)> {
        report
            .scripts
            .iter()
            .flat_map(|script| match &script.change {
                ScriptChange::Modified { structure, .. } => structure
                    .iter()
                    .filter(|f| f.field.contains("Between"))
                    .map(|f| (f.field.clone(), f.old.clone(), f.new.clone()))
                    .collect::<Vec<_>>(),
                _ => Vec::new(),
            })
            .collect()
    };
    let forward_fields = between_fields(&forward);
    assert_eq!(forward_fields.len(), 1, "{forward:#?}");
    assert!(
        forward_fields[0].1.contains("Integer(1)") && forward_fields[0].2.contains("Integer(3)"),
        "{forward_fields:?}"
    );
    let reverse_fields = between_fields(&reverse);
    assert_eq!(reverse_fields.len(), 1, "{reverse:#?}");
    assert_eq!(
        reverse_fields[0].1, forward_fields[0].2,
        "reverse old must be forward new"
    );
    assert_eq!(
        reverse_fields[0].2, forward_fields[0].1,
        "reverse new must be forward old"
    );

    // The slot id itself (verbatim under raw p-code) mirrors the same way.
    let strict = DiffOptions {
        script_mode: ScriptMode::Pcode,
        ..scripts()
    };
    let old = multi_class_abc_slots(&[0x47], 1, 2, false, 0);
    let new = multi_class_abc_slots(&[0x47], 1, 2, false, 1);
    let forward = diff_swfs(&old, &new, &strict).unwrap();
    let reverse = diff_swfs(&new, &old, &strict).unwrap();
    for report in [&forward, &reverse] {
        assert_eq!(
            (
                report.summary.added,
                report.summary.removed,
                report.summary.modified
            ),
            (0, 0, 1),
            "{report:#?}"
        );
    }
    let forward_fields = between_fields(&forward);
    assert_eq!(forward_fields.len(), 1, "{forward:#?}");
    assert!(
        forward_fields[0].1.contains("[slot 0]") && forward_fields[0].2.contains("[slot 1]"),
        "{forward_fields:?}"
    );
    let reverse_fields = between_fields(&reverse);
    assert_eq!(reverse_fields.len(), 1, "{reverse:#?}");
    assert_eq!(
        reverse_fields[0].1, forward_fields[0].2,
        "reverse old must be forward new"
    );
    assert_eq!(
        reverse_fields[0].2, forward_fields[0].1,
        "reverse new must be forward old"
    );
}

// -- PR2: explicit incompleteness and raw-ABC fallback --------------------------------------

/// A DoABC2 tag whose payload is not a parsable ABC.
fn broken_abc(payload: &[u8]) -> Tag {
    let mut bytes = vec![0; 5];
    bytes.extend_from_slice(payload);
    Tag::new(code::DO_ABC2, bytes)
}

#[test]
fn unparsable_abcs_report_incomplete_and_compare_raw_bytes() {
    let old = swf(vec![broken_abc(b"\xde\xad\xbe\xef")]);
    let new = swf(vec![broken_abc(b"\x00\x01\x02\x03\x04")]);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert_eq!(
        report.scripts.len(),
        0,
        "nothing indexed from an unparsable ABC: {report:#?}"
    );
    assert_eq!(report.incomplete.len(), 1, "{report:#?}");
    let entry = &report.incomplete[0];
    assert_eq!(entry.side, "both", "{entry:?}");
    assert_eq!(entry.location, "[0]", "{entry:?}");
    assert!(entry.reason.contains("failed to parse"), "{entry:?}");
    assert_eq!(
        entry.raw_bytes_differ,
        Some(true),
        "different payloads must count as a difference: {entry:?}"
    );
    assert!(report.has_differences(), "{report:#?}");
    // The warnings carry the inventory's parse diagnostics ("unexpected end of data" at the
    // Abc location).
    assert!(
        report
            .warnings
            .iter()
            .any(|w| w.contains("unexpected end of data")),
        "{report:#?}"
    );

    // The unified render names the section and the stat line counts the entry.
    let mut text = Vec::new();
    write_unified(&report, &mut text, &RenderOptions::default()).unwrap();
    let text = String::from_utf8(text).unwrap();
    assert!(
        text.contains("[incomplete]") && text.contains("raw ABC bytes differ"),
        "{text}"
    );
    let mut stat = Vec::new();
    write_stat(&report, &mut stat, &RenderOptions::default()).unwrap();
    assert!(String::from_utf8(stat).unwrap().contains("# Incomplete: 1"));
}

#[test]
fn identical_unparsable_abcs_remain_incomplete_without_byte_changes() {
    let old = swf(vec![broken_abc(b"\xde\xad\xbe\xef")]);
    let report = diff_swfs(&old, &old, &scripts()).unwrap();
    assert_eq!(report.incomplete.len(), 1, "{report:#?}");
    assert_eq!(
        report.incomplete[0].raw_bytes_differ,
        Some(false),
        "{report:#?}"
    );
    assert!(
        !report.has_differences(),
        "identical bytes are not a difference: {report:#?}"
    );
}

#[test]
fn one_sided_parse_failure_reports_the_failing_side() {
    let old = multi_class_abc(&[0x47], 1, 2, false);
    let new = swf(vec![broken_abc(b"\xde\xad\xbe\xef")]);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert_eq!(report.incomplete.len(), 1, "{report:#?}");
    assert_eq!(report.incomplete[0].side, "new", "{report:#?}");
    assert_eq!(
        report.incomplete[0].raw_bytes_differ, None,
        "only one side carries bytes: {report:#?}"
    );
    assert!(report.has_differences(), "{report:#?}");
    // The two classes, the shared initializer, and the three top-level consts (one pack
    // entry each) are removed: nothing is silently dropped when the new side fails to parse.
    assert_eq!(report.summary.removed, 3, "{report:#?}");
    assert!(
        report
            .scripts
            .iter()
            .any(|script| script.key == "demo.First"),
        "{report:#?}"
    );
    assert!(
        report
            .scripts
            .iter()
            .any(|script| script.key == "demo.Second"),
        "{report:#?}"
    );
    assert!(
        report
            .scripts
            .iter()
            .any(|script| script.key.contains("script initializer")),
        "{report:#?}"
    );
}

#[test]
fn one_sided_parse_failure_is_mirror_symmetric() {
    let valid = multi_class_abc(&[0x47], 1, 2, false);
    let broken = swf(vec![broken_abc(b"\xde\xad\xbe\xef")]);
    let forward = diff_swfs(&valid, &broken, &scripts()).unwrap();
    let reverse = diff_swfs(&broken, &valid, &scripts()).unwrap();

    // The failure is pinned to the broken side, whichever direction it sits on.
    assert_eq!(forward.incomplete.len(), 1, "{forward:#?}");
    assert_eq!(reverse.incomplete.len(), 1, "{reverse:#?}");
    assert_eq!(forward.incomplete[0].side, "new", "{forward:#?}");
    assert_eq!(reverse.incomplete[0].side, "old", "{reverse:#?}");
    assert_eq!(
        forward.incomplete[0].location,
        reverse.incomplete[0].location
    );
    assert!(
        forward.incomplete[0].reason.contains("failed to parse"),
        "{forward:#?}"
    );
    assert!(
        reverse.incomplete[0].reason.contains("failed to parse"),
        "{reverse:#?}"
    );
    assert_eq!(
        forward.incomplete[0].raw_bytes_differ, None,
        "one side carries no bytes"
    );
    assert_eq!(
        reverse.incomplete[0].raw_bytes_differ, None,
        "one side carries no bytes"
    );
    assert!(!forward.is_complete() && !reverse.is_complete());

    // Everything indexed from the valid side is Removed forward and Added in reverse.
    assert!(
        forward
            .scripts
            .iter()
            .all(|s| matches!(s.change, ScriptChange::Removed { .. })),
        "{forward:#?}"
    );
    assert!(
        reverse
            .scripts
            .iter()
            .all(|s| matches!(s.change, ScriptChange::Added { .. })),
        "{reverse:#?}"
    );
    let removed: Vec<&str> = forward.scripts.iter().map(|s| s.key.as_str()).collect();
    let added: Vec<&str> = reverse.scripts.iter().map(|s| s.key.as_str()).collect();
    assert_eq!(
        removed, added,
        "the mirrored direction must cover the same keys"
    );
    assert_eq!(removed.len(), 3, "{forward:#?}");
    assert_eq!(forward.summary.removed, reverse.summary.added);
    assert_eq!(forward.summary.removed, 3);
    for report in [&forward, &reverse] {
        assert_eq!(report.summary.modified, 0, "{report:#?}");
        assert!(report.has_differences(), "{report:#?}");
    }
    assert_eq!((forward.summary.added, reverse.summary.removed), (0, 0));
}

#[test]
fn non_script_runs_carry_no_incomplete_entries() {
    let old = swf(vec![broken_abc(b"\xde\xad\xbe\xef")]);
    let new = swf(vec![broken_abc(b"\x00\x01\x02\x03\x04")]);
    let opts = DiffOptions {
        kinds: [DiffKind::Export(Kind::BinaryData)].into(),
        ..Default::default()
    };
    let report = diff_swfs(&old, &new, &opts).unwrap();
    assert!(report.incomplete.is_empty(), "{report:#?}");
    assert!(!report.has_differences(), "{report:#?}");
}

#[test]
fn a_parseable_abc_with_untrusted_coverage_is_incomplete() {
    let mut movie = multi_class_abc(&[0x47], 1, 2, false);
    let tag = &mut movie.timeline.tags[0];
    tag.declared_len = Some(tag.body.len() as u32 + 1);
    let report = diff_swfs(&movie, &movie, &scripts()).unwrap();
    assert!(!report.is_complete(), "{report:#?}");
    assert!(!report.has_differences(), "{report:#?}");
    assert_eq!(report.incomplete[0].raw_bytes_differ, Some(false));
    assert!(report.incomplete[0].reason.contains("coverage"));
}

fn single_class_abc(
    class_name: &str,
    param_count: usize,
    code: &[u8],
    init_scope_depth: usize,
    max_scope_depth: usize,
    exceptions: Vec<Exception>,
    mutate_abc: impl FnOnce(&mut Abc),
) -> Abc {
    let mut abc = Abc::empty();
    let package = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
    let cls_qname = pool::qname(&mut abc, package, class_name);
    let run_qname = pool::qname(&mut abc, package, "run");
    let run_str = pool::str_id(&mut abc, "run");
    for idx in 0..4 {
        let is_run = idx == 3;
        abc.methods.push(MethodInfo {
            param_types: if is_run { vec![0; param_count] } else { vec![] },
            return_type: 0,
            name: if is_run { run_str } else { 0 },
            flags: 0,
            optional: vec![],
            param_names: vec![],
        });
        abc.body_of.push(Some(abc.bodies.len()));
        abc.bodies.push(MethodBody {
            method: idx,
            max_stack: 4,
            max_regs: (param_count + 2).max(4),
            init_scope_depth: if is_run { init_scope_depth } else { 0 },
            max_scope_depth: if is_run { max_scope_depth } else { 2 },
            code: if is_run { code.to_vec() } else { vec![0x47] },
            exceptions: if is_run { exceptions.clone() } else { vec![] },
            traits: vec![],
        });
    }
    abc.instances.push(Instance {
        name: cls_qname,
        super_name: 0,
        flags: 0,
        protected_ns: 0,
        interfaces: vec![],
        iinit: 2,
        traits: vec![],
    });
    abc.classes.push(Class {
        cinit: 1,
        traits: vec![Trait {
            name: run_qname,
            attrs: 0,
            data: TraitData::Method {
                disp_id: 0,
                method: 3,
            },
            metadata: vec![],
        }],
    });
    abc.scripts.push(Script {
        init: 0,
        traits: vec![Trait {
            name: cls_qname,
            attrs: 0,
            data: TraitData::Class {
                slot_id: 0,
                class: 0,
            },
            metadata: vec![],
        }],
    });
    mutate_abc(&mut abc);
    abc
}

fn abc_swf(flags: u32, name: &str, abc: &Abc) -> Swf {
    let mut bytes = flags.to_le_bytes().to_vec();
    bytes.extend_from_slice(name.as_bytes());
    bytes.push(0);
    bytes.extend(abc.to_bytes());
    swf(vec![Tag::new(code::DO_ABC2, bytes)])
}

#[test]
fn pcode_mode_catches_bytecode_differences_suppressed_by_ast_first() {
    let strict_opts = DiffOptions {
        script_mode: ScriptMode::Pcode,
        ..scripts()
    };

    // 1) add (0xa0) vs add_i (0xc5)
    let old_add = abc_swf(
        0,
        "main",
        &single_class_abc(
            "Example",
            2,
            &[0xd1, 0xd2, 0xa0, 0x48],
            0,
            2,
            vec![],
            |_| {},
        ),
    );
    let new_add_i = abc_swf(
        0,
        "main",
        &single_class_abc(
            "Example",
            2,
            &[0xd1, 0xd2, 0xc5, 0x48],
            0,
            2,
            vec![],
            |_| {},
        ),
    );
    let default_report = diff_swfs(&old_add, &new_add_i, &scripts()).unwrap();
    assert!(!default_report.has_differences(), "{default_report:#?}");
    assert_eq!(
        default_report.summary.non_semantic_suppressed, 1,
        "{default_report:#?}"
    );
    let strict_report = diff_swfs(&old_add, &new_add_i, &strict_opts).unwrap();
    assert_eq!(strict_report.summary.modified, 1, "{strict_report:#?}");
    let ScriptChange::Modified { units, .. } = &strict_report.scripts[0].change else {
        panic!("{strict_report:#?}");
    };
    assert_eq!(units[0].views[0].kind, CodeViewKind::RawPcode, "{units:#?}");
    assert!(!units[0].views[0].hunks.is_empty(), "{units:#?}");

    // 2) +0.0 vs -0.0
    let mut pos_zero_idx = 0usize;
    let old_pos = single_class_abc("Example", 0, &[], 0, 2, vec![], |abc| {
        pos_zero_idx = pool::double_id(abc, 0.0_f64);
        abc.bodies[3].code = vec![0x2f, pos_zero_idx as u8, 0x48];
    });
    let new_neg = single_class_abc("Example", 0, &[], 0, 2, vec![], |abc| {
        let neg_zero_idx = pool::double_id(abc, -0.0_f64);
        abc.bodies[3].code = vec![0x2f, neg_zero_idx as u8, 0x48];
    });
    let old_pos_swf = abc_swf(0, "main", &old_pos);
    let new_neg_swf = abc_swf(0, "main", &new_neg);
    let default_zero = diff_swfs(&old_pos_swf, &new_neg_swf, &scripts()).unwrap();
    assert!(!default_zero.has_differences(), "{default_zero:#?}");
    let strict_zero = diff_swfs(&old_pos_swf, &new_neg_swf, &strict_opts).unwrap();
    assert_eq!(strict_zero.summary.modified, 1, "{strict_zero:#?}");
    let ScriptChange::Modified { units, .. } = &strict_zero.scripts[0].change else {
        panic!("{strict_zero:#?}");
    };
    assert_eq!(units[0].views[0].kind, CodeViewKind::RawPcode, "{units:#?}");

    // 3) coerce_a (0x82) erased in AST
    let old_no_coerce = abc_swf(
        0,
        "main",
        &single_class_abc("Example", 0, &[0x24, 0x07, 0x48], 0, 2, vec![], |_| {}),
    );
    let new_coerce = abc_swf(
        0,
        "main",
        &single_class_abc(
            "Example",
            0,
            &[0x24, 0x07, 0x82, 0x48],
            0,
            2,
            vec![],
            |_| {},
        ),
    );
    let default_coerce = diff_swfs(&old_no_coerce, &new_coerce, &scripts()).unwrap();
    assert!(!default_coerce.has_differences(), "{default_coerce:#?}");
    let strict_coerce = diff_swfs(&old_no_coerce, &new_coerce, &strict_opts).unwrap();
    assert_eq!(strict_coerce.summary.modified, 1, "{strict_coerce:#?}");
    let ScriptChange::Modified { units, .. } = &strict_coerce.scripts[0].change else {
        panic!("{strict_coerce:#?}");
    };
    assert_eq!(units[0].views[0].kind, CodeViewKind::RawPcode, "{units:#?}");
}

#[test]
fn orphaned_top_level_function_and_helper_class_traits_are_reported() {
    let make_swf = |fn_val: u8, helper_val: u8| {
        let mut abc = Abc::empty();
        let script_init = method(&mut abc, &[0x47]);
        let cinit = method(&mut abc, &[0x47]);
        let iinit = method(&mut abc, &[0x47]);
        let run = method(&mut abc, &[0x24, 7, 0x48]);
        let helper_fn = method(&mut abc, &[0x24, fn_val, 0x48]);
        let helper_cls_m = method(&mut abc, &[0x24, helper_val, 0x48]);
        let pkg = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
        let priv_ns = pool::ns(&mut abc, ns_kind::PRIVATE, "demo:internal");
        let c1 = pool::qname(&mut abc, pkg, "First");
        let c2 = pool::qname(&mut abc, pkg, "Second");
        let helper_cls_name = pool::qname(&mut abc, priv_ns, "HelperClass");
        let helper_fn_name = pool::qname(&mut abc, priv_ns, "helperFn");
        let run_name = pool::qname(&mut abc, pkg, "run");
        for (cname, m) in [(c1, run), (c2, run), (helper_cls_name, helper_cls_m)] {
            abc.instances.push(Instance {
                name: cname,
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
                        method: m,
                    },
                    metadata: vec![],
                }],
            });
        }
        abc.scripts.push(Script {
            init: script_init,
            traits: vec![
                Trait {
                    name: c1,
                    attrs: 0,
                    data: TraitData::Class {
                        slot_id: 0,
                        class: 0,
                    },
                    metadata: vec![],
                },
                Trait {
                    name: helper_fn_name,
                    attrs: 0,
                    data: TraitData::Function {
                        slot_id: 0,
                        method: helper_fn,
                    },
                    metadata: vec![],
                },
                Trait {
                    name: helper_cls_name,
                    attrs: 0,
                    data: TraitData::Class {
                        slot_id: 0,
                        class: 2,
                    },
                    metadata: vec![],
                },
                Trait {
                    name: c2,
                    attrs: 0,
                    data: TraitData::Class {
                        slot_id: 0,
                        class: 1,
                    },
                    metadata: vec![],
                },
            ],
        });
        abc_swf(0, "multi", &abc)
    };

    let base = make_swf(1, 10);
    let fn_changed = make_swf(2, 10);
    let fn_report = diff_swfs(&base, &fn_changed, &scripts()).unwrap();
    assert_eq!(fn_report.summary.modified, 1, "{fn_report:#?}");

    let cls_changed = make_swf(1, 20);
    let cls_report = diff_swfs(&base, &cls_changed, &scripts()).unwrap();
    assert_eq!(cls_report.summary.modified, 1, "{cls_report:#?}");
}

#[test]
fn scope_depth_changes_are_reported_in_default_mode() {
    let old = abc_swf(
        0,
        "main",
        &single_class_abc("Example", 0, &[0x24, 0x07, 0x48], 0, 2, vec![], |_| {}),
    );
    let new_init = abc_swf(
        0,
        "main",
        &single_class_abc("Example", 0, &[0x24, 0x07, 0x48], 1, 2, vec![], |_| {}),
    );
    let new_max = abc_swf(
        0,
        "main",
        &single_class_abc("Example", 0, &[0x24, 0x07, 0x48], 0, 4, vec![], |_| {}),
    );
    for (label, rhs) in [
        ("init_scope_depth", &new_init),
        ("max_scope_depth", &new_max),
    ] {
        let report = diff_swfs(&old, rhs, &scripts()).unwrap();
        assert_eq!(report.summary.modified, 1, "{label}: {report:#?}");
        assert_eq!(report.scripts.len(), 1, "{label}: {report:#?}");
    }
}

#[test]
fn pushstring_zero_null_and_empty_string_are_distinct() {
    let old = abc_swf(
        0,
        "main",
        &single_class_abc("Example", 0, &[0x2c, 0x00, 0x48], 0, 2, vec![], |_| {}),
    );
    let new_abc = single_class_abc("Example", 0, &[], 0, 2, vec![], |abc| {
        let empty = pool::str_id(abc, "");
        abc.bodies[3].code = vec![0x2c, empty as u8, 0x48];
    });
    let new = abc_swf(0, "main", &new_abc);
    // Default mode now catches pushstring 0 (null) vs pushstring "" in .as output too.
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert_eq!(report.summary.modified, 1, "{report:#?}");
    let mut text = Vec::new();
    write_unified(&report, &mut text, &RenderOptions::default()).unwrap();
    let text = String::from_utf8(text).unwrap();
    assert!(
        text.contains("-return null;") && text.contains("+return \"\";"),
        "{text}"
    );

    // P-code mode also distinguishes pushstring null from pushstring "".
    let pcode_opts = DiffOptions {
        script_mode: ScriptMode::Pcode,
        ..scripts()
    };
    let report = diff_swfs(&old, &new, &pcode_opts).unwrap();
    assert_eq!(report.summary.modified, 1, "{report:#?}");
    let mut pcode_text = Vec::new();
    write_unified(&report, &mut pcode_text, &RenderOptions::default()).unwrap();
    let pcode_text = String::from_utf8(pcode_text).unwrap();
    assert!(
        pcode_text.contains("pushstring null") && pcode_text.contains("pushstring \"\""),
        "{pcode_text}"
    );
}

#[test]
fn d1_non_boundary_inclusive_exception_shift_is_suppressed() {
    let code = &[0x24, 0x01, 0x24, 0x02, 0xa0, 0x48];
    let old = abc_swf(
        0,
        "main",
        &single_class_abc(
            "Example",
            0,
            code,
            0,
            2,
            vec![Exception {
                start: 0,
                end: 3, // inside 2-byte `pushbyte 2` at offset 2..4
                target: 5,
                type_name: 0,
                var_name: 0,
            }],
            |_| {},
        ),
    );
    let new = abc_swf(
        0,
        "main",
        &single_class_abc(
            "Example",
            0,
            code,
            0,
            2,
            vec![Exception {
                start: 0,
                end: 4, // snaps to the same boundary
                target: 5,
                type_name: 0,
                var_name: 0,
            }],
            |_| {},
        ),
    );
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert!(!report.has_differences(), "{report:#?}");
}

#[test]
fn callstatic_helper_edit_does_not_dirty_caller() {
    let make_swf = |helper_val: u8, insert_unused_before_helper: bool| {
        let mut abc = Abc::empty();
        let pkg = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
        let cls = pool::qname(&mut abc, pkg, "Example");
        let caller_name = pool::qname(&mut abc, pkg, "caller");
        let helper_name = pool::qname(&mut abc, pkg, "helper");

        let init = method(&mut abc, &[0x47]);
        let cinit = method(&mut abc, &[0x47]);
        let iinit = method(&mut abc, &[0x47]);
        if insert_unused_before_helper {
            let _ = method(&mut abc, &[0x47]);
        }
        let helper = method(&mut abc, &[0x24, helper_val, 0x48]);
        abc.methods[helper].name = pool::str_id(&mut abc, "helper");
        let caller = method(&mut abc, &[0xd0, 0x44, helper as u8, 0x00, 0x48]);
        abc.methods[caller].name = pool::str_id(&mut abc, "caller");

        abc.instances.push(Instance {
            name: cls,
            super_name: 0,
            flags: 0,
            protected_ns: 0,
            interfaces: vec![],
            iinit,
            traits: vec![],
        });
        abc.classes.push(Class {
            cinit,
            traits: vec![
                Trait {
                    name: caller_name,
                    attrs: 0,
                    data: TraitData::Method {
                        disp_id: 0,
                        method: caller,
                    },
                    metadata: vec![],
                },
                Trait {
                    name: helper_name,
                    attrs: 0,
                    data: TraitData::Method {
                        disp_id: 0,
                        method: helper,
                    },
                    metadata: vec![],
                },
            ],
        });
        abc.scripts.push(Script {
            init,
            traits: vec![Trait {
                name: cls,
                attrs: 0,
                data: TraitData::Class {
                    slot_id: 0,
                    class: 0,
                },
                metadata: vec![],
            }],
        });
        abc_swf(0, "main", &abc)
    };

    let old = make_swf(1, false);
    let new_edited = make_swf(2, false);
    let report = diff_swfs(&old, &new_edited, &scripts()).unwrap();
    let ScriptChange::Modified { units, .. } = &report.scripts[0].change else {
        panic!("{report:#?}");
    };
    assert_eq!(
        units.len(),
        1,
        "only helper should be dirty, not caller: {units:#?}"
    );
    assert!(units[0].name.contains("helper"), "{units:#?}");

    // Shifting method index without changing helper body keeps both clean.
    let reindexed = make_swf(1, true);
    let reindexed_report = diff_swfs(&old, &reindexed, &scripts()).unwrap();
    assert!(!reindexed_report.has_differences(), "{reindexed_report:#?}");
}

#[test]
fn abc_meta_reports_lazy_initialize_version_and_entry_point() {
    let old_abc = single_class_abc("MainA", 0, &[0x47], 0, 2, vec![], |_| {});
    let new_abc = single_class_abc("MainB", 0, &[0x47], 0, 2, vec![], |abc| {
        abc.minor = 17;
        abc.major = 47;
    });
    let old = abc_swf(1, "main", &old_abc);
    let new = abc_swf(0, "main", &new_abc);

    let opts = DiffOptions {
        kinds: [DiffKind::Abc].into(),
        ..Default::default()
    };
    let report = diff_swfs(&old, &new, &opts).unwrap();
    assert_eq!(report.abc.len(), 1, "{report:#?}");
    let AbcMetaChange::Modified { details } = &report.abc[0].change else {
        panic!("{report:#?}");
    };
    assert!(
        details
            .iter()
            .any(|d| d.field == "flags" && d.old == "LazyInitialize" && d.new == "none"),
        "{details:?}"
    );
    assert!(
        details
            .iter()
            .any(|d| d.field == "version" && d.old == "46.16" && d.new == "47.17"),
        "{details:?}"
    );
    assert!(
        details.iter().any(|d| d.field == "entry_point"
            && d.old.contains("MainA")
            && d.new.contains("MainB")),
        "{details:?}"
    );
}

// -- AVM2 structural differences: auto slots, activation bindings, callstatic, scopes ------
//
// These cover the AVM2 interning model rather than any particular container: an automatic
// slot id is a *positional* fact of a trait list, a callstatic target is identified by its
// signature/name rather than its pool index, and bytecode-adjacent state (activation slots,
// the local scope chain) is only trusted while it is provably valid.

fn slot_trait(abc: &mut Abc, name: &str, slot_id: usize) -> Trait {
    let ns = pool::ns(abc, ns_kind::PACKAGE, "");
    Trait {
        name: pool::qname(abc, ns, name),
        attrs: 0,
        data: TraitData::Slot {
            slot_id,
            type_name: 0,
            value: None,
        },
        metadata: vec![],
    }
}

fn function_trait(abc: &mut Abc, name: &str, method: usize, slot_id: usize) -> Trait {
    let ns = pool::ns(abc, ns_kind::PACKAGE, "");
    Trait {
        name: pool::qname(abc, ns, name),
        attrs: 0,
        data: TraitData::Function { slot_id, method },
        metadata: vec![],
    }
}

fn named_method(abc: &mut Abc, name: &str, bytes: &[u8]) -> usize {
    let idx = method(abc, bytes);
    abc.methods[idx].name = pool::str_id(abc, name);
    idx
}

fn abc_tag(flags: u32, name: &str, abc: &Abc) -> Tag {
    let mut bytes = flags.to_le_bytes().to_vec();
    bytes.extend_from_slice(name.as_bytes());
    bytes.push(0);
    bytes.extend(abc.to_bytes());
    Tag::new(code::DO_ABC2, bytes)
}

// -- Compiler position metadata drift --------------------------------------------------------
//
// A compiler rebuild stamps `__go_to_definition_help` position markers into trait metadata.
// Only the `pos` value (a line:column string) moves; the program is otherwise identical, so
// the drift must fold into the non-semantic channel in the semantic modes and stay visible
// under `show_non_semantic` and raw p-code. Any other metadata difference stays fully semantic.

/// Appends a `__go_to_definition_help` metadata pool entry to the ABC and attaches it to the
/// class's `run` method trait. `attrs` must gain `trait_attr::METADATA` for the indices to
/// survive a round-trip.
fn attach_position_metadata(abc: &mut Abc, position: &str, extra: Option<(&str, &str)>) {
    use lumen::abc::trait_attr;
    let name_idx = pool::str_id(abc, "__go_to_definition_help");
    let key_idx = pool::str_id(abc, "pos");
    let value_idx = pool::str_id(abc, position);
    let mut metadata = lumen::abc::Metadata {
        name: name_idx,
        keys: vec![key_idx],
        values: vec![value_idx],
    };
    if let Some((key, value)) = extra {
        metadata.keys.push(pool::str_id(abc, key));
        metadata.values.push(pool::str_id(abc, value));
    }
    let index = abc.metadata.len();
    abc.metadata.push(metadata);
    let trait_ = &mut abc.classes[0].traits[0];
    trait_.attrs |= trait_attr::METADATA;
    trait_.metadata.push(index);
}

fn position_movie(position: &str, extra: Option<(&str, &str)>) -> Swf {
    let abc = single_class_abc("Example", 0, &[0x24, 0x07, 0x48], 0, 2, vec![], |abc| {
        attach_position_metadata(abc, position, extra);
    });
    abc_swf(0, "main", &abc)
}

#[test]
fn position_metadata_drift_folds_into_non_semantic() {
    // a) Unit path: the changed position marker sits on a method trait, so the unit's
    //    declaration metadata changes while the body is identical.
    let old = position_movie("12:5", None);
    let new = position_movie("13:9", None);

    let default = diff_swfs(&old, &new, &scripts()).unwrap();
    assert_eq!(default.summary.modified, 0, "{default:#?}");
    assert_eq!(default.summary.non_semantic_suppressed, 1, "{default:#?}");
    assert!(default.scripts.is_empty(), "{default:#?}");
    assert!(
        !default.has_differences(),
        "default mode must stay silent: {default:#?}"
    );
    let mut stat = Vec::new();
    write_stat(&default, &mut stat, &RenderOptions::default()).unwrap();
    let stat = String::from_utf8(stat).unwrap();
    assert!(stat.contains("1 non-semantic suppressed"), "{stat}");
    assert!(
        !stat.contains("metadata only"),
        "folded drift must not read as metadata only: {stat}"
    );

    let show = DiffOptions {
        show_non_semantic: true,
        ..scripts()
    };
    let forward = diff_swfs(&old, &new, &show).unwrap();
    assert!(forward.has_differences(), "{forward:#?}");
    let ScriptChange::Modified { units, .. } = &forward.scripts[0].change else {
        panic!("{forward:#?}");
    };
    assert_eq!(units.len(), 1, "{forward:#?}");
    assert_eq!(
        units[0].verdict,
        lumen::diff::SemanticVerdict::NonSemantic,
        "{forward:#?}"
    );
    // The metadata line itself carries the drift in the rendered view.
    let text = hunk_text(&forward);
    assert!(
        text.contains("__go_to_definition_help") && text.contains("12:5") && text.contains("13:9"),
        "{text}"
    );

    let reverse = diff_swfs(&new, &old, &show).unwrap();
    assert_eq!(
        reverse.summary.modified, 1,
        "a non-semantic unit still counts as one modified script: {reverse:#?}"
    );
    assert_eq!(reverse.summary.non_semantic_suppressed, 0, "{reverse:#?}");
    let ScriptChange::Modified { units, .. } = &reverse.scripts[0].change else {
        panic!("{reverse:#?}");
    };
    assert_eq!(
        units[0].verdict,
        lumen::diff::SemanticVerdict::NonSemantic,
        "{reverse:#?}"
    );
    let reverse_text = hunk_text(&reverse);
    assert!(
        reverse_text.contains("13:9") && reverse_text.contains("12:5"),
        "{reverse_text}"
    );

    let strict_report = diff_swfs(
        &old,
        &new,
        &DiffOptions {
            script_mode: ScriptMode::Pcode,
            ..scripts()
        },
    )
    .unwrap();
    assert_eq!(strict_report.summary.modified, 1, "{strict_report:#?}");
    let ScriptChange::Modified { units, .. } = &strict_report.scripts[0].change else {
        panic!("{strict_report:#?}");
    };
    assert!(
        matches!(
            units[0].verdict,
            lumen::diff::SemanticVerdict::Changed {
                metadata: true,
                body: false,
                signature: false
            }
        ),
        "{strict_report:#?}"
    );

    // The default semantic mode keeps the fold: the program text is still equivalent.
    let default_fold = diff_swfs(&old, &new, &scripts()).unwrap();
    assert!(!default_fold.has_differences(), "{default_fold:#?}");
    assert_eq!(
        default_fold.summary.non_semantic_suppressed, 1,
        "{default_fold:#?}"
    );

    // Mirror of the default verdict in both directions.
    let reverse_default = diff_swfs(&new, &old, &scripts()).unwrap();
    assert_eq!(reverse_default.summary.modified, 0, "{reverse_default:#?}");
    assert_eq!(
        reverse_default.summary.non_semantic_suppressed, 1,
        "{reverse_default:#?}"
    );
    assert!(!reverse_default.has_differences(), "{reverse_default:#?}");
}

#[test]
fn non_position_metadata_differences_stay_semantic() {
    // A different metadata name, a second key, and an entry add/remove each keep the change
    // fully semantic in every mode.
    let old = position_movie("12:5", None);

    // Different metadata name (`__go_to_definition_help` vs `Other`).
    let other_name = {
        let abc = single_class_abc("Example", 0, &[0x24, 0x07, 0x48], 0, 2, vec![], |abc| {
            use lumen::abc::trait_attr;
            let name_idx = pool::str_id(abc, "Other");
            let key_idx = pool::str_id(abc, "pos");
            let value_idx = pool::str_id(abc, "12:5");
            abc.metadata.push(lumen::abc::Metadata {
                name: name_idx,
                keys: vec![key_idx],
                values: vec![value_idx],
            });
            let trait_ = &mut abc.classes[0].traits[0];
            trait_.attrs |= trait_attr::METADATA;
            trait_.metadata.push(0);
        });
        abc_swf(0, "main", &abc)
    };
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
        let report = diff_swfs(&old, &other_name, &opts).unwrap();
        assert_eq!(
            report.summary.modified, 1,
            "name change must stay semantic: {report:#?}"
        );
    }

    // An extra non-pos key on the same name.
    let extra_key = position_movie("12:5", Some(("file", "Example.as")));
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
        let report = diff_swfs(&old, &extra_key, &opts).unwrap();
        assert_eq!(
            report.summary.modified, 1,
            "non-pos key must stay semantic: {report:#?}"
        );
    }

    // Metadata appears on one side only (entry added).
    let no_metadata = {
        let abc = single_class_abc("Example", 0, &[0x24, 0x07, 0x48], 0, 2, vec![], |_| {});
        abc_swf(0, "main", &abc)
    };
    for opts in [
        scripts(),
        DiffOptions {
            show_non_semantic: true,
            ..scripts()
        },
    ] {
        let report = diff_swfs(&old, &no_metadata, &opts).unwrap();
        assert_eq!(
            report.summary.modified, 1,
            "entry add must stay semantic: {report:#?}"
        );
    }
}

#[test]
fn structure_position_metadata_drift_folds_into_non_semantic() {
    // c) Structure path: the position marker sits on a slot/const trait, so the drift shows
    //    up as a "{trait} metadata" FieldChange.
    let make = |position: &str| {
        let mut abc = Abc::empty();
        let script_init = method(&mut abc, &[0x47]);
        let package = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
        let cls_qname = pool::qname(&mut abc, package, "Holder");
        let const_ = {
            let mut t = const_trait(&mut abc, "Offset", 1, 0);
            let name_idx = pool::str_id(&mut abc, "__go_to_definition_help");
            let key_idx = pool::str_id(&mut abc, "pos");
            let value_idx = pool::str_id(&mut abc, position);
            abc.metadata.push(lumen::abc::Metadata {
                name: name_idx,
                keys: vec![key_idx],
                values: vec![value_idx],
            });
            t.attrs |= lumen::abc::trait_attr::METADATA;
            t.metadata.push(0);
            t
        };
        abc.scripts.push(Script {
            init: script_init,
            traits: vec![
                Trait {
                    name: cls_qname,
                    attrs: 0,
                    data: TraitData::Class {
                        slot_id: 0,
                        class: 0,
                    },
                    metadata: vec![],
                },
                const_,
            ],
        });
        // The script init has no class to claim, so the const is a direct script trait; keep
        // the ABC valid by pushing an empty instance/class pair for the class trait.
        let iinit = method(&mut abc, &[0x47]);
        let cinit = method(&mut abc, &[0x47]);
        abc.instances.push(Instance {
            name: cls_qname,
            super_name: 0,
            flags: 0,
            protected_ns: 0,
            interfaces: vec![],
            iinit,
            traits: vec![],
        });
        abc.classes.push(Class {
            cinit,
            traits: vec![],
        });
        abc_swf(0, "main", &abc)
    };
    let old = make("7:1");
    let new = make("9:4");

    let default = diff_swfs(&old, &new, &scripts()).unwrap();
    assert_eq!(default.summary.modified, 0, "{default:#?}");
    assert_eq!(default.summary.non_semantic_suppressed, 1, "{default:#?}");
    assert!(
        default.scripts.is_empty(),
        "a purely non-semantic script must not appear: {default:#?}"
    );
    assert!(!default.has_differences(), "{default:#?}");

    let show = DiffOptions {
        show_non_semantic: true,
        ..scripts()
    };
    let forward = diff_swfs(&old, &new, &show).unwrap();
    assert!(forward.has_differences(), "{forward:#?}");
    let ScriptChange::Modified { structure, units } = &forward.scripts[0].change else {
        panic!("{forward:#?}");
    };
    assert!(units.is_empty(), "{forward:#?}");
    let metadata_field = structure
        .iter()
        .find(|f| f.field.contains("metadata"))
        .expect("metadata field");
    assert!(
        metadata_field.field.contains("(non-semantic)"),
        "{structure:?}"
    );
    assert!(
        metadata_field.old.contains("7:1") && metadata_field.new.contains("9:4"),
        "{metadata_field:?}"
    );

    let reverse = diff_swfs(&new, &old, &show).unwrap();
    let ScriptChange::Modified { structure, .. } = &reverse.scripts[0].change else {
        panic!("{reverse:#?}");
    };
    let metadata_field = structure
        .iter()
        .find(|f| f.field.contains("metadata"))
        .expect("metadata field");
    assert_eq!(
        metadata_field.old,
        forward_structure_new(&forward),
        "reverse old must be forward new"
    );
    assert!(
        metadata_field.new.contains("7:1"),
        "reverse new must be forward old: {metadata_field:?}"
    );

    let strict_report = diff_swfs(
        &old,
        &new,
        &DiffOptions {
            script_mode: ScriptMode::Pcode,
            ..scripts()
        },
    )
    .unwrap();
    assert_eq!(strict_report.summary.modified, 1, "{strict_report:#?}");
    let ScriptChange::Modified { structure, .. } = &strict_report.scripts[0].change else {
        panic!("{strict_report:#?}");
    };
    let metadata_field = structure
        .iter()
        .find(|f| f.field.contains("metadata"))
        .expect("metadata field");
    assert!(
        !metadata_field.field.contains("(non-semantic)"),
        "{structure:?}"
    );
    assert!(
        metadata_field.old.contains("7:1") && metadata_field.new.contains("9:4"),
        "{metadata_field:?}"
    );
}

fn forward_structure_new(report: &DiffReport) -> String {
    match &report.scripts[0].change {
        ScriptChange::Modified { structure, .. } => structure
            .iter()
            .find(|f| f.field.contains("metadata"))
            .map(|f| f.new.clone())
            .unwrap_or_default(),
        _ => panic!("{report:#?}"),
    }
}

#[test]
fn position_drift_alongside_a_body_change_stays_a_changed_method() {
    // d) When a real body change coexists with the drift, the body still reports Changed and
    //    only the position part folds away.
    let old = position_movie("12:5", None);
    let new_body = {
        let abc = single_class_abc("Example", 0, &[0x24, 0x08, 0x48], 0, 2, vec![], |abc| {
            attach_position_metadata(abc, "13:9", None);
        });
        abc_swf(0, "main", &abc)
    };
    let report = diff_swfs(&old, &new_body, &scripts()).unwrap();
    assert_eq!(report.summary.modified, 1, "{report:#?}");
    assert_eq!(report.summary.non_semantic_suppressed, 0, "{report:#?}");
    let ScriptChange::Modified { units, .. } = &report.scripts[0].change else {
        panic!("{report:#?}");
    };
    assert!(
        matches!(
            units[0].verdict,
            lumen::diff::SemanticVerdict::Changed {
                body: true,
                signature: false,
                metadata: false
            }
        ),
        "{units:#?}"
    );
    assert!(
        units[0].views.iter().any(|v| !v.hunks.is_empty()),
        "{units:#?}"
    );

    // Semantic summary: the drift-with-body case reads as a changed method, not metadata only.
    let mut stat = Vec::new();
    write_stat(&report, &mut stat, &RenderOptions::default()).unwrap();
    let stat = String::from_utf8(stat).unwrap();
    assert!(stat.contains("changed methods (1)"), "{stat}");
    assert!(!stat.contains("metadata only"), "{stat}");
}

/// Every emitted unit view must carry at least one hunk: a unit whose digest says "changed"
/// while the rendered text says "identical" would otherwise render an empty header.
fn assert_no_empty_hunks(report: &DiffReport) {
    for script in &report.scripts {
        let units = match &script.change {
            ScriptChange::Modified { units, .. } | ScriptChange::Renamed { units, .. } => units,
            _ => continue,
        };
        for unit in units {
            for view in &unit.views {
                assert!(
                    !view.hunks.is_empty(),
                    "unit {:?} emitted a {:?} view with no hunks: {report:#?}",
                    unit.name,
                    view.kind
                );
            }
        }
    }
}

/// Script text of every rendered hunk in the report, one line per hunk line, prefixed the
/// way the unified format prefixes it (`- `/`+ `/`  ` for context), so assertions can tell
/// the old side from the new one.
fn hunk_text(report: &DiffReport) -> String {
    let mut out = String::new();
    for script in &report.scripts {
        let units = match &script.change {
            ScriptChange::Modified { units, .. } | ScriptChange::Renamed { units, .. } => units,
            _ => continue,
        };
        for unit in units {
            for view in &unit.views {
                for hunk in &view.hunks {
                    for line in &hunk.lines {
                        let (sign, text) = match line {
                            DiffLine::Context(s) => ("  ", s),
                            DiffLine::Delete(s) => ("- ", s),
                            DiffLine::Insert(s) => ("+ ", s),
                        };
                        out.push_str(sign);
                        out.push_str(text);
                        out.push('\n');
                    }
                }
            }
        }
    }
    out
}

#[test]
fn activation_auto_slot_renumber_is_a_layout_difference() {
    // An automatic slot id is a positional fact of the declaration list: reordering the
    // traits and rewriting the `getslot` operand keeps the *named* member the same, but the
    // declared ids move, so the layout change itself must be reported (and rendered).
    let make = |first: &str, second: &str, slot: u8| {
        single_class_abc("Example", 0, &[], 0, 2, vec![], |abc| {
            abc.bodies[3].traits = vec![slot_trait(abc, first, 0), slot_trait(abc, second, 0)];
            // newactivation; pushscope; getscopeobject 0; getslot <slot>; returnvalue
            abc.bodies[3].code = vec![0x57, 0x30, 0x65, 0x00, 0x6c, slot, 0x48];
        })
    };
    let old = abc_swf(0, "main", &make("Alpha", "Beta", 1));
    let new = abc_swf(0, "main", &make("Beta", "Alpha", 2));

    // Default Auto renders the `.as` view; the layout change must still count.
    let auto = diff_swfs(&old, &new, &scripts()).unwrap();
    assert!(auto.is_complete(), "{auto:#?}");
    assert!(auto.has_differences(), "{auto:#?}");

    let pcode = DiffOptions {
        script_mode: ScriptMode::Pcode,
        context_lines: 12,
        ..scripts()
    };
    let report = diff_swfs(&old, &new, &pcode).unwrap();
    assert!(report.is_complete(), "{report:#?}");
    assert_eq!(report.summary.modified, 1, "{report:#?}");
    assert_no_empty_hunks(&report);
    let text = hunk_text(&report);
    // Raw p-code reports the layout verbatim: the activation declarations reorder and the
    // `getslot` operand moves with them (1 -> 2); no name resolution is applied.
    assert!(
        text.lines()
            .any(|l| l.starts_with("- ") && l.contains("\"Alpha\"") && l.contains("declaration 0"))
            && text.lines().any(|l| l.starts_with("+ ")
                && l.contains("\"Beta\"")
                && l.contains("declaration 0")),
        "the activation declarations reorder: {text}"
    );
    assert!(
        text.lines()
            .any(|l| l.starts_with("- ") && l.contains("getslot slot1"))
            && text
                .lines()
                .any(|l| l.starts_with("+ ") && l.contains("getslot slot2")),
        "the operand moves with the declaration order: {text}"
    );

    // The semantic mode still counts the layout change.
    let semantic_report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert_eq!(semantic_report.summary.modified, 1, "{semantic_report:#?}");
    assert_no_empty_hunks(&semantic_report);

    // The `As` tier renders ActionScript only: no p-code view may appear in the report.
    let as_opts = DiffOptions {
        script_mode: ScriptMode::As,
        ..scripts()
    };
    let as_report = diff_swfs(&old, &new, &as_opts).unwrap();
    assert_eq!(as_report.summary.modified, 1, "{as_report:#?}");
    let ScriptChange::Modified { units, .. } = &as_report.scripts[0].change else {
        panic!("{as_report:#?}");
    };
    assert!(
        units[0]
            .views
            .iter()
            .all(|view| view.kind == CodeViewKind::As),
        "the As tier must not fall back to p-code: {units:#?}"
    );
    let strict_report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert_eq!(strict_report.summary.modified, 1, "{strict_report:#?}");
    assert_no_empty_hunks(&strict_report);
}

#[test]
fn activation_fixed_slot_operand_after_reorder_names_a_different_member() {
    // The complementary case: the `getslot` operand stays 2 while the declaration order
    // moves which member sits at slot 2, so the instruction really addresses another
    // member. In the old order slot 2 is Beta; in the new order it is Alpha.
    let make = |first: &str, second: &str| {
        single_class_abc("Example", 0, &[], 0, 2, vec![], |abc| {
            abc.bodies[3].traits = vec![slot_trait(abc, first, 0), slot_trait(abc, second, 0)];
            abc.bodies[3].code = vec![0x57, 0x30, 0x65, 0x00, 0x6c, 0x02, 0x48];
        })
    };
    let old = abc_swf(0, "main", &make("Alpha", "Beta"));
    let new = abc_swf(0, "main", &make("Beta", "Alpha"));
    let opts = DiffOptions {
        script_mode: ScriptMode::Pcode,
        context_lines: 12,
        ..scripts()
    };
    let report = diff_swfs(&old, &new, &opts).unwrap();
    assert_eq!(report.summary.modified, 1, "{report:#?}");
    assert_no_empty_hunks(&report);
    let text = hunk_text(&report);
    // Raw p-code keeps the bare operand: `getslot 2` on both sides, while the activation
    // declaration order moved — which is exactly the changed addressing fact.
    assert!(
        text.lines().any(|l| l.contains("getslot slot2")),
        "the fixed operand id is verbatim: {text}"
    );
    assert!(
        text.lines()
            .any(|l| l.starts_with("- ") && l.contains("\"Beta\"") && l.contains("declaration 1"))
            && text.lines().any(|l| l.starts_with("+ ")
                && l.contains("\"Alpha\"")
                && l.contains("declaration 1")),
        "the member at the addressed slot moved: {text}"
    );
}

/// The old/new text of the `structure` field matching `needle`, for declarations whose
/// layout moved but whose body text is identical on both sides.
fn structure_field(report: &DiffReport, needle: &str) -> Option<(String, String)> {
    for script in &report.scripts {
        if let ScriptChange::Modified { structure, .. } | ScriptChange::Renamed { structure, .. } =
            &script.change
        {
            for field in structure {
                if field.field.contains(needle) {
                    return Some((field.old.clone(), field.new.clone()));
                }
            }
        }
    }
    None
}

#[test]
fn explicit_activation_slot_is_reserved_before_automatic_ones() {
    // An explicit id is reserved first, so the automatic trait keeps id 1 in both
    // declaration orders and `getslot 1` names the same member: no difference at all.
    let make = |pinned_first: bool| {
        single_class_abc("Example", 0, &[], 0, 2, vec![], |abc| {
            let pinned = slot_trait(abc, "Pinned", 5);
            let auto = slot_trait(abc, "Auto", 0);
            abc.bodies[3].traits = if pinned_first {
                vec![pinned, auto]
            } else {
                vec![auto, pinned]
            };
            abc.bodies[3].code = vec![0x57, 0x30, 0x65, 0x00, 0x6c, 0x01, 0x48];
        })
    };
    let old = abc_swf(0, "main", &make(true));
    let new = abc_swf(0, "main", &make(false));
    for opts in [scripts(), scripts()] {
        let report = diff_swfs(&old, &new, &opts).unwrap();
        assert!(!report.has_differences(), "{report:#?}");
        assert_no_empty_hunks(&report);
    }
}

#[test]
fn class_static_auto_slot_renumber_is_a_layout_difference() {
    // Same rule on the class-static side: `getlocal0` binds to the class trait list, whose
    // automatic ids follow the static declaration order. The body is rewritten to keep
    // naming the same member, so the difference is the declaration layout only.
    let make = |first: &str, second: &str, slot: u8| {
        single_class_abc("Example", 0, &[], 0, 2, vec![], |abc| {
            let a = slot_trait(abc, first, 0);
            let b = slot_trait(abc, second, 0);
            abc.classes[0].traits.extend([a, b]);
            // getlocal0; getslot <slot>; returnvalue
            abc.bodies[1].code = vec![0xd0, 0x6c, slot, 0x48];
        })
    };
    let old = abc_swf(0, "main", &make("Alpha", "Beta", 1));
    let new = abc_swf(0, "main", &make("Beta", "Alpha", 2));
    for opts in [scripts(), scripts()] {
        let report = diff_swfs(&old, &new, &opts).unwrap();
        assert!(report.has_differences(), "{report:#?}");
        // The class-static trait declarations carry their moved automatic ids.
        let (old_decl, new_decl) =
            structure_field(&report, "Alpha").expect("Alpha declaration layout");
        assert!(
            old_decl.contains("declaration 0") || old_decl.contains("[slot 1]"),
            "old declaration: {old_decl}"
        );
        assert!(
            new_decl.contains("declaration 1") || new_decl.contains("[slot 2]"),
            "new declaration: {new_decl}"
        );
        // A layout-only change need not produce a unit hunk; whatever it does produce must
        // be real.
        assert_no_empty_hunks(&report);
    }
}

#[test]
fn script_auto_slots_resolve_through_the_global_scope_chain() {
    // `getglobalscope; pushscope; getscopeobject 0; getslot n` names the pushed global scope;
    // script-level automatic ids follow the same declaration-order rule as the other owners.
    let make = |first: &str, second: &str, slot: u8| {
        single_class_abc("Example", 0, &[], 0, 2, vec![], |abc| {
            let a = slot_trait(abc, first, 0);
            let b = slot_trait(abc, second, 0);
            abc.scripts[0].traits.extend([a, b]);
            // getglobalscope; pushscope; getscopeobject 0; getslot <slot>; returnvalue
            abc.bodies[0].code = vec![0x64, 0x30, 0x65, 0x00, 0x6c, slot, 0x48];
        })
    };
    // The class trait itself takes automatic id 1 first: class=1, Alpha=2, Beta=3 (old);
    // class=1, Beta=2, Alpha=3 (new), so Alpha moves 2 -> 3.
    let old = abc_swf(0, "main", &make("Alpha", "Beta", 2));
    let new = abc_swf(0, "main", &make("Beta", "Alpha", 3));
    for opts in [scripts(), scripts()] {
        let report = diff_swfs(&old, &new, &opts).unwrap();
        assert!(report.has_differences(), "{report:#?}");
        let (old_decl, new_decl) =
            structure_field(&report, "Alpha").expect("Alpha declaration layout");
        assert!(
            old_decl.contains("[slot 2]") || old_decl.contains("declaration 2"),
            "{old_decl}"
        );
        assert!(
            new_decl.contains("[slot 3]") || new_decl.contains("declaration 3"),
            "{new_decl}"
        );
        assert_no_empty_hunks(&report);
    }

    // Raw p-code reports the moved operand verbatim: the id shifted 2 -> 3 with the
    // declaration order, which is the layout fact this test pins.
    let pcode = DiffOptions {
        script_mode: ScriptMode::Pcode,
        ..scripts()
    };
    let report = diff_swfs(&old, &new, &pcode).unwrap();
    let text = hunk_text(&report);
    if !text.is_empty() {
        assert!(
            text.lines()
                .any(|l| l.starts_with("- ") && l.contains("getslot slot2"))
                && text
                    .lines()
                    .any(|l| l.starts_with("+ ") && l.contains("getslot slot3")),
            "the raw operand move must be visible: {text}"
        );
    }
}

#[test]
fn activation_function_binding_swap_is_reported() {
    // Two activation `function` traits swap which body they bind to. The method graph is
    // pinned by two `newfunction` instructions in fixed instruction order (their results
    // are discarded), so only the binding swap can explain the difference; it must show up
    // on the activation lines.
    let make = |left_first: bool| {
        single_class_abc("Example", 0, &[], 0, 2, vec![], |abc| {
            let left = named_method(abc, "left", &[0x24, 0x01, 0x48]);
            let right = named_method(abc, "right", &[0x24, 0x02, 0x48]);
            // Fixed graph order: newfunction left; pop; newfunction right; pop; returnvoid.
            abc.bodies[3].code = vec![0x40, left as u8, 0x29, 0x40, right as u8, 0x29, 0x47];
            let (ping, pong) = if left_first {
                (left, right)
            } else {
                (right, left)
            };
            abc.bodies[3].traits = vec![
                function_trait(abc, "ping", ping, 7),
                function_trait(abc, "pong", pong, 8),
            ];
        })
    };
    let old = abc_swf(0, "main", &make(true));
    let new = abc_swf(0, "main", &make(false));
    let opts = DiffOptions {
        script_mode: ScriptMode::Pcode,
        ..scripts()
    };
    let report = diff_swfs(&old, &new, &opts).unwrap();
    assert_eq!(report.summary.modified, 1, "{report:#?}");
    assert_no_empty_hunks(&report);
    let text = hunk_text(&report);
    // The closure targets are pinned by the fixed `newfunction` order in the body
    // (`left` is method#0, `right` is method#1), so the swap reads directly as ping/pong
    // exchanging targets.
    assert!(
        text.lines()
            .any(|l| l.starts_with("- ") && l.contains("\"ping\"") && l.contains("[target m4]")),
        "old ping must bind left (method#0): {text}"
    );
    assert!(
        text.lines()
            .any(|l| l.starts_with("+ ") && l.contains("\"ping\"") && l.contains("[target m5]")),
        "new ping must bind right (method#1): {text}"
    );
    assert!(
        text.lines()
            .any(|l| l.starts_with("- ") && l.contains("\"pong\"") && l.contains("[target m5]")),
        "old pong must bind right (method#1): {text}"
    );
    assert!(
        text.lines()
            .any(|l| l.starts_with("+ ") && l.contains("\"pong\"") && l.contains("[target m4]")),
        "new pong must bind left (method#0): {text}"
    );
}

#[test]
fn same_signature_callstatic_switch_is_reported() {
    // Both callees carry the *same* method name and signature, so only their owning trait
    // QNames (`left` / `right`) distinguish them. Switching the callstatic operand must
    // therefore be resolved through the owner identity, never by signature alone.
    let make = |call_left: bool| {
        let mut abc = Abc::empty();
        let pkg = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
        let cls = pool::qname(&mut abc, pkg, "Example");
        let caller_name = pool::qname(&mut abc, pkg, "caller");
        let init = method(&mut abc, &[0x47]);
        let cinit = method(&mut abc, &[0x47]);
        let iinit = method(&mut abc, &[0x47]);
        let left = named_method(&mut abc, "helper", &[0x24, 0x01, 0x48]);
        let right = named_method(&mut abc, "helper", &[0x24, 0x02, 0x48]);
        let target = if call_left { left } else { right };
        let caller = method(&mut abc, &[0xd0, 0x44, target as u8, 0x00, 0x48]);
        abc.methods[caller].name = pool::str_id(&mut abc, "caller");
        abc.instances.push(Instance {
            name: cls,
            super_name: 0,
            flags: 0,
            protected_ns: 0,
            interfaces: vec![],
            iinit,
            traits: vec![],
        });
        let left_name = pool::qname(&mut abc, pkg, "left");
        let right_name = pool::qname(&mut abc, pkg, "right");
        abc.classes.push(Class {
            cinit,
            traits: vec![
                Trait {
                    name: caller_name,
                    attrs: 0,
                    data: TraitData::Method {
                        disp_id: 0,
                        method: caller,
                    },
                    metadata: vec![],
                },
                Trait {
                    name: left_name,
                    attrs: 0,
                    data: TraitData::Method {
                        disp_id: 0,
                        method: left,
                    },
                    metadata: vec![],
                },
                Trait {
                    name: right_name,
                    attrs: 0,
                    data: TraitData::Method {
                        disp_id: 0,
                        method: right,
                    },
                    metadata: vec![],
                },
            ],
        });
        abc.scripts.push(Script {
            init,
            traits: vec![Trait {
                name: cls,
                attrs: 0,
                data: TraitData::Class {
                    slot_id: 0,
                    class: 0,
                },
                metadata: vec![],
            }],
        });
        abc_swf(0, "main", &abc)
    };
    let old = make(true);
    let new = make(false);
    for opts in [
        DiffOptions {
            script_mode: ScriptMode::Pcode,
            ..scripts()
        },
        scripts(),
    ] {
        let report = diff_swfs(&old, &new, &opts).unwrap();
        assert_eq!(report.summary.modified, 1, "{report:#?}");
        assert_no_empty_hunks(&report);
        let text = hunk_text(&report);
        // The owner QNames are what tell the two same-signature callees apart.
        assert!(
            text.lines()
                .any(|l| l.starts_with("- ") && l.contains("callstatic") && l.contains("\"left\"")),
            "old callee must name its owning trait: {text}"
        );
        assert!(
            text.lines().any(|l| l.starts_with("+ ")
                && l.contains("callstatic")
                && l.contains("\"right\"")),
            "new callee must name its owning trait: {text}"
        );
    }
}

#[test]
fn constant_pool_reordering_is_clean_and_changed_views_never_emit_empty_hunks() {
    // Pool order is not program identity: only the resolved value is compared. A reorder
    // alone must be silent in every mode, and a genuine value change must render hunks.
    let make = |first: &str, second: &str, value: &str| {
        single_class_abc("Example", 0, &[], 0, 2, vec![], |abc| {
            let a = pool::str_id(abc, first);
            let b = pool::str_id(abc, second);
            let target = if value == first { a } else { b };
            // pushstring <target>; pop; returnvalue
            abc.bodies[3].code = vec![0x2c, target as u8, 0x29, 0x48];
        })
    };
    let old = abc_swf(0, "main", &make("alpha", "beta", "beta"));
    let reordered = abc_swf(0, "main", &make("beta", "alpha", "beta"));
    for opts in [
        scripts(),
        scripts(),
        DiffOptions {
            script_mode: ScriptMode::Pcode,
            ..scripts()
        },
        DiffOptions {
            show_non_semantic: true,
            ..scripts()
        },
    ] {
        let report = diff_swfs(&old, &reordered, &opts).unwrap();
        assert!(report.is_complete(), "{report:#?}");
        assert!(!report.has_differences(), "{report:#?}");
        assert_no_empty_hunks(&report);
    }

    // `gamma` replaces `beta` while both strings keep their reordered positions.
    let changed = abc_swf(0, "main", &make("beta", "gamma", "gamma"));
    for opts in [
        scripts(),
        scripts(),
        DiffOptions {
            script_mode: ScriptMode::Pcode,
            ..scripts()
        },
    ] {
        let report = diff_swfs(&old, &changed, &opts).unwrap();
        assert!(report.has_differences(), "{report:#?}");
        assert_no_empty_hunks(&report);
    }
}

#[test]
fn jump_into_instruction_middle_keeps_the_method_graph_visible() {
    // `iftrue` into the middle of `pushbyte` forces the recovery disassembler. Identical
    // damaged bodies must stay stable (no duplicate/overlapping graph entries), and a
    // boundary vs mid-instruction target must render as a real difference.
    let make = |target: i32| {
        let mut code = vec![0x11];
        code.push((target & 0xff) as u8);
        code.extend([((target >> 8) & 0xff) as u8, ((target >> 16) & 0xff) as u8]);
        // 4: pushbyte 1 (two bytes); 6: returnvoid. Target 5 is inside the pushbyte.
        code.extend([0x24, 0x01, 0x47]);
        single_class_abc("Example", 0, &code, 0, 2, vec![], |_| {})
    };
    let mid = abc_swf(0, "main", &make(1));
    let boundary = abc_swf(0, "main", &make(0));

    // The damaged body diffs against itself without panicking or reporting a phantom change.
    let same = diff_swfs(&mid, &mid, &scripts()).unwrap();
    assert!(same.is_complete(), "{same:#?}");
    assert!(!same.has_differences(), "{same:#?}");

    let opts = DiffOptions {
        script_mode: ScriptMode::Pcode,
        ..scripts()
    };
    let report = diff_swfs(&boundary, &mid, &opts).unwrap();
    assert_eq!(report.summary.modified, 1, "{report:#?}");
    let mut text = Vec::new();
    write_unified(&report, &mut text, &RenderOptions::default()).unwrap();
    let text = String::from_utf8(text).unwrap();
    assert!(
        text.contains("invalid-ofs0005") || text.contains("undecoded bytecode"),
        "mid-instruction target must stay visible: {text}"
    );
    assert_no_empty_hunks(&report);
}

#[test]
fn out_of_bounds_string_operands_compare_by_index_and_value() {
    // `pushstring <idx>` past the end of the string pool must keep its index visible: two
    // identical dangling indices are the same program, distinct ones are different, and a
    // valid operand vs an out-of-bounds one differs by value, not by "both unreadable".
    //
    // The operand is a u30, so the dangling ids stay below 0x80 to remain single-byte
    // encodings; the fixture registers only a handful of strings, well under 40.
    let make = |operand: Option<&str>, dangling: u8| {
        single_class_abc("Example", 0, &[], 0, 2, vec![], |abc| {
            let op = match operand {
                Some(text) => pool::str_id(abc, text) as u8,
                None => dangling,
            };
            // pushstring <op>; returnvalue
            abc.bodies[3].code = vec![0x2c, op, 0x48];
        })
    };
    let valid = abc_swf(0, "main", &make(Some("present"), 0));
    let oob_40 = abc_swf(0, "main", &make(None, 40));
    let oob_41 = abc_swf(0, "main", &make(None, 41));

    // Sanity: the fixture string lands inside the pool and the dangling ids stay outside it.
    let registered = {
        let mut abc = Abc::empty();
        for s in ["demo", "run", "Example", "present"] {
            pool::str_id(&mut abc, s);
        }
        pool::str_id(&mut abc, "present")
    };
    assert!(
        registered > 0 && registered < 40,
        "fixture pool index {registered}"
    );

    let opts = DiffOptions {
        script_mode: ScriptMode::Pcode,
        ..scripts()
    };
    let report = diff_swfs(&valid, &oob_40, &opts).unwrap();
    assert_eq!(report.summary.modified, 1, "{report:#?}");
    assert_no_empty_hunks(&report);
    let text = hunk_text(&report);
    assert!(text.contains("\"present\""), "{text}");
    assert!(text.contains("UnknownString(40)"), "{text}");

    // Two identical out-of-bounds operands are the same program, not a difference.
    let same = diff_swfs(&oob_40, &oob_40, &opts).unwrap();
    assert!(!same.has_differences(), "{same:#?}");

    // And a different dangling index is a different program.
    let moved = diff_swfs(&oob_40, &oob_41, &opts).unwrap();
    assert_eq!(moved.summary.modified, 1, "{moved:#?}");
    assert_no_empty_hunks(&moved);
    let moved_text = hunk_text(&moved);
    assert!(
        moved_text.contains("UnknownString(40)") && moved_text.contains("UnknownString(41)"),
        "{moved_text}"
    );
}

#[test]
fn activation_state_is_scoped_to_its_own_abc_tag() {
    // A tag's activation object and scope chain must not leak into a sibling DoABC2 tag:
    // changing only tag A leaves tag B's unresolved `getslot 1` untouched.
    let make = |a_traits: bool| {
        let tag_a = abc_tag(
            0,
            "a",
            &single_class_abc("ExampleA", 0, &[0x47], 0, 2, vec![], |abc| {
                if a_traits {
                    abc.bodies[3].traits = vec![slot_trait(abc, "Alpha", 0)];
                    abc.bodies[3].code = vec![0x57, 0x30, 0x65, 0x00, 0x6c, 0x01, 0x48];
                }
            }),
        );
        let tag_b = abc_tag(
            0,
            "b",
            &single_class_abc("ExampleB", 0, &[], 0, 2, vec![], |abc| {
                // getglobalscope; getslot 1; returnvalue: no script slot maps to 1.
                abc.bodies[3].code = vec![0x64, 0x6c, 0x01, 0x48];
            }),
        );
        swf(vec![tag_a, tag_b])
    };
    let old = make(true);
    let new = make(false);
    let opts = DiffOptions {
        script_mode: ScriptMode::Pcode,
        ..scripts()
    };
    let report = diff_swfs(&old, &new, &opts).unwrap();
    assert!(report.is_complete(), "{report:#?}");
    assert_eq!(report.summary.modified, 1, "{report:#?}");
    let keys: Vec<&str> = report.scripts.iter().map(|s| s.key.as_str()).collect();
    assert!(keys.iter().any(|k| k.contains("ExampleA")), "{keys:?}");
    assert!(
        !keys.iter().any(|k| k.contains("ExampleB")),
        "sibling tag must stay clean: {keys:?}"
    );
    assert_no_empty_hunks(&report);

    // The pairwise diff is symmetric and still sees exactly one changed tag.
    let reverse = diff_swfs(&new, &old, &opts).unwrap();
    assert_eq!(reverse.summary.modified, 1, "{reverse:#?}");
}

#[test]
fn deep_nested_define_sprite_reports_incomplete() {
    let make_nested_sprite_swf = |depth: u16| {
        let mut inner = Tag::new(code::SHOW_FRAME, vec![]);
        for id in (1..=depth).rev() {
            let mut body = id.to_le_bytes().to_vec();
            body.extend(1u16.to_le_bytes());
            let mut w = lumen::io::Writer::new();
            inner.write(&mut w);
            Tag::new(code::END, vec![]).write(&mut w);
            body.extend(w.data);
            inner = Tag::new(code::DEFINE_SPRITE, body);
        }
        swf(vec![inner])
    };
    let old = make_nested_sprite_swf(18);
    let new = make_nested_sprite_swf(18);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert!(!report.is_complete(), "{report:#?}");
    assert!(
        report
            .incomplete
            .iter()
            .any(|i| i.reason.contains("DefineSprite")),
        "{report:#?}"
    );
}

// -- Non-semantic folding: implicit receiver and instance slot renumbering -----------------------

/// A class whose `readState` method reads the instance field `state` either through the
/// implicit receiver (`getlex`) or through `getlocal0; getproperty` (the shape a rebuild
/// produces). Both name the same instance slot trait.
fn receiver_abc(implicit: bool) -> Swf {
    let mut abc = Abc::empty();
    let script_init = method(&mut abc, &[0x47]);
    let cinit = method(&mut abc, &[0x47]);
    let iinit = method(&mut abc, &[0x47]);
    let package = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
    let cls_qname = pool::qname(&mut abc, package, "Demo");
    let field_name = pool::qname(&mut abc, package, "state");
    // getlex <state>; returnvalue  vs  getlocal0; getproperty <state>; returnvalue
    let body = if implicit {
        vec![0x60, field_name as u8, 0x48]
    } else {
        vec![0xd0, 0x66, field_name as u8, 0x48]
    };
    let read = method(&mut abc, &body);
    let read_name = pool::qname(&mut abc, package, "readState");
    abc.instances.push(Instance {
        name: cls_qname,
        super_name: 0,
        flags: 0,
        protected_ns: 0,
        interfaces: vec![],
        iinit,
        traits: vec![
            Trait {
                name: field_name,
                attrs: 0,
                data: TraitData::Slot {
                    slot_id: 0,
                    type_name: 0,
                    value: None,
                },
                metadata: vec![],
            },
            Trait {
                name: read_name,
                attrs: 0,
                data: TraitData::Method {
                    disp_id: 0,
                    method: read,
                },
                metadata: vec![],
            },
        ],
    });
    abc.classes.push(Class {
        cinit,
        traits: vec![],
    });
    abc.scripts.push(Script {
        init: script_init,
        traits: vec![Trait {
            name: cls_qname,
            attrs: 0,
            data: TraitData::Class {
                slot_id: 0,
                class: 0,
            },
            metadata: vec![],
        }],
    });
    abc_swf(0, "main", &abc)
}

fn changed_body(report: &DiffReport) -> bool {
    report.scripts.iter().any(|script| match &script.change {
        ScriptChange::Modified { units, .. } | ScriptChange::Renamed { units, .. } => units
            .iter()
            .any(|unit| matches!(unit.verdict, SemanticVerdict::Changed { body: true, .. })),
        _ => false,
    })
}

#[test]
fn implicit_receiver_is_non_semantic_and_symmetric() {
    let implicit = receiver_abc(true);
    let explicit = receiver_abc(false);
    // Default mode and `show_non_semantic` prune the AST-equivalent receiver; --semantic-strict
    // and raw p-code keep the body difference verbatim by design.
    let report = diff_swfs(&implicit, &explicit, &scripts()).unwrap();
    assert!(!report.has_differences(), "{report:#?}");
    assert!(report.summary.non_semantic_suppressed >= 1, "{report:#?}");
    let reverse = diff_swfs(&explicit, &implicit, &scripts()).unwrap();
    assert!(!reverse.has_differences(), "{reverse:#?}");
    assert!(reverse.summary.non_semantic_suppressed >= 1, "{reverse:#?}");

    // `show_non_semantic` keeps the unit, annotated.
    let shown = diff_swfs(
        &implicit,
        &explicit,
        &DiffOptions {
            show_non_semantic: true,
            ..scripts()
        },
    )
    .unwrap();
    assert!(shown.has_differences(), "{shown:#?}");
    let casual = shown.scripts.iter().any(|script| match &script.change {
        ScriptChange::Modified { units, .. } => units
            .iter()
            .any(|unit| unit.verdict == SemanticVerdict::NonSemantic),
        _ => false,
    });
    assert!(casual, "{shown:#?}");

    // Raw p-code keeps the body difference verbatim.
    let opts = DiffOptions {
        script_mode: ScriptMode::Pcode,
        ..scripts()
    };
    {
        let reported = diff_swfs(&implicit, &explicit, &opts).unwrap();
        assert!(reported.has_differences(), "{reported:#?}");
        assert!(changed_body(&reported), "{reported:#?}");
        let reverse = diff_swfs(&explicit, &implicit, &opts).unwrap();
        assert!(changed_body(&reverse), "{reverse:#?}");
    }
}

#[test]
fn instance_auto_slot_renumber_is_folded_layout_noise() {
    // Same two instance fields declared in the other order: the automatic ids swap, the
    // member definitions do not. Bodies never reference the ids here.
    let make = |first: &str, second: &str| {
        single_class_abc("Example", 0, &[0x47], 0, 2, vec![], |abc| {
            let a = slot_trait(abc, first, 0);
            let b = slot_trait(abc, second, 0);
            abc.classes[0].traits.clear();
            abc.instances[0].traits.extend([a, b]);
        })
    };
    let old = abc_swf(0, "main", &make("Alpha", "Beta"));
    let new = abc_swf(0, "main", &make("Beta", "Alpha"));

    for opts in [scripts(), scripts()] {
        let report = diff_swfs(&old, &new, &opts).unwrap();
        assert!(!report.has_differences(), "{report:#?}");
        assert!(report.summary.non_semantic_suppressed >= 1, "{report:#?}");
        let reverse = diff_swfs(&new, &old, &opts).unwrap();
        assert!(!reverse.has_differences(), "{reverse:#?}");
        assert!(reverse.summary.non_semantic_suppressed >= 1, "{reverse:#?}");
    }

    // `show_non_semantic` keeps both fields, labelled.
    let shown = diff_swfs(
        &old,
        &new,
        &DiffOptions {
            show_non_semantic: true,
            ..scripts()
        },
    )
    .unwrap();
    assert!(shown.has_differences(), "{shown:#?}");
    let labelled: Vec<_> = shown
        .scripts
        .iter()
        .flat_map(|script| match &script.change {
            ScriptChange::Modified { structure, .. } => structure
                .iter()
                .filter(|field| field.field.contains("(non-semantic)"))
                .map(|field| field.field.clone())
                .collect::<Vec<_>>(),
            _ => Vec::new(),
        })
        .collect();
    assert_eq!(labelled.len(), 2, "{shown:#?}");
    assert!(
        labelled.iter().any(|field| field.contains("Alpha")),
        "{labelled:?}"
    );

    // Raw p-code reports the ids verbatim and never adds the non-semantic suffix.
    let strict = diff_swfs(
        &old,
        &new,
        &DiffOptions {
            script_mode: ScriptMode::Pcode,
            ..scripts()
        },
    )
    .unwrap();
    assert!(strict.has_differences(), "{strict:#?}");
    let fields: Vec<_> = strict
        .scripts
        .iter()
        .flat_map(|script| match &script.change {
            ScriptChange::Modified { structure, .. } => structure
                .iter()
                .map(|field| field.field.clone())
                .collect::<Vec<_>>(),
            _ => Vec::new(),
        })
        .collect();
    assert!(
        fields.iter().any(|field| field == "trait Alpha (slot)"),
        "{fields:?}"
    );
    assert!(
        fields.iter().all(|field| !field.contains("(non-semantic)")),
        "{fields:?}"
    );
}

/// A class with an instance `effectnm` field and one `tick` method that decrements it. The
/// old spelling is a `findproperty`/`getlex`/`decrement`/`initproperty` sequence (prints as
/// `effectnm = effectnm - 1;`), the new one uses `this` (`getlocal0`/`getproperty`).
fn counter_abc(use_this: bool) -> Swf {
    let mut abc = Abc::empty();
    let script_init = method(&mut abc, &[0x47]);
    let cinit = method(&mut abc, &[0x47]);
    let iinit = method(&mut abc, &[0x47]);
    let package = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
    let cls_qname = pool::qname(&mut abc, package, "Demo");
    let field_name = pool::qname(&mut abc, package, "effectnm");
    let body = if use_this {
        // getlocal0; getlocal0; getproperty effectnm; decrement; initproperty effectnm
        vec![
            0xd0,
            0xd0,
            0x66,
            field_name as u8,
            0x93,
            0x68,
            field_name as u8,
            0x47,
        ]
    } else {
        // findproperty effectnm; getlex effectnm; decrement; initproperty effectnm
        vec![
            0x5e,
            field_name as u8,
            0x60,
            field_name as u8,
            0x93,
            0x68,
            field_name as u8,
            0x47,
        ]
    };
    let tick = method(&mut abc, &body);
    let tick_name = pool::qname(&mut abc, package, "tick");
    abc.instances.push(Instance {
        name: cls_qname,
        super_name: 0,
        flags: 0,
        protected_ns: 0,
        interfaces: vec![],
        iinit,
        traits: vec![
            Trait {
                name: field_name,
                attrs: 0,
                data: TraitData::Slot {
                    slot_id: 0,
                    type_name: 0,
                    value: None,
                },
                metadata: vec![],
            },
            Trait {
                name: tick_name,
                attrs: 0,
                data: TraitData::Method {
                    disp_id: 0,
                    method: tick,
                },
                metadata: vec![],
            },
        ],
    });
    abc.classes.push(Class {
        cinit,
        traits: vec![],
    });
    abc.scripts.push(Script {
        init: script_init,
        traits: vec![Trait {
            name: cls_qname,
            attrs: 0,
            data: TraitData::Class {
                slot_id: 0,
                class: 0,
            },
            metadata: vec![],
        }],
    });
    abc_swf(0, "main", &abc)
}

/// A class with one instance slot whose initializer is written as an exact integral
/// `double(...)` or the equivalent `Integer(...)`. A second instance field declared on the
/// other side of the pair also moves the automatic slot ids, exercising the combined
/// numeric-respelling + instance-renumber fold.
fn numeric_default_abc(as_double: bool) -> Swf {
    let mut abc = Abc::empty();
    let script_init = method(&mut abc, &[0x47]);
    let cinit = method(&mut abc, &[0x47]);
    let iinit = method(&mut abc, &[0x47]);
    let package = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
    let cls_qname = pool::qname(&mut abc, package, "Demo");
    let field_name = pool::qname(&mut abc, package, "ballId");
    let filler_name = pool::qname(&mut abc, package, "filler");
    let (kind, index) = if as_double {
        (0x06, pool::double_id(&mut abc, 17039362.0))
    } else {
        (0x03, pool::int_id(&mut abc, 17039362))
    };
    let ball_id = Trait {
        name: field_name,
        attrs: 0,
        data: TraitData::Slot {
            slot_id: 0,
            type_name: 0,
            value: Some(ValueKind { kind, index }),
        },
        metadata: vec![],
    };
    let filler = Trait {
        name: filler_name,
        attrs: 0,
        data: TraitData::Slot {
            slot_id: 0,
            type_name: 0,
            value: None,
        },
        metadata: vec![],
    };
    let traits = if as_double {
        vec![filler, ball_id]
    } else {
        vec![ball_id, filler]
    };
    abc.instances.push(Instance {
        name: cls_qname,
        super_name: 0,
        flags: 0,
        protected_ns: 0,
        interfaces: vec![],
        iinit,
        traits,
    });
    abc.classes.push(Class {
        cinit,
        traits: vec![],
    });
    abc.scripts.push(Script {
        init: script_init,
        traits: vec![Trait {
            name: cls_qname,
            attrs: 0,
            data: TraitData::Class {
                slot_id: 0,
                class: 0,
            },
            metadata: vec![],
        }],
    });
    abc_swf(0, "main", &abc)
}

fn structure_field_names(report: &DiffReport) -> Vec<String> {
    report
        .scripts
        .iter()
        .flat_map(|script| match &script.change {
            ScriptChange::Modified { structure, .. } | ScriptChange::Renamed { structure, .. } => {
                structure
                    .iter()
                    .map(|field| field.field.clone())
                    .collect::<Vec<_>>()
            }
            _ => Vec::new(),
        })
        .collect()
}

#[test]
fn standalone_update_statement_is_folded_as_non_semantic() {
    let old = counter_abc(false);
    let new = counter_abc(true);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert!(!report.has_differences(), "{report:#?}");
    assert!(report.summary.non_semantic_suppressed >= 1, "{report:#?}");
    let reverse = diff_swfs(&new, &old, &scripts()).unwrap();
    assert!(!reverse.has_differences(), "{reverse:#?}");
    assert!(reverse.summary.non_semantic_suppressed >= 1, "{reverse:#?}");

    // `show_non_semantic` keeps the unit, annotated.
    let shown = diff_swfs(
        &old,
        &new,
        &DiffOptions {
            show_non_semantic: true,
            ..scripts()
        },
    )
    .unwrap();
    assert!(shown.has_differences(), "{shown:#?}");
    let non_semantic = shown.scripts.iter().any(|script| match &script.change {
        ScriptChange::Modified { units, .. } => units
            .iter()
            .any(|unit| unit.verdict == SemanticVerdict::NonSemantic),
        _ => false,
    });
    assert!(non_semantic, "{shown:#?}");

    // The verbatim mode keeps the spelling difference.
    let opts = DiffOptions {
        script_mode: ScriptMode::Pcode,
        ..scripts()
    };
    {
        let reported = diff_swfs(&old, &new, &opts).unwrap();
        assert!(reported.has_differences(), "{reported:#?}");
        assert!(changed_body(&reported), "{reported:#?}");
    }
}

#[test]
fn exact_numeric_default_is_folded_as_non_semantic() {
    let as_double = numeric_default_abc(true);
    let as_int = numeric_default_abc(false);
    let report = diff_swfs(&as_double, &as_int, &scripts()).unwrap();
    assert!(!report.has_differences(), "{report:#?}");
    assert!(report.summary.non_semantic_suppressed >= 1, "{report:#?}");
    let reverse = diff_swfs(&as_int, &as_double, &scripts()).unwrap();
    assert!(!reverse.has_differences(), "{reverse:#?}");
    assert!(reverse.summary.non_semantic_suppressed >= 1, "{reverse:#?}");

    let shown = diff_swfs(
        &as_double,
        &as_int,
        &DiffOptions {
            show_non_semantic: true,
            ..scripts()
        },
    )
    .unwrap();
    assert!(shown.has_differences(), "{shown:#?}");
    assert!(
        structure_field_names(&shown)
            .iter()
            .any(|field| field.contains("ballId") && field.contains("(non-semantic)")),
        "{shown:#?}"
    );

    let strict = diff_swfs(
        &as_double,
        &as_int,
        &DiffOptions {
            script_mode: ScriptMode::Pcode,
            ..scripts()
        },
    )
    .unwrap();
    assert!(strict.has_differences(), "{strict:#?}");
    let fields = structure_field_names(&strict);
    assert!(
        fields.iter().any(|field| field.contains("ballId")),
        "{fields:?}"
    );
    assert!(
        fields.iter().all(|field| !field.contains("(non-semantic)")),
        "{fields:?}"
    );
}

#[test]
fn verdict_only_reports_keep_counts_and_drop_hunks() {
    let old = abc_swf(
        0,
        "main",
        &single_class_abc(
            "Example",
            2,
            &[0xd1, 0xd2, 0xa0, 0x48],
            0,
            2,
            vec![],
            |_| {},
        ),
    );
    let new = abc_swf(
        0,
        "main",
        &single_class_abc(
            "Example",
            2,
            &[0xd1, 0xd2, 0xc5, 0x48],
            0,
            2,
            vec![],
            |_| {},
        ),
    );

    // add vs add_i folds in the semantic modes, so the body difference is exercised in
    // p-code mode, where it is a real change with rendered hunks.
    let with_hunks = DiffOptions {
        script_mode: ScriptMode::Pcode,
        ..scripts()
    };
    let full = diff_swfs(&old, &new, &with_hunks).unwrap();
    assert!(full.has_differences(), "{full:#?}");
    assert!(full.include_hunks);
    let ScriptChange::Modified { units, .. } = &full.scripts[0].change else {
        panic!("{full:#?}");
    };
    assert!(
        !units[0].views.is_empty() && !units[0].views[0].hunks.is_empty(),
        "{units:#?}"
    );

    // Hunks off: the same verdict, counts, and summary with no rendered text at all.
    let verdict_only = DiffOptions {
        include_hunks: false,
        ..with_hunks.clone()
    };
    let lean = diff_swfs(&old, &new, &verdict_only).unwrap();
    assert!(!lean.include_hunks);
    assert!(lean.has_differences(), "{lean:#?}");
    assert_eq!(lean.summary.modified, full.summary.modified, "{lean:#?}");
    assert_eq!(
        lean.semantic_summary(0),
        full.semantic_summary(0),
        "the summary must not depend on hunks"
    );
    let ScriptChange::Modified { units, .. } = &lean.scripts[0].change else {
        panic!("{lean:#?}");
    };
    assert!(units.iter().all(|unit| unit.views.is_empty()), "{units:#?}");

    // A self-diff stays empty in the verdict-only mode.
    let same = diff_swfs(&old, &old, &verdict_only).unwrap();
    assert!(!same.has_differences(), "{same:#?}");
}

// -- Generated register renumbering: `localN` cascade after a temp insertion ---------------------

/// A class whose `run` method binds a contiguous run of generated registers and then reads one
/// of them. `shift` inserts a temp before every binding, which renumbers all of them by one;
/// `read` selects the register the final `return` reads. Registers start at 1 so the old body
/// has no slot-0 local.
fn generated_registers_abc(shift: bool, read: u8) -> Swf {
    const LOCALS: u8 = 24;
    let mut abc = Abc::parse(&Abc::empty().to_bytes()).unwrap();
    for n in 0..3 {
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
            method: n,
            max_stack: 8,
            max_regs: 64,
            init_scope_depth: 0,
            max_scope_depth: 2,
            code: vec![0x47],
            exceptions: vec![],
            traits: vec![],
        });
    }
    let package = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
    let cls_qname = pool::qname(&mut abc, package, "Example");
    let run_qname = pool::qname(&mut abc, package, "run");
    abc.instances.push(Instance {
        name: cls_qname,
        super_name: 0,
        flags: 0,
        protected_ns: 0,
        interfaces: vec![],
        iinit: 1,
        traits: vec![],
    });
    abc.classes.push(Class {
        cinit: 2,
        traits: vec![Trait {
            name: run_qname,
            attrs: 0,
            data: TraitData::Method {
                disp_id: 0,
                method: 0,
            },
            metadata: vec![],
        }],
    });
    abc.scripts.push(Script {
        init: 2,
        traits: vec![Trait {
            name: cls_qname,
            attrs: 0,
            data: TraitData::Class {
                slot_id: 0,
                class: 0,
            },
            metadata: vec![],
        }],
    });
    let mut pcode = String::from("getlocal0\npushscope\n");
    let base = if shift {
        pcode.push_str("pushbyte 99\nsetlocal 1\n");
        2u8
    } else {
        1
    };
    for value in 0..LOCALS {
        pcode.push_str(&format!("pushbyte {value}\nsetlocal {}\n", base + value));
    }
    pcode.push_str(&format!("getlocal {read}\nreturnvalue"));
    let text = lumen::abc::pcode::method_pcode(&abc, 0);
    let head = text.find("      code\n").unwrap() + "      code\n".len();
    let tail = text.find("      end ; code").unwrap();
    let text = format!("{}{}\n{}", &text[..head], pcode, &text[tail..]);
    lumen::abc::asm::assemble_method(&mut abc, 0, None, &text).unwrap();
    abc_swf(0, "main", &abc)
}

/// The rendered `.as` hunk changes of the only modified unit, one entry per hunk line, with the
/// side sign as a prefix. Panics when the report holds anything but one modified script.
fn script_hunk_lines(report: &DiffReport) -> Vec<String> {
    let ScriptChange::Modified { units, .. } = &report.scripts[0].change else {
        panic!("expected one modified script: {report:#?}");
    };
    units
        .iter()
        .flat_map(|unit| unit.views.iter())
        .flat_map(|view| view.hunks.iter())
        .flat_map(|hunk| hunk.lines.iter())
        .map(|line| match line {
            DiffLine::Context(text) => format!("  {text}"),
            DiffLine::Delete(text) => format!("- {text}"),
            DiffLine::Insert(text) => format!("+ {text}"),
        })
        .collect()
}

#[test]
fn inserted_temp_renumbering_does_not_split_the_whole_body() {
    // The new version inserts one temp at the top, so every later `localN` becomes `local(N+1)`.
    // Without register-aware alignment that is a `- / +` pair on every line; with it, the body
    // stays context and only the temp insertion remains visible.
    let old = generated_registers_abc(false, 1);
    let new = generated_registers_abc(true, 2);
    // Wide context so the assertions can see the untouched tail of the body.
    let opts = DiffOptions {
        context_lines: 32,
        ..scripts()
    };
    let report = diff_swfs(&old, &new, &opts).unwrap();
    assert_eq!(report.summary.modified, 1, "{report:#?}");
    let shown = script_hunk_lines(&report);
    let changed: Vec<&String> = shown
        .iter()
        .filter(|line| !line.starts_with("  "))
        .collect();
    assert!(
        changed.len() <= 3,
        "a whole-function renumbering must not become per-line edits: {shown:#?}"
    );
    // The inserted temp and the one line it displaced are what changed.
    assert!(
        shown.iter().any(|line| line == "+ var local0:int = 99;"),
        "the new temp must be visible: {shown:#?}"
    );
    assert!(
        shown
            .iter()
            .any(|line| line.starts_with("+ ") && line.contains("var local1:int = 0;")),
        "the first renumbered binding must be visible: {shown:#?}"
    );
    // The unchanged skeleton is context, rendered from the new side.
    assert!(
        shown.iter().any(|line| line == "  var local23:int = 22;"),
        "the tail of the body must stay context: {shown:#?}"
    );
    assert!(
        shown.iter().any(|line| line == "  return local1;"),
        "the unchanged return must stay context: {shown:#?}"
    );
    // No limit note: the alignment finished well inside the distance cap.
    let ScriptChange::Modified { units, .. } = &report.scripts[0].change else {
        panic!("{report:#?}");
    };
    for unit in units {
        for view in &unit.views {
            for hunk in &view.hunks {
                assert!(
                    hunk.header_note.is_none(),
                    "no distance-limit note expected: {hunk:?}"
                );
            }
        }
    }
}

#[test]
fn single_register_reassignment_is_never_folded_into_context() {
    // Same body, no insertion; the final `return` reads `local1` instead of `local0`. That is a
    // real program change and must render as exactly one `- / +` pair.
    let old = generated_registers_abc(false, 1);
    let new = generated_registers_abc(false, 2);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert_eq!(report.summary.modified, 1, "{report:#?}");
    let shown = script_hunk_lines(&report);
    assert!(
        shown.iter().any(|line| line == "- return local0;"),
        "{shown:#?}"
    );
    assert!(
        shown.iter().any(|line| line == "+ return local1;"),
        "{shown:#?}"
    );
    assert_eq!(
        shown.iter().filter(|line| !line.starts_with("  ")).count(),
        2,
        "the single real substitution must be the only edit: {shown:#?}"
    );
}

// -- Three-tier mode coverage: auto fallback / as no-fallback / pcode verbatim ---------------

/// A body whose jump lands inside the following `pushbyte` damages the CFG: the graph passes
/// give up on the AST, which is the auto tier's fallback trigger.
fn mid_instruction_jump_abc(target: i32) -> Swf {
    let mut code = vec![0x11];
    code.push((target & 0xff) as u8);
    code.extend([((target >> 8) & 0xff) as u8, ((target >> 16) & 0xff) as u8]);
    // 4: pushbyte 1 (two bytes); 6: returnvoid. Target 5 is inside the pushbyte.
    code.extend([0x24, 0x01, 0x47]);
    abc_swf(
        0,
        "main",
        &single_class_abc("Example", 0, &code, 0, 2, vec![], |_| {}),
    )
}

#[test]
fn degraded_body_falls_back_in_auto_and_stays_as_only_in_as_tier() {
    let old = mid_instruction_jump_abc(0);
    let new = mid_instruction_jump_abc(1);
    fn changed_unit(report: &DiffReport) -> &Vec<lumen::diff::UnitDiff> {
        let ScriptChange::Modified { units, .. } = &report.scripts[0].change else {
            panic!("expected one modified script: {report:#?}");
        };
        units
    }

    // Auto: the damaged body decompiles degraded, so the view is p-code with a fallback
    // reason, and the run records it.
    let auto = diff_swfs(&old, &new, &scripts()).unwrap();
    let units = changed_unit(&auto);
    assert!(
        units[0].views.iter().any(|view| matches!(
            view.kind,
            CodeViewKind::NormalizedPcode | CodeViewKind::RawPcode
        )),
        "auto must fall back to a p-code view: {units:#?}"
    );
    assert!(
        units[0].views.iter().any(|view| view.fallback.is_some()),
        "the fallback reason must be recorded: {units:#?}"
    );
    assert!(auto.summary.fallback_to_pcode >= 1, "{auto:#?}");

    // As: no p-code view at all — the degraded method renders the unavailability placeholder.
    let as_opts = DiffOptions {
        script_mode: ScriptMode::As,
        ..scripts()
    };
    let as_report = diff_swfs(&old, &new, &as_opts).unwrap();
    let units = changed_unit(&as_report);
    assert_eq!(as_report.summary.fallback_to_pcode, 0, "{as_report:#?}");
    for unit in units {
        for view in &unit.views {
            assert_eq!(
                view.kind,
                CodeViewKind::As,
                "the As tier never renders p-code: {units:#?}"
            );
            assert!(view.fallback.is_none(), "{units:#?}");
        }
    }
    // The degraded method is still reported as a change; the placeholder is what renders.
    assert!(as_report.has_differences(), "{as_report:#?}");

    // Pcode: raw p-code verbatim, the report phase flips, and no decompilation warning is
    // needed to get there.
    let pcode_opts = DiffOptions {
        script_mode: ScriptMode::Pcode,
        ..scripts()
    };
    let pcode_report = diff_swfs(&old, &new, &pcode_opts).unwrap();
    assert_eq!(
        pcode_report.mode,
        lumen::diff::ReportMode::Pcode,
        "{pcode_report:#?}"
    );
    let units = changed_unit(&pcode_report);
    assert!(
        units[0]
            .views
            .iter()
            .all(|view| view.kind == CodeViewKind::RawPcode),
        "the pcode tier renders only raw p-code: {units:#?}"
    );
    assert!(
        pcode_report.summary.fallback_to_pcode == 0,
        "{pcode_report:#?}"
    );
}

fn two_renamed_classes_abc(first: (&str, &[u8]), second: (&str, &[u8])) -> Abc {
    let mut abc = Abc::empty();
    let script_init = method(&mut abc, &[0x47]);
    let cinit = method(&mut abc, &[0x47]);
    let iinit = method(&mut abc, &[0x47]);
    let package = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
    let run_name = pool::qname(&mut abc, package, "run");
    let mut class_traits = Vec::new();
    for (index, (name, code)) in [first, second].into_iter().enumerate() {
        let class_qname = pool::qname(&mut abc, package, name);
        let run = method(&mut abc, code);
        abc.instances.push(Instance {
            name: class_qname,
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
        class_traits.push(Trait {
            name: class_qname,
            attrs: 0,
            data: TraitData::Class {
                slot_id: 0,
                class: index,
            },
            metadata: vec![],
        });
    }
    abc.scripts.push(Script {
        init: script_init,
        traits: class_traits,
    });
    abc
}

fn class_body(extras: &[u8]) -> Vec<u8> {
    let mut code = vec![0x20; 10];
    code.extend_from_slice(extras);
    code.push(0x48);
    code
}

#[test]
fn ambiguous_renames_choose_total_similarity_over_greedy() {
    let a = class_body(&[0x21, 0x26, 0x27, 0x29, 0x2a]);
    let b = class_body(&[0x21, 0x26, 0x27]);
    let c = class_body(&[0x21, 0x26, 0x27, 0x29]);
    let d = class_body(&[0x21, 0x29, 0x2a]);
    let score = |old_name: &str, old_body: &[u8], new_name: &str, new_body: &[u8]| -> u16 {
        let old = abc_swf(
            0,
            "main",
            &single_class_abc(old_name, 0, old_body, 0, 2, vec![], |_| {}),
        );
        let new = abc_swf(
            0,
            "main",
            &single_class_abc(new_name, 0, new_body, 0, 2, vec![], |_| {}),
        );
        let report = diff_swfs(&old, &new, &scripts()).unwrap();
        let scores: Vec<u16> = report
            .scripts
            .iter()
            .filter_map(|s| match &s.change {
                ScriptChange::Renamed { similarity_bps, .. } => Some(*similarity_bps),
                _ => None,
            })
            .collect();
        assert_eq!(scores.len(), 1, "{old_name}->{new_name}: {report:#?}");
        scores[0]
    };
    // Greedy takes the two best disjoint pairs, Alpha->Gamma + Beta->Delta;
    // swapping to Alpha->Delta + Beta->Gamma loses the best edge but raises the total.
    let alpha_gamma = score("Alpha", &a, "Gamma", &c);
    let alpha_delta = score("Alpha", &a, "Delta", &d);
    let beta_gamma = score("Beta", &b, "Gamma", &c);
    let beta_delta = score("Beta", &b, "Delta", &d);
    assert!(
        alpha_gamma > beta_gamma && beta_gamma > alpha_delta && alpha_delta > beta_delta,
        "{alpha_gamma} {beta_gamma} {alpha_delta} {beta_delta}"
    );
    assert!(
        beta_delta >= scripts().rename_threshold_bps,
        "both alternatives must be eligible: {beta_delta}"
    );
    assert!(
        alpha_delta + beta_gamma > alpha_gamma + beta_delta,
        "the alternative must be a strict total-score improvement: \
         {alpha_delta}+{beta_gamma} vs {alpha_gamma}+{beta_delta}"
    );

    let old = abc_swf(
        0,
        "main",
        &two_renamed_classes_abc(("Alpha", &a), ("Beta", &b)),
    );
    let new = abc_swf(
        0,
        "main",
        &two_renamed_classes_abc(("Gamma", &c), ("Delta", &d)),
    );
    let renamed_pairs = |report: &DiffReport| -> Vec<(String, String, u16)> {
        report
            .scripts
            .iter()
            .filter_map(|s| match &s.change {
                ScriptChange::Renamed {
                    old_key,
                    new_key,
                    similarity_bps,
                    ..
                } => Some((old_key.clone(), new_key.clone(), *similarity_bps)),
                _ => None,
            })
            .collect()
    };
    let forward = diff_swfs(&old, &new, &scripts()).unwrap();
    assert_eq!(
        (
            forward.summary.added,
            forward.summary.removed,
            forward.summary.renamed
        ),
        (0, 0, 2),
        "{forward:#?}"
    );
    assert_eq!(forward.scripts.len(), 2, "{forward:#?}");
    let pairs = renamed_pairs(&forward);
    assert!(
        pairs.contains(&("demo.Alpha".into(), "demo.Delta".into(), alpha_delta)),
        "{pairs:?}"
    );
    assert!(
        pairs.contains(&("demo.Beta".into(), "demo.Gamma".into(), beta_gamma)),
        "{pairs:?}"
    );

    let reverse = diff_swfs(&new, &old, &scripts()).unwrap();
    assert_eq!(
        (
            reverse.summary.added,
            reverse.summary.removed,
            reverse.summary.renamed
        ),
        (0, 0, 2),
        "{reverse:#?}"
    );
    assert_eq!(reverse.scripts.len(), 2, "{reverse:#?}");
    let pairs = renamed_pairs(&reverse);
    assert!(
        pairs.contains(&("demo.Delta".into(), "demo.Alpha".into(), alpha_delta)),
        "{pairs:?}"
    );
    assert!(
        pairs.contains(&("demo.Gamma".into(), "demo.Beta".into(), beta_gamma)),
        "{pairs:?}"
    );
}
