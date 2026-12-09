use lumen::abc::{ns_kind, pool, Abc, Class, Instance, MethodBody, MethodInfo, Script, Trait, TraitData};
use lumen::diff::{diff_swfs, write_stat, write_unified, DiffKind, DiffOptions, DiffReport, ScriptChange};
use lumen::export::Kind;
use lumen::tags::code;
use lumen::types::Rect;
use lumen::{Compression, SaveOptions, Swf, Tag};

fn swf(tags: Vec<Tag>) -> Swf {
    let mut tags = tags;
    tags.extend([Tag::new(code::SHOW_FRAME, vec![]), Tag::new(code::END, vec![])]);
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

fn multi_class_abc_slots(init_body: &[u8], between: i32, tail: i32, first_method_early: bool, between_slot: usize) -> Swf {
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
            ScriptChange::Modified { structure, .. } => structure.iter().filter(|f| f.field.contains("Between")).collect::<Vec<_>>(),
            _ => Vec::new(),
        })
        .collect();
    assert_eq!(between.len(), 1, "{report:#?}");
    assert!(between[0].old.contains("Integer(1)") && between[0].new.contains("Integer(3)"), "{between:?}");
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
            ScriptChange::Modified { units, .. } => units.iter().filter(|u| u.name == "script initializer").collect::<Vec<_>>(),
            _ => Vec::new(),
        })
        .collect();
    assert_eq!(init_units.len(), 1, "{report:#?}");
    assert!(init_units[0].views.iter().any(|v| !v.hunks.is_empty()), "{init_units:#?}");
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
            ScriptChange::Modified { structure, .. } => structure.iter().map(|f| format!("{}: {} -> {}", f.field, f.old, f.new)).collect(),
            _ => Vec::new(),
        })
        .collect();
    assert_eq!(fields.len(), 2, "{report:#?}");
    let (between, tail) = (&fields[0], &fields[1]);
    assert!(between.contains("Between") && between.contains("= Integer(1)") && between.contains("= Integer(2)"), "{fields:?}");
    assert!(tail.contains("Tail") && tail.contains("= Integer(2)") && tail.contains("= Integer(1)"), "{fields:?}");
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
        assert_eq!((report.summary.added, report.summary.removed), (0, 0), "{report:#?}");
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
    assert!(forward_fields[0].1.contains("Integer(1)") && forward_fields[0].2.contains("Integer(3)"), "{forward_fields:?}");
    let reverse_fields = between_fields(&reverse);
    assert_eq!(reverse_fields.len(), 1, "{reverse:#?}");
    assert_eq!(reverse_fields[0].1, forward_fields[0].2, "reverse old must be forward new");
    assert_eq!(reverse_fields[0].2, forward_fields[0].1, "reverse new must be forward old");

    // The slot id itself (visible only under strict mode) mirrors the same way.
    let strict = DiffOptions { strict: true, ..scripts() };
    let old = multi_class_abc_slots(&[0x47], 1, 2, false, 0);
    let new = multi_class_abc_slots(&[0x47], 1, 2, false, 1);
    let forward = diff_swfs(&old, &new, &strict).unwrap();
    let reverse = diff_swfs(&new, &old, &strict).unwrap();
    for report in [&forward, &reverse] {
        assert_eq!(
            (report.summary.added, report.summary.removed, report.summary.modified),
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
    assert_eq!(reverse_fields[0].1, forward_fields[0].2, "reverse old must be forward new");
    assert_eq!(reverse_fields[0].2, forward_fields[0].1, "reverse new must be forward old");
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
    assert_eq!(report.scripts.len(), 0, "nothing indexed from an unparsable ABC: {report:#?}");
    assert_eq!(report.incomplete.len(), 1, "{report:#?}");
    let entry = &report.incomplete[0];
    assert_eq!(entry.side, "both", "{entry:?}");
    assert_eq!(entry.location, "[0]", "{entry:?}");
    assert!(entry.reason.contains("failed to parse"), "{entry:?}");
    assert_eq!(entry.raw_bytes_differ, Some(true), "different payloads must count as a difference: {entry:?}");
    assert!(report.has_differences(), "{report:#?}");
    // The warnings carry the inventory's parse diagnostics ("unexpected end of data" at the
    // Abc location).
    assert!(report.warnings.iter().any(|w| w.contains("unexpected end of data")), "{report:#?}");

    // The unified render names the section and the stat line counts the entry.
    let mut text = Vec::new();
    write_unified(&report, &mut text).unwrap();
    let text = String::from_utf8(text).unwrap();
    assert!(text.contains("[incomplete]") && text.contains("raw ABC bytes differ"), "{text}");
    let mut stat = Vec::new();
    write_stat(&report, &mut stat).unwrap();
    assert!(String::from_utf8(stat).unwrap().contains("# Incomplete: 1"));
}

#[test]
fn identical_unparsable_abcs_remain_incomplete_without_byte_changes() {
    let old = swf(vec![broken_abc(b"\xde\xad\xbe\xef")]);
    let report = diff_swfs(&old, &old, &scripts()).unwrap();
    assert_eq!(report.incomplete.len(), 1, "{report:#?}");
    assert_eq!(report.incomplete[0].raw_bytes_differ, Some(false), "{report:#?}");
    assert!(!report.has_differences(), "identical bytes are not a difference: {report:#?}");
}

#[test]
fn one_sided_parse_failure_reports_the_failing_side() {
    let old = multi_class_abc(&[0x47], 1, 2, false);
    let new = swf(vec![broken_abc(b"\xde\xad\xbe\xef")]);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert_eq!(report.incomplete.len(), 1, "{report:#?}");
    assert_eq!(report.incomplete[0].side, "new", "{report:#?}");
    assert_eq!(report.incomplete[0].raw_bytes_differ, None, "only one side carries bytes: {report:#?}");
    assert!(report.has_differences(), "{report:#?}");
    // The two classes, the shared initializer, and the three top-level consts (one pack
    // entry each) are removed: nothing is silently dropped when the new side fails to parse.
    assert_eq!(report.summary.removed, 3, "{report:#?}");
    assert!(report.scripts.iter().any(|script| script.key == "demo.First"), "{report:#?}");
    assert!(report.scripts.iter().any(|script| script.key == "demo.Second"), "{report:#?}");
    assert!(report.scripts.iter().any(|script| script.key.contains("script initializer")), "{report:#?}");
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
    assert_eq!(forward.incomplete[0].location, reverse.incomplete[0].location);
    assert!(forward.incomplete[0].reason.contains("failed to parse"), "{forward:#?}");
    assert!(reverse.incomplete[0].reason.contains("failed to parse"), "{reverse:#?}");
    assert_eq!(forward.incomplete[0].raw_bytes_differ, None, "one side carries no bytes");
    assert_eq!(reverse.incomplete[0].raw_bytes_differ, None, "one side carries no bytes");
    assert!(!forward.is_complete() && !reverse.is_complete());

    // Everything indexed from the valid side is Removed forward and Added in reverse.
    assert!(forward.scripts.iter().all(|s| matches!(s.change, ScriptChange::Removed { .. })), "{forward:#?}");
    assert!(reverse.scripts.iter().all(|s| matches!(s.change, ScriptChange::Added { .. })), "{reverse:#?}");
    let removed: Vec<&str> = forward.scripts.iter().map(|s| s.key.as_str()).collect();
    let added: Vec<&str> = reverse.scripts.iter().map(|s| s.key.as_str()).collect();
    assert_eq!(removed, added, "the mirrored direction must cover the same keys");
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
