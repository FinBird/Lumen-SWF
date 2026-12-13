//! Frame-event pairing: `addFrameScript(frame, handler)` registrations read from instance
//! initializers, compared across builds so that a handler moving between frames is reported
//! as a shift (with an approximate seconds figure when the two root frame rates agree)
//! instead of hiding inside the constructor hunk.

use lumen::abc::{
    ns_kind, pool, Abc, Class, Instance, MethodBody, MethodInfo, Script, Trait, TraitData,
};
use lumen::diff::{
    diff_swfs, write_stat, write_unified, DiffKind, DiffOptions, DiffReport, RenderOptions,
    ScriptChange,
};
use lumen::export::Kind;
use lumen::tags::code;
use lumen::types::Rect;
use lumen::{Compression, SaveOptions, Swf, Tag};

fn movie(frame_rate: f32, tags: Vec<Tag>) -> Swf {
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
        frame_rate,
        100,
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
    let m = abc.methods.len();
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
        method: m,
        max_stack: 4,
        max_regs: 4,
        init_scope_depth: 0,
        max_scope_depth: 2,
        code: bytes.to_vec(),
        exceptions: vec![],
        traits: vec![],
    });
    m
}

/// A one-class script whose instance initializer registers `handler` on `frame` via
/// `addFrameScript`. `prologue` is bytecode emitted before the registration (e.g.
/// `super()`/`stop()` calls a real constructor makes first), and `extra_iinit` appends
/// trailing bytecode. The handler is an empty method trait on the class.
fn frame_event_movie_with(
    frame_rate: f32,
    frame: i32,
    handler: &str,
    prologue: &[u8],
    extra_iinit: &[u8],
) -> Swf {
    let mut abc = Abc::empty();
    let script_init = method(&mut abc, &[0x47]);
    let cinit = method(&mut abc, &[0x47]);
    let iinit = method(&mut abc, &[0x47]);
    let on_enter = method(&mut abc, &[0x47]);
    let pkg = pool::ns(&mut abc, ns_kind::PACKAGE, "");
    let cls_qname = pool::qname(&mut abc, pkg, "Hero");
    let handler_qname = pool::qname(&mut abc, pkg, handler);
    // addFrameScript(<frame>, Hero.<handler>): findpropstrict addFrameScript;
    // pushbyte <frame>; getlex <handler>; callpropvoid addFrameScript 2.
    // The layout starts after any prologue and is patched below.
    let call_mn = pool::qname(&mut abc, pkg, "addFrameScript");
    let handler_mn = pool::qname(&mut abc, pkg, handler);
    let mut iinit_code = prologue.to_vec();
    let base = iinit_code.len();
    iinit_code.extend_from_slice(&[
        0x5d,
        0x00, // findpropstrict addFrameScript (multiname patched below)
        0x24,
        frame as u8, // pushbyte frame
        0x60,
        0x00, // getlex <handler> (multiname patched below)
        0x4f,
        0x00,
        0x02, // callpropvoid addFrameScript 2
        0x47, // returnvoid
    ]);
    iinit_code[base + 1] = call_mn as u8;
    iinit_code[base + 5] = handler_mn as u8;
    iinit_code[base + 7] = call_mn as u8;
    iinit_code.extend_from_slice(extra_iinit);
    abc.bodies[iinit].code = iinit_code;

    abc.instances.push(Instance {
        name: cls_qname,
        super_name: 0,
        flags: 0,
        protected_ns: 0,
        interfaces: vec![],
        iinit,
        traits: vec![Trait {
            name: handler_qname,
            attrs: 0,
            data: TraitData::Method {
                disp_id: 0,
                method: on_enter,
            },
            metadata: vec![],
        }],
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
    let mut bytes = vec![0; 5];
    bytes.extend(abc.to_bytes());
    movie(frame_rate, vec![Tag::new(code::DO_ABC2, bytes)])
}

fn frame_event_movie(frame_rate: f32, frame: i32, handler: &str, extra_iinit: &[u8]) -> Swf {
    frame_event_movie_with(frame_rate, frame, handler, &[], extra_iinit)
}

fn scripts() -> DiffOptions {
    DiffOptions {
        kinds: [DiffKind::Export(Kind::Scripts)].into(),
        ..Default::default()
    }
}

fn shifts_of(report: &DiffReport) -> Vec<(String, i32, i32)> {
    report
        .scripts
        .iter()
        .flat_map(|s| {
            s.frame_event_shifts
                .iter()
                .map(move |sh| (sh.method.clone(), sh.old_frame, sh.new_frame))
        })
        .collect()
}

fn shifted_summary(report: &DiffReport) -> usize {
    report
        .semantic_summary(0)
        .groups
        .iter()
        .find(|g| g.label == "shifted frame events")
        .map(|g| g.total)
        .unwrap_or(0)
}

// 1. A handler moved between frames while everything else stayed identical: exactly one
//    shift, and the constructor hunk is still present (the registration call itself moved).
#[test]
fn moved_frame_is_a_shift_and_the_hunk_stays() {
    let old = frame_event_movie(24.0, 2, "onEnter", &[]);
    let new = frame_event_movie(24.0, 7, "onEnter", &[]);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert_eq!(
        shifts_of(&report),
        vec![("onEnter".into(), 3, 8)],
        "{report:#?}"
    );
    // The constructor still carries the changed call, so the script is Modified with a unit.
    let ScriptChange::Modified { units, .. } = &report.scripts[0].change else {
        panic!("{report:#?}");
    };
    assert!(
        units
            .iter()
            .any(|u| u.name.contains("instance initializer")),
        "{report:#?}"
    );
    assert_eq!(shifted_summary(&report), 1, "{report:#?}");
}

// 2. Mirror symmetry: reversing the sides swaps old/new in every shift.
#[test]
fn shifts_mirror_when_sides_swap() {
    let old = frame_event_movie(24.0, 2, "onEnter", &[]);
    let new = frame_event_movie(24.0, 7, "onEnter", &[]);
    let forward = diff_swfs(&old, &new, &scripts()).unwrap();
    let reverse = diff_swfs(&new, &old, &scripts()).unwrap();
    assert_eq!(
        shifts_of(&forward),
        vec![("onEnter".into(), 3, 8)],
        "{forward:#?}"
    );
    assert_eq!(
        shifts_of(&reverse),
        vec![("onEnter".into(), 8, 3)],
        "{reverse:#?}"
    );
}

// 3. Same frame on both sides: no shifts at all, no shifted frame events group.
#[test]
fn unchanged_registration_has_no_shifts() {
    let old = frame_event_movie(24.0, 3, "onEnter", &[]);
    let new = frame_event_movie(24.0, 3, "onEnter", &[]);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert!(shifts_of(&report).is_empty(), "{report:#?}");
    assert_eq!(shifted_summary(&report), 0, "{report:#?}");
}

// 4. An added registration (handler present only on the new side) is not a shift.
#[test]
fn added_registration_is_not_a_shift() {
    // A build whose initializer registers nothing at all.
    let none = {
        let mut abc = Abc::empty();
        let script_init = method(&mut abc, &[0x47]);
        let cinit = method(&mut abc, &[0x47]);
        let iinit = method(&mut abc, &[0x47]);
        let pkg = pool::ns(&mut abc, ns_kind::PACKAGE, "");
        let cls_qname = pool::qname(&mut abc, pkg, "Hero");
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
        let mut bytes = vec![0; 5];
        bytes.extend(abc.to_bytes());
        movie(24.0, vec![Tag::new(code::DO_ABC2, bytes)])
    };
    let registered = frame_event_movie(24.0, 3, "onEnter", &[]);
    let report = diff_swfs(&none, &registered, &scripts()).unwrap();
    assert!(
        shifts_of(&report).is_empty(),
        "one-sided registration cannot shift: {report:#?}"
    );
}

// 5. Odd argument count in the call degrades the pack: no shift assertions.
#[test]
fn odd_argument_count_degrades_to_no_assertions() {
    // pushbyte frame; callpropvoid addFrameScript 1 —an odd pair count.
    let odd = frame_event_movie(24.0, 2, "onEnter", &[]);
    // The malformed variant is built by patching argc of the call: rewrite via a body whose
    // call takes 3 arguments (frame, handler, frame).
    let mut abc = Abc::empty();
    let script_init = method(&mut abc, &[0x47]);
    let cinit = method(&mut abc, &[0x47]);
    let iinit = method(&mut abc, &[0x47]);
    let on_enter = method(&mut abc, &[0x47]);
    let pkg = pool::ns(&mut abc, ns_kind::PACKAGE, "");
    let cls_qname = pool::qname(&mut abc, pkg, "Hero");
    let handler_qname = pool::qname(&mut abc, pkg, "onEnter");
    let call_mn = pool::qname(&mut abc, pkg, "addFrameScript");
    // findpropstrict; pushbyte 2; getlex handler; pushbyte 9; callpropvoid 3 (odd argc).
    abc.bodies[iinit].code = vec![
        0x5d,
        call_mn as u8,
        0x24,
        2,
        0x60,
        handler_qname as u8,
        0x24,
        9,
        0x4f,
        call_mn as u8,
        3,
        0x47,
    ];
    abc.instances.push(Instance {
        name: cls_qname,
        super_name: 0,
        flags: 0,
        protected_ns: 0,
        interfaces: vec![],
        iinit,
        traits: vec![Trait {
            name: handler_qname,
            attrs: 0,
            data: TraitData::Method {
                disp_id: 0,
                method: on_enter,
            },
            metadata: vec![],
        }],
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
    let mut bytes = vec![0; 5];
    bytes.extend(abc.to_bytes());
    let new = movie(24.0, vec![Tag::new(code::DO_ABC2, bytes)]);

    let report = diff_swfs(&odd, &new, &scripts()).unwrap();
    assert!(
        shifts_of(&report).is_empty(),
        "odd argc must degrade the pack: {report:#?}"
    );
}

// 6. Two different handlers on the same frame: ambiguous order, no shift assertions.
#[test]
fn two_handlers_on_one_frame_degrade_to_no_assertions() {
    let make = |second: bool| {
        let mut abc = Abc::empty();
        let script_init = method(&mut abc, &[0x47]);
        let cinit = method(&mut abc, &[0x47]);
        let iinit = method(&mut abc, &[0x47]);
        let first = method(&mut abc, &[0x47]);
        let second_m = method(&mut abc, &[0x47]);
        let pkg = pool::ns(&mut abc, ns_kind::PACKAGE, "");
        let cls_qname = pool::qname(&mut abc, pkg, "Hero");
        let first_qname = pool::qname(&mut abc, pkg, "first");
        let second_qname = pool::qname(&mut abc, pkg, "second");
        let call_mn = pool::qname(&mut abc, pkg, "addFrameScript");
        let (a, b) = if second {
            (first_qname, second_qname)
        } else {
            (second_qname, first_qname)
        };
        // addFrameScript(2, A, 2, B): one frame, two handlers —ambiguous.
        abc.bodies[iinit].code = vec![
            0x5d,
            call_mn as u8,
            0x24,
            2,
            0x60,
            a as u8,
            0x24,
            2,
            0x60,
            b as u8,
            0x4f,
            call_mn as u8,
            4,
            0x47,
        ];
        abc.instances.push(Instance {
            name: cls_qname,
            super_name: 0,
            flags: 0,
            protected_ns: 0,
            interfaces: vec![],
            iinit,
            traits: vec![
                Trait {
                    name: first_qname,
                    attrs: 0,
                    data: TraitData::Method {
                        disp_id: 0,
                        method: first,
                    },
                    metadata: vec![],
                },
                Trait {
                    name: second_qname,
                    attrs: 0,
                    data: TraitData::Method {
                        disp_id: 0,
                        method: second_m,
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
        let mut bytes = vec![0; 5];
        bytes.extend(abc.to_bytes());
        movie(24.0, vec![Tag::new(code::DO_ABC2, bytes)])
    };
    let old = make(false);
    let new = make(true);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert!(
        shifts_of(&report).is_empty(),
        "same frame with two handlers is ambiguous: {report:#?}"
    );
}

// 7. The handler name changing while the frame stays is a real semantic difference, not a
//    shift; and no shift line appears.
#[test]
fn renamed_handler_is_semantic_not_a_shift() {
    let old = frame_event_movie(24.0, 2, "first", &[]);
    let new = frame_event_movie(24.0, 2, "second", &[]);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert!(
        shifts_of(&report).is_empty(),
        "different handler on same frame cannot shift: {report:#?}"
    );
    assert!(report.has_differences(), "{report:#?}");
}

// 8. The seconds figure appears on the rendered line when both root frame rates agree.
#[test]
fn render_line_carries_seconds_when_rates_agree() {
    let old = frame_event_movie(24.0, 2, "onEnter", &[]);
    let new = frame_event_movie(24.0, 36, "onEnter", &[]);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert_eq!(
        report.scripts[0].frame_event_shifts[0].root_frame_rate,
        Some(6144),
        "{report:#?}"
    );
    let mut text = Vec::new();
    write_unified(&report, &mut text, &RenderOptions::default()).unwrap();
    let text = String::from_utf8(text).unwrap();
    // 34 frames at 24 fps = 1.417s; the line sits before the structure fields.
    assert!(
        text.contains("frame event Hero: 3 -> 37 (~1.417s @ 24.00fps root timeline) [onEnter]"),
        "{text}"
    );
    // The semantic summary group names the shift too.
    let mut stat = Vec::new();
    write_stat(&report, &mut stat, &RenderOptions::default()).unwrap();
    let stat = String::from_utf8(stat).unwrap();
    assert!(stat.contains("shifted frame events (1)"), "{stat}");
    assert!(stat.contains("Hero: onEnter (3 -> 37)"), "{stat}");
}

// 9. Unequal root frame rates: the bare frame numbers render, no seconds figure.
#[test]
fn render_line_has_no_seconds_when_rates_differ() {
    let old = frame_event_movie(24.0, 2, "onEnter", &[]);
    let new = frame_event_movie(30.0, 36, "onEnter", &[]);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert_eq!(
        report.scripts[0].frame_event_shifts[0].root_frame_rate, None,
        "{report:#?}"
    );
    let mut text = Vec::new();
    write_unified(&report, &mut text, &RenderOptions::default()).unwrap();
    let text = String::from_utf8(text).unwrap();
    assert!(text.contains("frame event Hero: 3 -> 37"), "{text}");
    assert!(
        !text.contains("root timeline"),
        "no seconds figure when rates disagree: {text}"
    );
}

// 10. A zero frame rate cannot divide: no seconds figure even when the rates agree at 0.
#[test]
fn zero_frame_rate_has_no_seconds() {
    let old = frame_event_movie(0.0, 2, "onEnter", &[]);
    let new = frame_event_movie(0.0, 7, "onEnter", &[]);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert_eq!(
        report.scripts[0].frame_event_shifts[0].root_frame_rate, None,
        "{report:#?}"
    );
    let mut text = Vec::new();
    write_unified(&report, &mut text, &RenderOptions::default()).unwrap();
    let text = String::from_utf8(text).unwrap();
    assert!(text.contains("frame event Hero: 3 -> 8"), "{text}");
    assert!(!text.contains("root timeline"), "{text}");
}

// 11. Calls a real constructor makes before the registration (`getlocal0; constructsuper 0`)
//     are not registrations and must not degrade the pack.
#[test]
fn constructor_calls_before_the_registration_do_not_degrade() {
    let prologue = [0xd0, 0x49, 0x00]; // getlocal0; constructsuper 0
    let old = frame_event_movie_with(24.0, 2, "onEnter", &prologue, &[]);
    let new = frame_event_movie_with(24.0, 7, "onEnter", &prologue, &[]);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert_eq!(
        shifts_of(&report),
        vec![("onEnter".into(), 3, 8)],
        "{report:#?}"
    );
}

/// A one-class script whose initializer registers `handler` on `frame`, where the handler
/// body names exactly one string constant —the shape of a generated frame handler that
/// dispatches `new Event("ATTACK_HIT", true)`.
fn labeled_frame_movie(frame_rate: f32, frame: i32, handler: &str, label: &str) -> Swf {
    let mut abc = Abc::empty();
    let script_init = method(&mut abc, &[0x47]);
    let cinit = method(&mut abc, &[0x47]);
    let iinit = method(&mut abc, &[0x47]);
    let pkg = pool::ns(&mut abc, ns_kind::PACKAGE, "");
    let cls_qname = pool::qname(&mut abc, pkg, "Hero");
    let handler_qname = pool::qname(&mut abc, pkg, handler);
    let label_idx = pool::str_id(&mut abc, label);
    // pushstring <label>; pop; returnvoid.
    let on_enter = method(&mut abc, &[0x2c, label_idx as u8, 0x29, 0x47]);
    let call_mn = pool::qname(&mut abc, pkg, "addFrameScript");
    // findpropstrict addFrameScript; pushbyte <frame>; getlex <handler>;
    // callpropvoid addFrameScript 2; returnvoid.
    let iinit_code = vec![
        0x5d,
        call_mn as u8,
        0x24,
        frame as u8,
        0x60,
        handler_qname as u8,
        0x4f,
        call_mn as u8,
        0x02,
        0x47,
    ];
    abc.bodies[iinit].code = iinit_code;
    abc.instances.push(Instance {
        name: cls_qname,
        super_name: 0,
        flags: 0,
        protected_ns: 0,
        interfaces: vec![],
        iinit,
        traits: vec![Trait {
            name: handler_qname,
            attrs: 0,
            data: TraitData::Method {
                disp_id: 0,
                method: on_enter,
            },
            metadata: vec![],
        }],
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
    let mut bytes = vec![0; 5];
    bytes.extend(abc.to_bytes());
    movie(frame_rate, vec![Tag::new(code::DO_ABC2, bytes)])
}

// 12. A rebuild that renumbers the frames and renames the generated handler (`frame30` ->
//     `frame64`) still pairs the two registrations by their identical handler body, and the
//     shift is labelled with the event the body names.
#[test]
fn renamed_generated_handler_pairs_by_body_and_shows_the_event_label() {
    let old = labeled_frame_movie(24.0, 29, "frame30", "ATTACK_HIT");
    let new = labeled_frame_movie(24.0, 63, "frame64", "ATTACK_HIT");
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert_eq!(
        shifts_of(&report),
        vec![("ATTACK_HIT".into(), 30, 64)],
        "{report:#?}"
    );
    let mut text = Vec::new();
    write_unified(&report, &mut text, &RenderOptions::default()).unwrap();
    let text = String::from_utf8(text).unwrap();
    assert!(
        text.contains("frame event Hero: 30 -> 64 (~1.417s @ 24.00fps root timeline) [ATTACK_HIT]"),
        "{text}"
    );
    let mut stat = Vec::new();
    write_stat(&report, &mut stat, &RenderOptions::default()).unwrap();
    let stat = String::from_utf8(stat).unwrap();
    assert!(stat.contains("shifted frame events (1)"), "{stat}");
    assert!(stat.contains("Hero: ATTACK_HIT (30 -> 64)"), "{stat}");
}

// 13. Renamed generated handlers with no event label pair by body and fall back to the
//     old -> new handler names in the label slot.
#[test]
fn renamed_generated_handler_without_a_label_shows_both_names() {
    let old = frame_event_movie(24.0, 29, "frame30", &[]);
    let new = frame_event_movie(24.0, 63, "frame64", &[]);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert_eq!(
        shifts_of(&report),
        vec![("frame30 -> frame64".into(), 30, 64)],
        "{report:#?}"
    );
    let mut text = Vec::new();
    write_unified(&report, &mut text, &RenderOptions::default()).unwrap();
    let text = String::from_utf8(text).unwrap();
    assert!(
        text.contains(
            "frame event Hero: 30 -> 64 (~1.417s @ 24.00fps root timeline) [frame30 -> frame64]"
        ),
        "{text}"
    );
}
