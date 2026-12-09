use lumen::abc::{ns_kind, pool, Abc, Class, Instance, MethodBody, MethodInfo, Script, Trait, TraitData};
use lumen::diff::{diff_swfs, write_stat, write_unified, DiffKind, DiffOptions, ScriptChange};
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

fn const_trait(abc: &mut Abc, name: &str, value: i32) -> Trait {
    // Registers the constant value in the int pool and returns its index.
    let int_index = pool::int_id(abc, value);
    let ns = pool::ns(abc, ns_kind::PACKAGE, "");
    Trait {
        name: pool::qname(abc, ns, name),
        attrs: 0,
        data: TraitData::Const {
            slot_id: 0,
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
    let before = const_trait(&mut abc, "Before", 1);
    let between = const_trait(&mut abc, "Between", between);
    let tail = const_trait(&mut abc, "Tail", tail);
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
