use std::path::Path;
use std::process::{Command, Output};

use lumen::tags::code;
use lumen::types::Rect;
use lumen::{Compression, SaveOptions, Swf, Tag};

#[path = "../../lumen/tests/support/api_examples/temp_dir.rs"]
mod temp_dir;
use temp_dir::TempDir;
fn movie(path: &Path, value: &str) {
    let source = format!("trace(\"{value}\");");
    let actions = lumen::action::compile::compile(&source, 10, lumen::action::compile::Target::Actions, &[], None)
        .unwrap()
        .actions
        .to_bytes();
    let swf = Swf::new(
        10,
        Rect {
            x_min: 0,
            x_max: 400,
            y_min: 0,
            y_max: 300,
        },
        24.0,
        1,
        vec![
            Tag::new(code::DO_ACTION, actions),
            Tag::new(code::SHOW_FRAME, vec![]),
            Tag::new(code::END, vec![]),
        ],
    );
    let bytes = swf
        .save(&SaveOptions {
            compression: Compression::None,
            encrypt: false,
        })
        .unwrap();
    std::fs::write(path, bytes).unwrap();
}

fn diff(root: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_lumen-swf-cli"))
        .current_dir(root)
        .arg("diff")
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn exits_and_writes_output_as_requested() {
    let root = TempDir::new("cli-diff");
    let root = root.path();
    movie(&root.join("old.swf"), "old");
    movie(&root.join("new.swf"), "new");

    let same = diff(root, &["old.swf", "old.swf", "--exit-code"]);
    assert_eq!(same.status.code(), Some(0), "{same:?}");
    let changed = diff(root, &["old.swf", "new.swf", "--kinds", "scripts", "--exit-code", "--threads", "1"]);
    assert_eq!(changed.status.code(), Some(1), "{changed:?}");
    let text = String::from_utf8(changed.stdout.clone()).unwrap();
    assert!(text.contains("@@") && text.contains("old") && text.contains("new"), "{text}");

    let output = diff(
        root,
        &["old.swf", "new.swf", "--kinds", "scripts", "--threads", "4", "--out", "diff.txt"],
    );
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert!(output.stdout.is_empty());
    assert_eq!(std::fs::read(root.join("diff.txt")).unwrap(), changed.stdout);

    for args in [
        vec!["old.swf", "missing.swf"],
        vec!["old.swf", "new.swf", "--rename-threshold", "101"],
        vec!["old.swf", "new.swf", "--threads", "0"],
        vec!["old.swf", "new.swf", "--kinds", "unknown"],
        vec!["old.swf", "new.swf", "--out", "missing/out.txt"],
    ] {
        let mut args = args;
        args.push("--exit-code");
        let error = diff(root, &args);
        assert_eq!(error.status.code(), Some(2), "{error:?}");
        assert!(!error.stderr.is_empty());
    }
    let stat = diff(root, &["old.swf", "new.swf", "--format", "stat", "--deobfuscate"]);
    assert_eq!(stat.status.code(), Some(0), "{stat:?}");
    assert_eq!(stat.stdout.iter().filter(|&&b| b == b'\n').count(), 1);
}

#[test]
fn refuses_an_output_aliased_to_an_input() {
    let root = TempDir::new("cli-diff-alias");
    let root = root.path();
    movie(&root.join("in.swf"), "same");
    let before = std::fs::read(root.join("in.swf")).unwrap();

    // A case-variant of the input path is the same file when the file system folds case
    // (Windows): the variant already resolves to the input. A case-sensitive fs keeps it a
    // distinct name, and the plain diff must succeed there.
    let case_folded = root.join("IN.swf").exists();
    let case = diff(root, &["in.swf", "in.swf", "--out", "IN.swf", "--exit-code"]);
    if case_folded {
        assert_eq!(case.status.code(), Some(2), "{case:?}");
        assert!(String::from_utf8_lossy(&case.stderr).contains("same file"), "{case:?}");
    } else {
        assert_eq!(case.status.code(), Some(0), "{case:?}");
    }

    // Distinct old/new files with the output aliasing the new side: still refused.
    movie(&root.join("other.swf"), "other");
    let alias_new = diff(root, &["in.swf", "other.swf", "--out", "other.swf", "--exit-code"]);
    if case_folded || cfg!(unix) {
        assert_eq!(alias_new.status.code(), Some(2), "{alias_new:?}");
    }
    // The same comparison into a fresh file succeeds.
    let ok_pair = diff(root, &["in.swf", "other.swf", "--out", "pair.txt", "--exit-code"]);
    assert_eq!(ok_pair.status.code(), Some(1), "{ok_pair:?}");

    // A symlink to the input (plain files only; Windows denies them without developer mode).
    #[cfg(unix)]
    if std::os::unix::fs::symlink(root.join("in.swf"), root.join("sym.swf")).is_ok() {
        let run = diff(root, &["in.swf", "in.swf", "--out", "sym.swf", "--exit-code"]);
        assert_eq!(run.status.code(), Some(2), "{run:?}");
        assert!(String::from_utf8_lossy(&run.stderr).contains("same file"), "{run:?}");
    }

    // A non-regular output (a character device) is written without truncating it.
    #[cfg(unix)]
    {
        let run = diff(root, &["in.swf", "in.swf", "--out", "/dev/null", "--exit-code"]);
        assert_eq!(run.status.code(), Some(0), "{run:?}");
    }

    // A distinct output path keeps working, and no run ever touched the input.
    let ok = diff(root, &["in.swf", "in.swf", "--out", "diff.txt", "--exit-code"]);
    assert_eq!(ok.status.code(), Some(0), "{ok:?}");
    assert_eq!(std::fs::read(root.join("in.swf")).unwrap(), before, "the input must keep its original bytes");
}

/// A minimal uncompressed SWF whose single DoABC2 payload does not parse.
fn broken_abc_movie(path: &Path, payload: &[u8]) {
    let mut bytes = vec![0; 5];
    bytes.extend_from_slice(payload);
    let swf = Swf::new(6, Rect { x_min: 0, x_max: 400, y_min: 0, y_max: 300 }, 24.0, 1, vec![Tag::new(code::DO_ABC2, bytes)]);
    std::fs::write(path, swf.save(&SaveOptions { compression: Compression::None, encrypt: false }).unwrap()).unwrap();
}

#[test]
fn incomplete_scripts_exit_2_with_exit_code_and_show_in_both_formats() {
    let root = TempDir::new("cli-diff-incomplete");
    let root = root.path();
    broken_abc_movie(&root.join("a.swf"), &[0xde, 0xad, 0xbe, 0xef]);
    broken_abc_movie(&root.join("b.swf"), &[0x00, 0x01, 0x02, 0x03, 0x04]);

    // Identical broken bytes: no differences, but the verdict is not exhaustive.
    let same = diff(root, &["a.swf", "a.swf", "--kinds", "scripts", "--exit-code"]);
    assert_eq!(same.status.code(), Some(2), "{same:?}");
    assert!(String::from_utf8_lossy(&same.stderr).contains("incomplete"), "{same:?}");

    // Different broken bytes: the raw-ABC fallback detects the change, still exit 2.
    let changed = diff(root, &["a.swf", "b.swf", "--kinds", "scripts", "--exit-code"]);
    assert_eq!(changed.status.code(), Some(2), "{changed:?}");
    let unified = String::from_utf8(changed.stdout.clone()).unwrap();
    assert!(unified.contains("[incomplete]") && unified.contains("raw ABC bytes differ"), "{unified}");

    // The stat format counts the entry too.
    let stat = diff(root, &["a.swf", "b.swf", "--kinds", "scripts", "--format", "stat"]);
    assert_eq!(stat.status.code(), Some(0), "{stat:?}");
    assert!(String::from_utf8(stat.stdout.clone()).unwrap().contains("# Incomplete: 1"), "{stat:?}");

    // Without --exit-code the report is written normally (exit 0) with the section shown.
    let plain = diff(root, &["a.swf", "b.swf", "--kinds", "scripts"]);
    assert_eq!(plain.status.code(), Some(0), "{plain:?}");
    assert!(String::from_utf8(plain.stdout.clone()).unwrap().contains("[incomplete]"), "{plain:?}");
}

fn register_movie(path: &Path, register: u8) {
    use lumen::abc::{
        ns_kind, pool, Abc, Class, Instance, MethodBody, MethodInfo, Script, Trait, TraitData,
    };
    let mut abc = Abc::empty();
    let package = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
    let class = pool::qname(&mut abc, package, "Example");
    let run = pool::qname(&mut abc, package, "run");
    let code = [0x24, 7, 0xd4 + register, 0xd0 + register, 0x48];
    for method in 0..4 {
        abc.methods.push(MethodInfo {
            name: 0,
            return_type: 0,
            param_types: vec![],
            flags: 0,
            optional: vec![],
            param_names: vec![],
        });
        abc.body_of.push(Some(abc.bodies.len()));
        abc.bodies.push(MethodBody {
            method,
            max_stack: 1,
            max_regs: 3,
            init_scope_depth: 0,
            max_scope_depth: 1,
            code: if method == 3 {
                code.to_vec()
            } else {
                vec![0x47]
            },
            exceptions: vec![],
            traits: vec![],
        });
    }
    abc.instances.push(Instance {
        name: class,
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
            name: run,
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
            name: class,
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
    let swf = Swf::new(
        10,
        Rect {
            x_min: 0,
            x_max: 400,
            y_min: 0,
            y_max: 300,
        },
        24.0,
        1,
        vec![
            Tag::new(code::DO_ABC2, bytes),
            Tag::new(code::SHOW_FRAME, vec![]),
            Tag::new(code::END, vec![]),
        ],
    );
    std::fs::write(
        path,
        swf.save(&SaveOptions {
            compression: Compression::None,
            encrypt: false,
        })
        .unwrap(),
    )
    .unwrap();
}

#[test]
fn register_renumbering_exit_codes_agree_in_stat_and_unified() {
    let root = TempDir::new("cli-diff-registers");
    let root = root.path();
    register_movie(&root.join("old.swf"), 1);
    register_movie(&root.join("new.swf"), 2);

    for (flags, exit, summary) in [
        (&[][..], 0, "0 modified, 0 renamed, 1 cosmetic suppressed"),
        (
            &["--strict"][..],
            1,
            "1 modified, 0 renamed, 0 cosmetic suppressed",
        ),
        (
            &["--show-cosmetic"][..],
            1,
            "1 modified, 0 renamed, 0 cosmetic suppressed",
        ),
    ] {
        let run = |format| {
            let mut args = vec!["old.swf", "new.swf", "--exit-code", "--format", format];
            args.extend_from_slice(flags);
            let output = diff(root, &args);
            assert_eq!(output.status.code(), Some(exit), "{args:?}: {output:?}");
            assert!(output.stderr.is_empty(), "{args:?}: {output:?}");
            String::from_utf8(output.stdout).unwrap()
        };
        let stat = run("stat");
        let unified = run("unified");
        assert_eq!(stat.lines().next(), unified.lines().next());
        assert!(stat.contains(summary), "{flags:?}: {stat}");
        assert_eq!(
            unified.lines().any(|line| line.contains("(cosmetic)")),
            flags == ["--show-cosmetic"],
            "{unified}"
        );
    }
}

fn abc_op_movie(path: &Path, class_name: &str, flags: u32, code: &[u8]) {
    use lumen::abc::{
        ns_kind, pool, Abc, Class, Instance, MethodBody, MethodInfo, Script, Trait, TraitData,
    };
    let mut abc = Abc::empty();
    let package = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
    let class = pool::qname(&mut abc, package, class_name);
    let run = pool::qname(&mut abc, package, "run");
    for method in 0..4 {
        abc.methods.push(MethodInfo {
            name: 0,
            return_type: 0,
            param_types: if method == 3 { vec![0, 0] } else { vec![] },
            flags: 0,
            optional: vec![],
            param_names: vec![],
        });
        abc.body_of.push(Some(abc.bodies.len()));
        abc.bodies.push(MethodBody {
            method,
            max_stack: 3,
            max_regs: 4,
            init_scope_depth: 0,
            max_scope_depth: 1,
            code: if method == 3 { code.to_vec() } else { vec![0x47] },
            exceptions: vec![],
            traits: vec![],
        });
    }
    abc.instances.push(Instance {
        name: class,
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
            name: run,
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
            name: class,
            attrs: 0,
            data: TraitData::Class {
                slot_id: 0,
                class: 0,
            },
            metadata: vec![],
        }],
    });
    let mut bytes = flags.to_le_bytes().to_vec();
    bytes.extend_from_slice(b"main\0");
    bytes.extend(abc.to_bytes());
    let swf = Swf::new(
        10,
        Rect {
            x_min: 0,
            x_max: 400,
            y_min: 0,
            y_max: 300,
        },
        24.0,
        1,
        vec![
            Tag::new(code::DO_ABC2, bytes),
            Tag::new(code::SHOW_FRAME, vec![]),
            Tag::new(code::END, vec![]),
        ],
    );
    std::fs::write(
        path,
        swf.save(&SaveOptions {
            compression: Compression::None,
            encrypt: false,
        })
        .unwrap(),
    )
    .unwrap();
}

#[test]
fn semantic_strict_flag_exits_1_and_emits_normalized_pcode() {
    let root = TempDir::new("cli-diff-semantic-strict");
    let root = root.path();
    abc_op_movie(&root.join("old.swf"), "Example", 0, &[0xd1, 0xd2, 0xa0, 0x48]);
    abc_op_movie(&root.join("new.swf"), "Example", 0, &[0xd1, 0xd2, 0xc5, 0x48]);

    let default_run = diff(root, &["old.swf", "new.swf", "--exit-code", "--format", "stat"]);
    assert_eq!(default_run.status.code(), Some(0), "{default_run:?}");
    let default_stat = String::from_utf8(default_run.stdout).unwrap();
    assert!(default_stat.contains("0 modified"), "{default_stat}");

    let strict_run = diff(root, &["old.swf", "new.swf", "--semantic-strict", "--exit-code"]);
    assert_eq!(strict_run.status.code(), Some(1), "{strict_run:?}");
    let unified = String::from_utf8(strict_run.stdout).unwrap();
    assert!(unified.contains("normalized p-code"), "{unified}");
    assert!(unified.contains("-add") && unified.contains("+add_i"), "{unified}");
}

#[test]
fn kinds_filters_swf_bindings_and_abc_sections() {
    let root = TempDir::new("cli-diff-meta-kinds");
    let root = root.path();

    let write_meta_swf = |path: &Path, file_attrs: u32, main_cls: &str, abc_flags: u32, bin: &[u8]| {
        let mut sym = 1u16.to_le_bytes().to_vec();
        sym.extend(0u16.to_le_bytes());
        sym.extend_from_slice(main_cls.as_bytes());
        sym.push(0);

        let mut bin_body = 10u16.to_le_bytes().to_vec();
        bin_body.extend([0; 4]);
        bin_body.extend_from_slice(bin);

        let mut abc = lumen::abc::Abc::empty();
        let pkg = lumen::abc::pool::ns(&mut abc, lumen::abc::ns_kind::PACKAGE, "");
        let cls_q = lumen::abc::pool::qname(&mut abc, pkg, main_cls);
        let init = 0;
        let cinit = 1;
        let iinit = 2;
        for m in 0..3 {
            abc.methods.push(lumen::abc::MethodInfo {
                name: 0,
                return_type: 0,
                param_types: vec![],
                flags: 0,
                optional: vec![],
                param_names: vec![],
            });
            abc.body_of.push(Some(abc.bodies.len()));
            abc.bodies.push(lumen::abc::MethodBody {
                method: m,
                max_stack: 1,
                max_regs: 1,
                init_scope_depth: 0,
                max_scope_depth: 1,
                code: vec![0x47],
                exceptions: vec![],
                traits: vec![],
            });
        }
        abc.instances.push(lumen::abc::Instance {
            name: cls_q,
            super_name: 0,
            flags: 0,
            protected_ns: 0,
            interfaces: vec![],
            iinit,
            traits: vec![],
        });
        abc.classes.push(lumen::abc::Class { cinit, traits: vec![] });
        abc.scripts.push(lumen::abc::Script {
            init,
            traits: vec![lumen::abc::Trait {
                name: cls_q,
                attrs: 0,
                data: lumen::abc::TraitData::Class { slot_id: 0, class: 0 },
                metadata: vec![],
            }],
        });
        let mut abc_bytes = abc_flags.to_le_bytes().to_vec();
        abc_bytes.extend_from_slice(b"main\0");
        abc_bytes.extend(abc.to_bytes());

        let swf = Swf::new(
            10,
            Rect { x_min: 0, x_max: 400, y_min: 0, y_max: 300 },
            24.0,
            1,
            vec![
                Tag::new(code::FILE_ATTRIBUTES, file_attrs.to_le_bytes().to_vec()),
                Tag::new(code::DEFINE_BINARY_DATA, bin_body),
                Tag::new(code::SYMBOL_CLASS, sym),
                Tag::new(code::DO_ABC2, abc_bytes),
                Tag::new(code::SHOW_FRAME, vec![]),
                Tag::new(code::END, vec![]),
            ],
        );
        std::fs::write(
            path,
            swf.save(&SaveOptions { compression: Compression::None, encrypt: false }).unwrap(),
        )
        .unwrap();
    };

    write_meta_swf(&root.join("old.swf"), 0x08, "MainA", 1, b"old");
    write_meta_swf(&root.join("new.swf"), 0x09, "MainB", 0, b"new");

    let combined = diff(root, &["old.swf", "new.swf", "--kinds", "swf,bindings,abc", "--exit-code"]);
    assert_eq!(combined.status.code(), Some(1), "{combined:?}");
    let out = String::from_utf8(combined.stdout).unwrap();
    assert!(out.contains("[swf]"), "{out}");
    assert!(out.contains("[bindings]"), "{out}");
    assert!(out.contains("[abc]"), "{out}");
    assert!(!out.contains("[assets]") && !out.contains("binaryData:10"), "{out}");

    for (kind, section) in [("swf", "[swf]"), ("bindings", "[bindings]"), ("abc", "[abc]")] {
        let single = diff(root, &["old.swf", "new.swf", "--kinds", kind, "--exit-code"]);
        assert_eq!(single.status.code(), Some(1), "{kind}: {single:?}");
        let s = String::from_utf8(single.stdout).unwrap();
        assert!(s.contains(section), "{kind}: {s}");
        for other in ["[swf]", "[bindings]", "[abc]"] {
            if other != section {
                assert!(!s.contains(other), "{kind} leaked {other}: {s}");
            }
        }
    }
}
