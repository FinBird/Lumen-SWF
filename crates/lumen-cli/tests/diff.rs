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
    let stat_text = String::from_utf8(stat.stdout.clone()).unwrap();
    assert!(stat_text.starts_with("# Summary:"), "{stat_text}");
    assert!(stat_text.contains("# Changes:"), "{stat_text}");
    // The default summary cap keeps the report bounded even with many groups.
    assert!(stat_text.lines().count() <= 5, "{stat_text}");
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
        (&[][..], 0, "0 modified, 0 renamed, 1 non-semantic suppressed"),
        (
            &["--mode", "pcode"][..],
            1,
            "1 modified, 0 renamed, 0 non-semantic suppressed",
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
        assert!(!unified.contains("(non-semantic)"), "{unified}");
    }
}

fn abc_op_movie(path: &Path, class_name: &str, flags: u32, code: &[u8], params: usize) {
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
            param_types: if method == 3 { vec![0; params] } else { vec![] },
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
fn pcode_flag_exits_1_and_emits_raw_pcode() {
    let root = TempDir::new("cli-diff-pcode-flag");
    let root = root.path();
    abc_op_movie(&root.join("old.swf"), "Example", 0, &[0xd1, 0xd2, 0xa0, 0x48], 2);
    abc_op_movie(&root.join("new.swf"), "Example", 0, &[0xd1, 0xd2, 0xc5, 0x48], 2);

    // Semantic default folds add vs add_i as non-semantic; raw p-code does not.
    let default_run = diff(root, &["old.swf", "new.swf", "--exit-code", "--format", "stat"]);
    assert_eq!(default_run.status.code(), Some(0), "{default_run:?}");
    let default_stat = String::from_utf8(default_run.stdout).unwrap();
    assert!(default_stat.contains("0 modified"), "{default_stat}");

    let pcode_run = diff(root, &["old.swf", "new.swf", "--mode", "pcode", "--exit-code"]);
    assert_eq!(pcode_run.status.code(), Some(1), "{pcode_run:?}");
    let unified = String::from_utf8(pcode_run.stdout).unwrap();
    assert!(unified.contains("raw p-code"), "{unified}");
    assert!(unified.contains("-ofs0002 add") && unified.contains("+ofs0002 add_i"), "{unified}");

    // The machine-readable mode reports which phase produced the verdict.
    let json = diff(root, &["old.swf", "new.swf", "--mode", "pcode", "--format", "json"]);
    let value: serde_json::Value = serde_json::from_slice(&json.stdout).unwrap();
    assert_eq!(value["mode"], "pcode", "{value}");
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

#[test]
fn summary_groups_limit_and_help_list_all_kinds() {
    use lumen::diff::DiffKind;

    let root = TempDir::new("cli-diff-summary");
    let root = root.path();
    register_movie(&root.join("old.swf"), 1);
    register_movie(&root.join("new.swf"), 2);

    // --mode pcode makes the renumbered method a real change; the semantic summary groups it.
    let unified = diff(root, &["old.swf", "new.swf", "--mode", "pcode"]);
    assert_eq!(unified.status.code(), Some(0), "{unified:?}");
    let text = String::from_utf8(unified.stdout.clone()).unwrap();
    assert!(text.starts_with("# Summary:"), "{text}");
    assert!(text.contains("# Changes:"), "{text}");
    assert!(text.contains("changed methods (1)"), "{text}");
    // The representative entry names the script and the unit.
    assert!(text.contains("demo.Example static run"), "{text}");
    // The section names one copy-pasteable command for the changed method, with the real input
    // files: p-code mode never falls back, so no per-unit hint is printed and the footer is it.
    assert!(
        text.contains("# Tip: inspect bytecode with: lumen-swf-cli pcode old.swf \"demo.Example\" --method \"static run\""),
        "{text}"
    );
    // The new side is named too, since the caller passed both real paths.
    assert!(
        text.contains("(new side: lumen-swf-cli pcode new.swf \"demo.Example\" --method \"static run\")"),
        "{text}"
    );
    // The unified format starts with the same header block the stat format emits.
    let stat = diff(root, &["old.swf", "new.swf", "--mode", "pcode", "--format", "stat"]);
    let stat_text = String::from_utf8(stat.stdout).unwrap();
    assert_eq!(text.lines().next(), stat_text.lines().next());

    // A limit of 1 truncates entries to one line; with a single entry nothing is hidden.
    let capped = diff(root, &["old.swf", "new.swf", "--mode", "pcode", "--summary-limit", "1", "--format", "stat"]);
    assert_eq!(capped.status.code(), Some(0), "{capped:?}");

    // A limit of 0 shows every entry without truncation.
    let all = diff(root, &["old.swf", "new.swf", "--mode", "pcode", "--summary-limit", "0", "--format", "stat"]);
    assert_eq!(all.status.code(), Some(0), "{all:?}");
    let all_text = String::from_utf8(all.stdout).unwrap();
    assert_eq!(all_text.lines().count(), stat_text.lines().count(), "--summary-limit 0 must not truncate");

    // DiffKind::parse accepts every canonical name (the single source of truth) and keeps
    // the export aliases working.
    for name in DiffKind::canonical_names() {
        assert!(DiffKind::parse(name).is_some(), "{name} must parse");
    }
    assert!(DiffKind::parse("binary").is_some());
    assert!(DiffKind::parse("video").is_some());
    assert!(DiffKind::parse("morph").is_some());
    assert!(DiffKind::parse("nonsense").is_none());

    // The help text lists every canonical kind and explains both script modes and json-stat.
    let help = Command::new(env!("CARGO_BIN_EXE_lumen-swf-cli")).arg("diff").arg("--help").output().unwrap();
    assert_eq!(help.status.code(), Some(0), "{help:?}");
    let help_text = String::from_utf8(help.stdout).unwrap();
    for kind in DiffKind::canonical_names() {
        assert!(help_text.contains(kind), "help must list {kind}: {help_text}");
    }
    assert!(
        help_text.contains("falls back to normalized p-code"),
        "help must explain the default semantic mode: {help_text}"
    );
    assert!(help_text.contains("--mode"), "help must list --mode: {help_text}");
    assert!(help_text.contains("json-stat"), "help must list json-stat: {help_text}");

    // An unknown kind still exits 2 with an error naming the value.
    let bad = diff(root, &["old.swf", "new.swf", "--kinds", "nonsense", "--exit-code"]);
    assert_eq!(bad.status.code(), Some(2), "{bad:?}");
    let bad_text = String::from_utf8_lossy(&bad.stderr);
    assert!(bad_text.contains("unknown diff kind"), "{bad:?}");
    // The error lists the canonical kinds, generated from the same source as the help.
    assert!(bad_text.contains("valid kinds are header, swf, bindings, abc, images"), "{bad:?}");
}

#[test]
fn color_flag_controls_ansi_escapes_and_auto_keeps_piped_output_plain() {
    let root = TempDir::new("cli-diff-color");
    let root = root.path();
    register_movie(&root.join("old.swf"), 1);
    register_movie(&root.join("new.swf"), 2);

    // `always` colorizes the section header, the summary line, and the diff lines.
    let always = diff(root, &["old.swf", "new.swf", "--mode", "pcode", "--color", "always"]);
    assert_eq!(always.status.code(), Some(0), "{always:?}");
    let text = String::from_utf8(always.stdout).unwrap();
    assert!(text.contains("\u{1b}[1m# Summary:"), "{text:?}");
    assert!(text.contains("\u{1b}[1;36m[scripts]\u{1b}[0m"), "{text:?}");
    assert!(text.contains("\u{1b}[32m+"), "{text:?}");

    // `never` emits none, and neither does `auto` on a pipe or when writing to `--out`.
    let never = diff(root, &["old.swf", "new.swf", "--mode", "pcode", "--color", "never"]);
    assert_eq!(never.status.code(), Some(0), "{never:?}");
    let never_text = String::from_utf8(never.stdout).unwrap();
    assert!(!never_text.contains('\u{1b}'), "{never_text:?}");
    let piped = diff(root, &["old.swf", "new.swf", "--mode", "pcode"]);
    assert!(!String::from_utf8(piped.stdout).unwrap().contains('\u{1b}'), "a pipe is not a terminal");
    let redirected = diff(root, &["old.swf", "new.swf", "--mode", "pcode", "--out", "report.txt"]);
    assert_eq!(redirected.status.code(), Some(0), "{redirected:?}");
    let written = std::fs::read_to_string(root.join("report.txt")).unwrap();
    assert!(!written.contains('\u{1b}'), "{written:?}");

    // Unknown values are rejected by the parser rather than silently ignored.
    let bad = diff(root, &["old.swf", "new.swf", "--color", "sometimes"]);
    assert_eq!(bad.status.code(), Some(2), "{bad:?}");
}

#[test]
fn signature_only_change_is_a_changed_method_not_metadata_only() {
    let root = TempDir::new("cli-diff-signature");
    let root = root.path();
    // Identical bodies, but the method gains a parameter: signature-only.
    abc_op_movie(&root.join("old.swf"), "Example", 0, &[0xd1, 0xd2, 0x48], 2);
    abc_op_movie(&root.join("new.swf"), "Example", 0, &[0xd1, 0xd2, 0x48], 3);

    let run = diff(root, &["old.swf", "new.swf", "--format", "stat"]);
    assert_eq!(run.status.code(), Some(0), "{run:?}");
    let text = String::from_utf8(run.stdout).unwrap();
    assert!(text.contains("changed methods (1)"), "{text}");
    assert!(!text.contains("metadata only"), "signature-only must not be metadata only: {text}");
}

fn position_metadata_movie(path: &Path, position: &str) {
    use lumen::abc::{trait_attr, Metadata};
    let mut abc = lumen::abc::Abc::empty();
    let package = lumen::abc::pool::ns(&mut abc, lumen::abc::ns_kind::PACKAGE, "demo");
    let class = lumen::abc::pool::qname(&mut abc, package, "Example");
    let run = lumen::abc::pool::qname(&mut abc, package, "run");
    for method in 0..4 {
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
            method,
            max_stack: 3,
            max_regs: 4,
            init_scope_depth: 0,
            max_scope_depth: 1,
            code: if method == 3 { vec![0x24, 0x07, 0x48] } else { vec![0x47] },
            exceptions: vec![],
            traits: vec![],
        });
    }
    let name = lumen::abc::pool::str_id(&mut abc, "__go_to_definition_help");
    let key = lumen::abc::pool::str_id(&mut abc, "pos");
    let value = lumen::abc::pool::str_id(&mut abc, position);
    abc.metadata.push(Metadata { name, keys: vec![key], values: vec![value] });
    abc.instances.push(lumen::abc::Instance {
        name: class,
        super_name: 0,
        flags: 0,
        protected_ns: 0,
        interfaces: vec![],
        iinit: 2,
        traits: vec![],
    });
    abc.classes.push(lumen::abc::Class {
        cinit: 1,
        traits: vec![lumen::abc::Trait {
            name: run,
            attrs: trait_attr::METADATA,
            data: lumen::abc::TraitData::Method { disp_id: 0, method: 3 },
            metadata: vec![0],
        }],
    });
    abc.scripts.push(lumen::abc::Script {
        init: 0,
        traits: vec![lumen::abc::Trait {
            name: class,
            attrs: 0,
            data: lumen::abc::TraitData::Class { slot_id: 0, class: 0 },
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
fn compiler_position_metadata_drift_is_non_semantic_not_metadata_only() {
    let root = TempDir::new("cli-diff-pos-metadata");
    let root = root.path();
    position_metadata_movie(&root.join("old.swf"), "12:5");
    position_metadata_movie(&root.join("new.swf"), "13:9");

    // Default: folded entirely — exit 0, no script sections, no metadata-only group.
    for format in ["stat", "unified"] {
        let run = diff(root, &["old.swf", "new.swf", "--exit-code", "--format", format]);
        assert_eq!(run.status.code(), Some(0), "{format}: {run:?}");
        let text = String::from_utf8(run.stdout).unwrap();
        assert!(!text.contains("metadata only"), "{format}: {text}");
    }
    let stat = diff(root, &["old.swf", "new.swf", "--exit-code", "--format", "stat"]);
    let text = String::from_utf8(stat.stdout).unwrap();
    assert!(text.contains("0 added, 0 removed, 0 modified"), "{text}");
    assert!(text.contains("1 non-semantic suppressed"), "{text}");

    // --mode pcode: the position metadata is compared verbatim and reported, exit 1.
    let pcode = diff(root, &["old.swf", "new.swf", "--exit-code", "--mode", "pcode"]);
    assert_eq!(pcode.status.code(), Some(1), "{pcode:?}");
    let text = String::from_utf8(pcode.stdout).unwrap();
    assert!(text.contains("metadata changed"), "{text}");
    let pcode_stat = diff(root, &["old.swf", "new.swf", "--mode", "pcode", "--format", "stat"]);
    let text = String::from_utf8(pcode_stat.stdout).unwrap();
    assert!(text.contains("1 modified") && text.contains("0 non-semantic suppressed"), "{text}");

    // Mirror: the reversed comparison folds the same way.
    let mirror = diff(root, &["new.swf", "old.swf", "--exit-code", "--format", "stat"]);
    assert_eq!(mirror.status.code(), Some(0), "{mirror:?}");
    let text = String::from_utf8(mirror.stdout).unwrap();
    assert!(text.contains("1 non-semantic suppressed"), "{text}");
}

/// Minimal zlib stream with stored (uncompressed) blocks: the CLI test crate has no
/// compressor dependency of its own, and DefineBitsLossless2 only needs a stream the diff
/// decoder accepts.
fn zlib_store(data: &[u8]) -> Vec<u8> {
    let mut out = vec![0x78, 0x01];
    let mut start = 0;
    while start < data.len() {
        let len = (data.len() - start).min(0xffff);
        let last = start + len == data.len();
        out.push(u8::from(last));
        out.extend_from_slice(&(len as u16).to_le_bytes());
        out.extend_from_slice(&(!(len as u16)).to_le_bytes());
        out.extend_from_slice(&data[start..start + len]);
        start += len;
    }
    let (mut a, mut b) = (1u32, 0u32);
    for &byte in data {
        a = (a + u32::from(byte)) % 65521;
        b = (b + a) % 65521;
    }
    // RFC 1950 stores the Adler-32 big-endian, unlike the block lengths above.
    out.extend_from_slice(&((b << 16) | a).to_be_bytes());
    out
}

fn lossless2(id: u16, pixels: &[[u8; 4]], width: u16, height: u16) -> Tag {
    // Premultiplied ARGB rows, as DefineBitsLossless2 format 5 stores them.
    let mut raw = Vec::with_capacity(pixels.len() * 4);
    for [r, g, b, a] in pixels {
        raw.extend_from_slice(&[*a, *r, *g, *b]);
    }
    let mut body = id.to_le_bytes().to_vec();
    body.push(5);
    body.extend_from_slice(&width.to_le_bytes());
    body.extend_from_slice(&height.to_le_bytes());
    body.extend_from_slice(&zlib_store(&raw));
    Tag::new(code::DEFINE_BITS_LOSSLESS2, body)
}

fn image_movie(path: &Path, pixels: &[[u8; 4]], width: u16, height: u16) {
    let tags = vec![
        lossless2(2, pixels, width, height),
        Tag::new(code::SHOW_FRAME, vec![]),
        Tag::new(code::END, vec![]),
    ];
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
        tags,
    );
    let bytes = swf
        .save(&SaveOptions {
            compression: Compression::None,
            encrypt: false,
        })
        .unwrap();
    std::fs::write(path, bytes).unwrap();
}

#[test]
fn export_visuals_writes_a_png_triple_per_changed_image() {
    let root = TempDir::new("cli-diff-visuals");
    let root = root.path();
    image_movie(&root.join("old.swf"), &[[10, 20, 30, 255]], 1, 1);
    image_movie(&root.join("new.swf"), &[[40, 50, 60, 255]], 1, 1);

    let output = diff(
        root,
        &["old.swf", "new.swf", "--export-visuals", "visuals", "--exit-code"],
    );
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let text = String::from_utf8(output.stdout.clone()).unwrap();
    assert!(text.contains("image: 1x1 (1/1 pixels changed, 100.00%)"), "{text}");

    for suffix in ["old", "new", "diff"] {
        let path = root.join(format!("visuals/images_2.{suffix}.png"));
        let png = std::fs::read(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        assert_eq!(&png[..8], b"\x89PNG\r\n\x1a\n", "{suffix}: not a PNG");
    }

    // Identical inputs have no changed image to export; no directory is created.
    let same = diff(root, &["old.swf", "old.swf", "--export-visuals", "empty", "--exit-code"]);
    assert_eq!(same.status.code(), Some(0), "{same:?}");
    assert!(!root.join("empty").exists(), "{same:?}");

    // `--kinds` without images: the export is skipped with a warning and no directory.
    let skipped = diff(
        root,
        &[
            "old.swf",
            "new.swf",
            "--kinds",
            "scripts",
            "--export-visuals",
            "skipped",
            "--exit-code",
        ],
    );
    assert_eq!(skipped.status.code(), Some(0), "{skipped:?}");
    assert!(
        String::from_utf8_lossy(&skipped.stderr).contains("--export-visuals skipped"),
        "{skipped:?}"
    );
    assert!(!root.join("skipped").exists(), "{skipped:?}");
}

/// Two changed images whose keys collapse to one sanitized stem (`images:2` and an exported
/// `images_2`) must not silently overwrite each other's PNG triples. The export disambiguates
/// deterministically, and the same report produces the same file set twice.
#[test]
fn export_visuals_disambiguates_colliding_stems() {
    let root = TempDir::new("cli-diff-visuals-collide");
    let root = root.path();
    // `images:2` sanitizes to `images_2`; the exported `images_2` keeps its name as-is.
    let tags = |pixels: [[u8; 4]; 2]| {
        let mut export = 2u16.to_le_bytes().to_vec();
        export.extend(4u16.to_le_bytes());
        export.extend_from_slice(b"images_2");
        export.push(0);
        vec![
            lossless2(2, &[pixels[0]], 1, 1),
            lossless2(4, &[pixels[1]], 1, 1),
            Tag::new(code::EXPORT_ASSETS, export),
            Tag::new(code::SHOW_FRAME, vec![]),
            Tag::new(code::END, vec![]),
        ]
    };
    let write = |path: &Path, pixels: [[u8; 4]; 2]| {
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
            tags(pixels),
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
    };
    write(&root.join("old.swf"), [[10, 20, 30, 255], [70, 80, 90, 255]]);
    write(&root.join("new.swf"), [[40, 50, 60, 255], [100, 110, 120, 255]]);

    let output = diff(root, &["old.swf", "new.swf", "--export-visuals", "visuals", "--exit-code"]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let text = String::from_utf8(output.stdout.clone()).unwrap();
    assert!(text.contains("~ images "), "{text}");

    // Every exported triple must be a real PNG, and there must be six of them: two keys x
    // three suffixes. A silent overwrite leaves only three.
    let mut files: Vec<_> = std::fs::read_dir(root.join("visuals"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    files.sort();
    assert_eq!(files.len(), 6, "each changed image keeps its own triple: {files:?}");
    for file in &files {
        let png = std::fs::read(root.join("visuals").join(file)).unwrap();
        assert_eq!(&png[..8], b"\x89PNG\r\n\x1a\n", "{file}: not a PNG");
    }
    // The unsanitized key keeps its literal name; the colliding one carries a stable
    // disambiguator rather than the same bytes under the same name.
    assert!(files.contains(&"images_2.old.png".to_owned()), "{files:?}");
    let collided = files
        .iter()
        .find(|file| file.starts_with("images_2_") && file.ends_with(".old.png"))
        .unwrap_or_else(|| panic!("the `images:2` key needs its own stem: {files:?}"));
    assert!(!collided.is_empty(), "{files:?}");

    // Determinism: a second run over the same inputs produces the exact same file set.
    let again = diff(root, &["old.swf", "new.swf", "--export-visuals", "again", "--exit-code"]);
    assert_eq!(again.status.code(), Some(1), "{again:?}");
    let mut again_files: Vec<_> = std::fs::read_dir(root.join("again"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    again_files.sort();
    assert_eq!(again_files, files, "the stem choice must be deterministic");
}

#[test]
fn json_format_is_a_versioned_envelope_and_mirrors() {
    let root = TempDir::new("cli-diff-json");
    let root = root.path();
    movie(&root.join("old.swf"), "old");
    movie(&root.join("new.swf"), "new");

    let forward = diff(root, &["old.swf", "new.swf", "--format", "json", "--exit-code"]);
    assert_eq!(forward.status.code(), Some(1), "{forward:?}");
    let text = String::from_utf8(forward.stdout.clone()).unwrap();
    let forward: serde_json::Value =
        serde_json::from_str(&text).unwrap_or_else(|error| panic!("{error}: {text}"));
    assert_eq!(forward["schema_version"], 2, "{forward}");
    assert_eq!(forward["mode"], "semantic", "{forward}");
    assert_eq!(forward["include_hunks"], true, "{forward}");
    assert!(forward["semantic_summary"]["groups"].is_array(), "{forward}");
    assert!(!forward["semantic_summary"]["groups"].as_array().unwrap().is_empty(), "{forward}");
    assert!(forward["summary"]["modified"].as_u64().unwrap() >= 1, "{forward}");
    assert!(!forward["scripts"].as_array().unwrap().is_empty(), "{forward}");

    // A self-diff is a complete, empty envelope and still exits 0.
    let same = diff(root, &["old.swf", "old.swf", "--format", "json", "--exit-code"]);
    assert_eq!(same.status.code(), Some(0), "{same:?}");
    let same: serde_json::Value = serde_json::from_str(&String::from_utf8(same.stdout).unwrap()).unwrap();
    assert_eq!(same["schema_version"], 2, "{same}");
    assert_eq!(same["summary"]["modified"], 0, "{same}");
    assert!(same["semantic_summary"]["groups"].as_array().unwrap().is_empty(), "{same}");
    assert!(same["scripts"].as_array().unwrap().is_empty(), "{same}");

    // Reversing the sides mirrors the envelope: same counts, same number of script entries.
    let reverse = diff(root, &["new.swf", "old.swf", "--format", "json", "--exit-code"]);
    assert_eq!(reverse.status.code(), Some(1), "{reverse:?}");
    let reverse: serde_json::Value =
        serde_json::from_str(&String::from_utf8(reverse.stdout).unwrap()).unwrap();
    assert_eq!(reverse["schema_version"], 2, "{reverse}");
    assert_eq!(reverse["summary"], forward["summary"], "the summary mirrors");
    assert_eq!(
        reverse["scripts"].as_array().unwrap().len(),
        forward["scripts"].as_array().unwrap().len(),
        "{reverse}"
    );
    assert_eq!(
        reverse["semantic_summary"]["groups"].as_array().unwrap().len(),
        forward["semantic_summary"]["groups"].as_array().unwrap().len(),
        "{reverse}"
    );

    // json-stat keeps the envelope, counts, and verdicts but drops every rendered hunk.
    let lean = diff(root, &["old.swf", "new.swf", "--format", "json-stat", "--exit-code"]);
    assert_eq!(lean.status.code(), Some(1), "{lean:?}");
    let lean: serde_json::Value =
        serde_json::from_str(&String::from_utf8(lean.stdout).unwrap()).unwrap();
    assert_eq!(lean["schema_version"], 2, "{lean}");
    assert_eq!(lean["mode"], "semantic", "{lean}");
    assert_eq!(lean["include_hunks"], false, "{lean}");
    assert_eq!(lean["summary"], forward["summary"], "the counts mirror");
    assert_eq!(
        lean["scripts"].as_array().unwrap().len(),
        forward["scripts"].as_array().unwrap().len(),
        "{lean}"
    );
    let serialized = lean.to_string();
    assert!(!serialized.contains("\"hunks\""), "{serialized}");
    assert!(!serialized.contains("\"views\""), "{serialized}");
}

#[test]
fn mode_tier_selects_the_view_and_the_report_phase() {
    let root = TempDir::new("cli-diff-mode-tiers");
    let root = root.path();
    movie(&root.join("old.swf"), "old");
    movie(&root.join("new.swf"), "new");

    // auto (default): semantic mode, ActionScript view.
    let auto = diff(root, &["old.swf", "new.swf", "--format", "json", "--exit-code"]);
    assert_eq!(auto.status.code(), Some(1), "{auto:?}");
    let value: serde_json::Value = serde_json::from_slice(&auto.stdout).unwrap();
    assert_eq!(value["mode"], "semantic", "{value}");

    // as: also semantic, but the flag parses and the verdict flow is the same here.
    let as_run = diff(root, &["old.swf", "new.swf", "--mode", "as", "--format", "json", "--exit-code"]);
    assert_eq!(as_run.status.code(), Some(1), "{as_run:?}");
    let value: serde_json::Value = serde_json::from_slice(&as_run.stdout).unwrap();
    assert_eq!(value["mode"], "semantic", "{value}");
    let units = &value["scripts"][0]["change"]["units"];
    assert!(units.as_array().unwrap().iter().all(|u| u["views"]
        .as_array()
        .unwrap()
        .iter()
        .all(|v| v["kind"] == "as")), "{value}");

    // pcode: verbatim, the phase flips and the views are raw p-code.
    let pcode = diff(root, &["old.swf", "new.swf", "--mode", "pcode", "--format", "json", "--exit-code"]);
    assert_eq!(pcode.status.code(), Some(1), "{pcode:?}");
    let value: serde_json::Value = serde_json::from_slice(&pcode.stdout).unwrap();
    assert_eq!(value["mode"], "pcode", "{value}");
    let units = &value["scripts"][0]["change"]["units"];
    assert!(units.as_array().unwrap().iter().all(|u| u["views"]
        .as_array()
        .unwrap()
        .iter()
        .all(|v| v["kind"] == "raw-pcode")), "{value}");

    // An unknown tier is a usage error, not a silent fallback.
    let bad = diff(root, &["old.swf", "new.swf", "--mode", "nonsense"]);
    assert_eq!(bad.status.code(), Some(2), "{bad:?}");
}
