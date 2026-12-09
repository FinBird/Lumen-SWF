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
