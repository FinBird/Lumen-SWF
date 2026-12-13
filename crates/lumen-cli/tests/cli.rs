//! Compact option-surface contract for `lumen-swf-cli diff`.

mod common;

use std::path::Path;

use lumen::action::compile::{compile, Target};
use lumen::tags::code;
use lumen::Tag;

use common::TempDir;

fn diff(root: &Path, args: &[&str]) -> common::Run {
    let mut all = vec!["diff"];
    all.extend_from_slice(args);
    common::cli(root, &all)
}

fn movie(value: &str) -> Vec<u8> {
    let source = format!("trace(\"{value}\");");
    let bytes = compile(&source, 10, Target::Actions, &[], None)
        .unwrap()
        .actions
        .to_bytes();
    common::swf(vec![Tag::new(code::DO_ACTION, bytes)])
}

/// zlib stream with one stored block of four premultiplied ARGB bytes.
fn zlib(data: [u8; 4]) -> Vec<u8> {
    let (mut a, mut b) = (1u32, 0u32);
    for &byte in &data {
        a = (a + u32::from(byte)) % 65521;
        b = (b + a) % 65521;
    }
    let mut out = vec![0x78, 0x01, 0x01, 4, 0, 0xfb, 0xff];
    out.extend_from_slice(&data);
    out.extend_from_slice(&((b << 16) | a).to_be_bytes());
    out
}

/// Two 1x1 images; id 4 is exported as `images_2`, colliding with id 2's `images:2` stem.
fn images(pixels: [[u8; 4]; 2]) -> Vec<u8> {
    let tag = |id: u16, p: [u8; 4]| {
        let mut body = id.to_le_bytes().to_vec();
        body.extend([5, 1, 0, 1, 0]);
        body.extend(zlib([p[3], p[0], p[1], p[2]]));
        Tag::new(code::DEFINE_BITS_LOSSLESS2, body)
    };
    let export = Tag::new(code::EXPORT_ASSETS, b"\x01\x00\x04\x00images_2\0".to_vec());
    common::swf(vec![tag(2, pixels[0]), tag(4, pixels[1]), export])
}

#[test]
fn exit_codes() {
    let dir = TempDir::new("cli-exit");
    let root = dir.path();
    common::write(root, "old.swf", &movie("old"));
    common::write(root, "new.swf", &movie("new"));
    let bad = |payload: &[u8]| common::swf(vec![common::broken_abc(payload)]);
    common::write(root, "bad.swf", &bad(&[0xde, 0xad]));
    common::write(root, "bad2.swf", &bad(&[0, 1, 2]));

    let cases: &[(&str, &[&str], i32)] = &[
        ("identical", &["old.swf", "old.swf", "--exit-code"], 0),
        ("default", &["old.swf", "new.swf"], 0),
        ("exit-code", &["old.swf", "new.swf", "--exit-code"], 1),
        ("bad-input", &["old.swf", "missing.swf", "--exit-code"], 2),
        ("incomplete", &["bad.swf", "bad2.swf", "--exit-code"], 2),
    ];
    for (name, args, code) in cases {
        let run = diff(root, args);
        assert_eq!(run.code, *code, "{name}: {run:?}");
        if *name == "incomplete" {
            assert!(run.err.contains("incomplete"), "{name}: {run:?}");
        }
    }
}

#[test]
fn invalid_options() {
    let dir = TempDir::new("cli-invalid");
    let root = dir.path();
    common::write(root, "old.swf", &movie("old"));

    for option in [
        "--threads=0",
        "--kinds=nonsense",
        "--mode=nonsense",
        "--format=nonsense",
    ] {
        let run = diff(root, &["old.swf", "old.swf", option, "--exit-code"]);
        assert_eq!(run.code, 2, "{option}: {run:?}");
        assert!(!run.err.is_empty(), "{option}: {run:?}");
    }
}

#[test]
fn out_file() {
    let dir = TempDir::new("cli-out");
    let root = dir.path();
    let old = movie("old");
    let new = movie("new");
    common::write(root, "old.swf", &old);
    common::write(root, "new.swf", &new);

    // Either input is refused as the output.
    for input in ["old.swf", "new.swf"] {
        let out = format!("--out={input}");
        let run = diff(root, &["old.swf", "new.swf", out.as_str(), "--exit-code"]);
        assert_eq!(run.code, 2, "{input}: {run:?}");
        assert!(run.err.contains("same file"), "{input}: {run:?}");
    }

    // A hard link aliases the same file under another path.
    if std::fs::hard_link(root.join("old.swf"), root.join("link.swf")).is_ok() {
        let run = diff(
            root,
            &["old.swf", "new.swf", "--out=link.swf", "--exit-code"],
        );
        assert_eq!(run.code, 2, "hard-link: {run:?}");
        assert!(run.err.contains("same file"), "hard-link: {run:?}");
    }

    // A fresh output is written and the inputs keep their bytes.
    let run = diff(
        root,
        &["old.swf", "new.swf", "--out=diff.txt", "--exit-code"],
    );
    assert_eq!(run.code, 1, "{run:?}");
    assert!(run.out.is_empty(), "{run:?}");
    assert!(!std::fs::read(root.join("diff.txt")).unwrap().is_empty());
    assert_eq!(std::fs::read(root.join("old.swf")).unwrap(), old);
    assert_eq!(std::fs::read(root.join("new.swf")).unwrap(), new);
}

#[test]
fn visuals() {
    let dir = TempDir::new("cli-visuals");
    let root = dir.path();
    let old_px = [[10, 20, 30, 255], [70, 80, 90, 255]];
    let new_px = [[40, 50, 60, 255], [100, 110, 120, 255]];
    common::write(root, "old.swf", &images(old_px));
    common::write(root, "new.swf", &images(new_px));

    let run = diff(
        root,
        &[
            "old.swf",
            "new.swf",
            "--export-visuals",
            "vis",
            "--exit-code",
        ],
    );
    assert_eq!(run.code, 1, "{run:?}");
    let files: Vec<_> = std::fs::read_dir(root.join("vis"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    assert_eq!(files.len(), 4, "{files:?}");
    for path in &files {
        let name = path.file_name().unwrap().to_str().unwrap();
        let stem = name
            .strip_suffix(".old.png")
            .or_else(|| name.strip_suffix(".new.png"))
            .unwrap();
        for side in ["old", "new"] {
            assert!(
                files.contains(&path.with_file_name(format!("{stem}.{side}.png"))),
                "{files:?}"
            );
        }
        assert!(std::fs::read(path)
            .unwrap()
            .starts_with(&[137, 80, 78, 71, 13, 10, 26, 10]));
    }
}
