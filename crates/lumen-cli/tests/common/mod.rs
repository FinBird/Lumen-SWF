//! Minimal fixtures for the compact `diff` CLI contract tests.

use std::path::Path;
use std::process::Command;

use lumen::tags::code;
use lumen::types::Rect;
use lumen::{Compression, SaveOptions, Swf, Tag};

#[path = "../../../lumen/tests/support/api_examples/temp_dir.rs"]
mod temp_dir;
pub use temp_dir::TempDir;

pub fn swf(mut tags: Vec<Tag>) -> Vec<u8> {
    tags.extend([
        Tag::new(code::SHOW_FRAME, vec![]),
        Tag::new(code::END, vec![]),
    ]);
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
    swf.save(&SaveOptions {
        compression: Compression::None,
        encrypt: false,
    })
    .unwrap()
}

pub fn write(dir: &Path, name: &str, bytes: &[u8]) {
    std::fs::write(dir.join(name), bytes).unwrap();
}

/// A DoABC2 tag whose payload does not parse.
pub fn broken_abc(payload: &[u8]) -> Tag {
    let mut bytes = vec![0; 5];
    bytes.extend_from_slice(payload);
    Tag::new(code::DO_ABC2, bytes)
}

#[derive(Debug)]
pub struct Run {
    pub code: i32,
    pub out: String,
    pub err: String,
}

pub fn cli(dir: &Path, args: &[&str]) -> Run {
    let output = Command::new(env!("CARGO_BIN_EXE_lumen-swf-cli"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    Run {
        code: output.status.code().unwrap_or(-1),
        out: String::from_utf8_lossy(&output.stdout).into_owned(),
        err: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}
