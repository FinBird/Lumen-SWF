//! PR4/5 asset-side regressions: companion-tag hashing, id-map timeline reference alignment,
//! PlaceObject3/4 ClassName variable-length parsing, and orphan companion warnings.
//!
//! Written against the library's public API only; the coordinator moves this file into the
//! test tree and runs it against the final `index.rs`.

use lumen::diff::{
    diff_swfs, write_unified, AssetChange, BindingChange, BindingKind, DiffKind, DiffOptions,
    RenderOptions,
};
use lumen::export::Kind;
use lumen::tags::code;
use lumen::types::Rect;
use lumen::{Compression, SaveOptions, Swf, Tag};

fn swf(version: u8, tags: Vec<Tag>) -> Swf {
    let mut tags = tags;
    tags.push(Tag::new(code::SHOW_FRAME, vec![]));
    tags.push(Tag::new(code::END, vec![]));
    let parsed = Swf::new(
        version,
        Rect {
            x_min: 0,
            x_max: 800,
            y_min: 0,
            y_max: 600,
        },
        24.0,
        1,
        tags,
    );
    let bytes = parsed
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

fn sprite(id: u16, children: Vec<Tag>) -> Tag {
    let mut body = id.to_le_bytes().to_vec();
    body.extend(1u16.to_le_bytes()); // frame count
    body.extend(tag_stream(&children));
    Tag::new(code::DEFINE_SPRITE, body)
}

fn tag_stream(tags: &[Tag]) -> Vec<u8> {
    let mut writer = lumen::io::Writer::new();
    for tag in tags {
        tag.write(&mut writer);
    }
    writer.data
}

/// PlaceObject2 placing `character` at `depth` (flags: has character, has nothing else).
fn place2(depth: u16, character: u16) -> Tag {
    let mut body = vec![0x02];
    body.extend(depth.to_le_bytes());
    body.extend(character.to_le_bytes());
    Tag::new(code::PLACE_OBJECT2, body)
}

/// PlaceObject3 with a ClassName (has-class-name flag) and a character id, nothing else set.
/// The ClassName string is variable length; the character id follows it.
fn place3(depth: u16, class_name: &str, character: u16) -> Tag {
    let mut body = vec![0x02, 0x08]; // f1: has character; f2: has class name
    body.extend(depth.to_le_bytes());
    body.extend_from_slice(class_name.as_bytes());
    body.push(0);
    body.extend(character.to_le_bytes());
    Tag::new(code::PLACE_OBJECT3, body)
}

/// PlaceObject4: as PlaceObject3 plus a non-empty AMF3 tail (a plain string).
fn place4(depth: u16, class_name: &str, character: u16, amf: &[u8]) -> Tag {
    let mut body = vec![0x02, 0x08];
    body.extend(depth.to_le_bytes());
    body.extend_from_slice(class_name.as_bytes());
    body.push(0);
    body.extend(character.to_le_bytes());
    body.extend_from_slice(amf);
    Tag::new(code::PLACE_OBJECT4, body)
}

/// A small AMF3 string payload for PlaceObject4 tails.
fn amf3_str(s: &str) -> Vec<u8> {
    let mut v = vec![0x06];
    // U29 string encoding: (len << 1) | 1, plain for short strings.
    v.push(((s.len() as u8) << 1) | 1);
    v.extend_from_slice(s.as_bytes());
    v
}

fn remove_object(depth: u16, character: u16) -> Tag {
    let mut body = character.to_le_bytes().to_vec();
    body.extend(depth.to_le_bytes());
    Tag::new(code::REMOVE_OBJECT, body)
}

fn start_sound(sound: u16) -> Tag {
    let mut body = sound.to_le_bytes().to_vec();
    body.push(0); // no sound info
    Tag::new(code::START_SOUND, body)
}

/// DefineFontName: font id, name, copyright — display metadata attached to a font.
fn font_name(font: u16, name: &str) -> Tag {
    let mut body = font.to_le_bytes().to_vec();
    body.extend_from_slice(name.as_bytes());
    body.push(0);
    body.push(0); // empty copyright
    Tag::new(code::DEFINE_FONT_NAME, body)
}

/// DefineFontAlignZones: font id, thickness byte, zone table (kept minimal).
fn font_align_zones(font: u16, thickness: u8) -> Tag {
    let mut body = font.to_le_bytes().to_vec();
    body.push(thickness);
    body.push(0); // zero zones
    Tag::new(code::DEFINE_FONT_ALIGN_ZONES, body)
}

/// DefineScalingGrid: character id + splitter RECT (all zeros, 4 bytes).
fn scaling_grid(character: u16) -> Tag {
    let mut body = character.to_le_bytes().to_vec();
    body.extend([0, 0, 0, 0]);
    Tag::new(code::DEFINE_SCALING_GRID, body)
}

fn asset<'a>(report: &'a lumen::diff::DiffReport, key: &str) -> Option<&'a lumen::diff::AssetDiff> {
    report.assets.iter().find(|a| a.key == key)
}

fn assets_only(kinds: &[DiffKind]) -> DiffOptions {
    DiffOptions {
        kinds: kinds.iter().copied().collect(),
        show_non_semantic: true,
        ..Default::default()
    }
}

// ---------------------------------------------------------------------------
// PR4: companion tags fold into the referenced character's asset.
// ---------------------------------------------------------------------------

/// A DefineFontName's payload belongs to its font: renaming the font (same glyph table) is a
/// `Modified` on the font asset with a metadata detail, not an orphaned, silent, or duplicated
/// change.
#[test]
fn font_name_edit_is_a_font_asset_change() {
    let old = swf(
        10,
        vec![
            binary(7, b"font"),
            font_name(7, "Old Name"),
            export_name(7, "face"),
        ],
    );
    let new = swf(
        10,
        vec![
            binary(7, b"font"),
            font_name(7, "New Name"),
            export_name(7, "face"),
        ],
    );
    let report = diff_swfs(
        &old,
        &new,
        &assets_only(&[DiffKind::Export(Kind::BinaryData)]),
    )
    .unwrap();
    let font = asset(&report, "face").expect("the rename surfaces on the font's asset");
    assert!(
        matches!(
            font.change,
            AssetChange::Modified {
                old_id: Some(7),
                new_id: Some(7),
                ..
            }
        ),
        "{report:#?}"
    );
    let AssetChange::Modified { details, .. } = &font.change else {
        unreachable!()
    };
    assert!(
        details
            .iter()
            .any(|d| d.field.contains("Name") && d.new.contains("New Name")),
        "the rename shows in metadata details: {details:?}"
    );
    // No duplicate: the only asset entry is the font's own.
    assert_eq!(report.assets.len(), 1, "{report:#?}");
}

/// The companion payload is part of the identity hash: a font whose name changed cannot be
/// reported as byte-identical, and a font whose id moved together with its companion tag stays
/// an `IdShifted` non-semantic pair (same stripped payload on both sides).
#[test]
fn companion_and_id_shift_together_stay_id_shifted() {
    // Font id 3 -> 9, everything else (glyph payload + companion) byte-identical.
    let old = swf(
        10,
        vec![
            binary(3, b"font"),
            font_name(3, "Same"),
            export_name(3, "face"),
        ],
    );
    let new = swf(
        10,
        vec![
            binary(9, b"font"),
            font_name(9, "Same"),
            export_name(9, "face"),
        ],
    );
    let report = diff_swfs(
        &old,
        &new,
        &assets_only(&[DiffKind::Export(Kind::BinaryData)]),
    )
    .unwrap();
    let face = asset(&report, "face").expect("paired by export name");
    assert!(
        matches!(
            face.change,
            AssetChange::IdShifted {
                old_id: 3,
                new_id: 9,
                ..
            }
        ),
        "same stripped payload with companions: still non-semantic: {report:#?}"
    );
    // Without show_non_semantic the shift is suppressed, not misreported as Modified.
    let plain = DiffOptions {
        kinds: [DiffKind::Export(Kind::BinaryData)].into(),
        ..Default::default()
    };
    let report = diff_swfs(&old, &new, &plain).unwrap();
    assert!(report.assets.is_empty(), "{report:#?}");
    assert_eq!(report.summary.non_semantic_suppressed, 1, "{report:#?}");
}

/// A companion tag whose character is not in the compared set (or absent) becomes a warning,
/// never a silent skip.
#[test]
fn companion_without_character_is_a_warning() {
    // Font id 40 is never defined.
    let old = swf(10, vec![font_name(40, "Ghost")]);
    let new = swf(10, vec![font_name(40, "Ghost")]);
    let report = diff_swfs(&old, &new, &DiffOptions::default()).unwrap();
    assert!(report.assets.is_empty(), "{report:#?}");
    assert!(
        report
            .warnings
            .iter()
            .any(|w| w.contains("old") && w.contains("DefineFontName")),
        "an unowned companion warns once per side: {report:#?}"
    );
    assert!(
        report
            .warnings
            .iter()
            .any(|w| w.contains("new") && w.contains("DefineFontName")),
        "{report:#?}"
    );
    // Identical orphans on both sides still warn (they cannot be paired into any asset).
    assert!(
        report.warnings.iter().any(|w| w.contains("new")),
        "{report:#?}"
    );
}

/// Two different companion kinds on one character both fold in, deterministically ordered.
#[test]
fn multiple_companions_fold_into_one_asset() {
    let same_font = |name: &str| {
        swf(
            10,
            vec![
                binary(5, b"font"),
                font_name(5, name),
                font_align_zones(5, 0x40),
                export_name(5, "face"),
            ],
        )
    };
    let report = diff_swfs(
        &same_font("A"),
        &same_font("A"),
        &assets_only(&[DiffKind::Export(Kind::BinaryData)]),
    )
    .unwrap();
    assert!(
        report.assets.is_empty(),
        "identical companions hash equal: {report:#?}"
    );
    assert!(report.warnings.is_empty(), "{report:#?}");

    // Editing only the align-zones thickness shows as the font asset changing.
    let other = swf(
        10,
        vec![
            binary(5, b"font"),
            font_name(5, "A"),
            font_align_zones(5, 0x20),
            export_name(5, "face"),
        ],
    );
    let report = diff_swfs(
        &same_font("A"),
        &other,
        &assets_only(&[DiffKind::Export(Kind::BinaryData)]),
    )
    .unwrap();
    assert!(
        matches!(
            asset(&report, "face").map(|a| &a.change),
            Some(AssetChange::Modified { .. })
        ),
        "{report:#?}"
    );
}

/// A scaling grid on a sprite follows the sprite id shift: same stripped payload, IdShifted.
#[test]
fn scaling_grid_follows_sprite_id_shift() {
    let old = swf(10, vec![sprite(4, vec![]), scaling_grid(4)]);
    let new = swf(10, vec![sprite(9, vec![]), scaling_grid(9)]);
    let report = diff_swfs(&old, &new, &assets_only(&[DiffKind::Export(Kind::Sprites)])).unwrap();
    assert!(
        report.assets.iter().any(|a| matches!(
            a.change,
            AssetChange::IdShifted {
                old_id: 4,
                new_id: 9,
                ..
            }
        )),
        "the sprite with its scaling grid shifts as one non-semantic pair: {report:#?}"
    );
    assert!(report.warnings.is_empty(), "{report:#?}");
}

// ---------------------------------------------------------------------------
// PR5: timeline reference alignment through the id map.
// ---------------------------------------------------------------------------

/// A synchronized renumbering (root placements, StartSound, RemoveObject and their targets all
/// moving together) must not report the frame timeline as modified — with `frames` the only
/// compared kind, so the fix cannot depend on any other asset kind being visible.
#[test]
fn synchronized_renumbering_keeps_the_frame_timeline_clean() {
    let old = swf(
        10,
        vec![
            binary(3, b"sound data"),
            binary(4, b"sprite data"),
            place2(1, 3),
            place2(2, 4),
            start_sound(3),
            remove_object(2, 4),
            Tag::new(code::SHOW_FRAME, vec![]),
        ],
    );
    let new = swf(
        10,
        vec![
            binary(13, b"sound data"),
            binary(14, b"sprite data"),
            place2(1, 13),
            place2(2, 14),
            start_sound(13),
            remove_object(2, 14),
            Tag::new(code::SHOW_FRAME, vec![]),
        ],
    );
    // frames only: the renumbered assets themselves are filtered out, but their pairing still
    // feeds the id map.
    let report = diff_swfs(&old, &new, &assets_only(&[DiffKind::Export(Kind::Frames)])).unwrap();
    assert!(
        !report.assets.iter().any(|a| a.kind == Kind::Frames),
        "a synchronized renumbering is not a timeline change: {report:#?}"
    );
    // With show_non_semantic the same run surfaces the renumbering as IdShifted pairs.
    let report = diff_swfs(
        &old,
        &new,
        &assets_only(&[
            DiffKind::Export(Kind::BinaryData),
            DiffKind::Export(Kind::Frames),
        ]),
    )
    .unwrap();
    assert!(
        report.assets.iter().any(|a| matches!(
            a.change,
            AssetChange::IdShifted {
                old_id: 3,
                new_id: 13,
                ..
            }
        )),
        "{report:#?}"
    );
    assert!(
        report.assets.iter().any(|a| matches!(
            a.change,
            AssetChange::IdShifted {
                old_id: 4,
                new_id: 14,
                ..
            }
        )),
        "{report:#?}"
    );
    assert!(
        !report.assets.iter().any(|a| a.kind == Kind::Frames),
        "{report:#?}"
    );
}

#[test]
fn added_assets_keep_export_and_symbol_class_names() {
    let old = swf(10, vec![]);
    let mut symbol = export_name(11, "assets.Linked");
    symbol.code = code::SYMBOL_CLASS;
    let new = swf(
        10,
        vec![
            binary(10, b"exported"),
            export_name(10, "assets.Exported"),
            binary(11, b"linked"),
            symbol,
        ],
    );
    let report = diff_swfs(&old, &new, &DiffOptions::default()).unwrap();
    let keys: Vec<_> = report
        .assets
        .iter()
        .map(|asset| asset.key.as_str())
        .collect();
    assert_eq!(keys, ["assets.Exported", "assets.Linked"], "{report:#?}");
    assert_eq!(report.bindings.len(), 2, "{report:#?}");
    assert!(report.bindings.iter().any(|b| {
        b.kind == BindingKind::ExportAsset
            && b.name == "assets.Exported"
            && matches!(b.change, BindingChange::Added { .. })
    }));
    assert!(report.bindings.iter().any(|b| {
        b.kind == BindingKind::SymbolClass
            && b.name == "assets.Linked"
            && matches!(b.change, BindingChange::Added { .. })
    }));
    assert_eq!(report.summary.added, 4);

    let asset_only = diff_swfs(
        &old,
        &new,
        &DiffOptions {
            kinds: [DiffKind::Export(Kind::BinaryData)].into(),
            ..Default::default()
        },
    )
    .unwrap();
    assert!(asset_only.bindings.is_empty(), "{asset_only:#?}");
    assert_eq!(asset_only.summary.added, 2);
}

#[test]
fn duplicate_asset_names_get_ordinals_in_baseline_order() {
    let old = swf(
        10,
        vec![
            binary(20, b"old first"),
            binary(10, b"old second"),
            export_name(20, "duplicate"),
            export_name(10, "duplicate"),
        ],
    );
    let new = swf(
        10,
        vec![
            binary(10, b"new second"),
            binary(20, b"new first"),
            binary(30, b"new third"),
            export_name(10, "duplicate"),
            export_name(20, "duplicate"),
            export_name(30, "duplicate"),
        ],
    );
    let report = diff_swfs(&old, &new, &DiffOptions::default()).unwrap();
    let keys: Vec<_> = report
        .assets
        .iter()
        .map(|asset| asset.key.as_str())
        .collect();
    assert_eq!(
        keys,
        ["duplicate", "duplicate #2", "duplicate #3"],
        "{report:#?}"
    );
    assert!(matches!(
        report.assets[1].change,
        AssetChange::Modified {
            old_id: Some(10),
            ..
        }
    ));
    assert!(matches!(
        report.assets[2].change,
        AssetChange::Added {
            new_id: Some(30),
            ..
        }
    ));

    let fewer = swf(
        10,
        vec![binary(20, b"old first"), export_name(20, "duplicate")],
    );
    let report = diff_swfs(&old, &fewer, &DiffOptions::default()).unwrap();
    assert_eq!(report.assets.len(), 1, "{report:#?}");
    assert_eq!(report.assets[0].key, "duplicate #2");
    assert!(matches!(
        report.assets[0].change,
        AssetChange::Removed {
            old_id: Some(10),
            ..
        }
    ));
}

#[test]
fn paired_order_cannot_alias_an_unpaired_character_id() {
    // The baseline definition is first, so its canonical order is 1. The new
    // frame deliberately uses an unrelated, unpaired definition with raw id 1.
    let old = swf(
        19,
        vec![
            binary(40, b"paired"),
            place2(1, 40),
            place3(2, "pkg.Class", 40),
            place4(3, "pkg.Class", 40, &amf3_str("payload")),
            remove_object(1, 40),
        ],
    );
    let new = swf(
        19,
        vec![
            binary(41, b"paired"),
            binary(1, b"unpaired"),
            place2(1, 1),
            place3(2, "pkg.Class", 1),
            place4(3, "pkg.Class", 1, &amf3_str("payload")),
            remove_object(1, 1),
        ],
    );
    let report = diff_swfs(&old, &new, &assets_only(&[DiffKind::Export(Kind::Frames)])).unwrap();
    assert_eq!(report.assets.len(), 1, "{report:#?}");
    assert_eq!(report.assets[0].key, "frames:root");
    assert!(matches!(
        &report.assets[0].change,
        AssetChange::Modified { old_hash, new_hash, .. } if old_hash != new_hash
    ));
}

fn placed_sprite(id: u16, depth: u16, child: u16) -> Tag {
    sprite(
        id,
        vec![
            place2(depth, child),
            Tag::new(code::SHOW_FRAME, vec![]),
            Tag::new(code::END, vec![]),
        ],
    )
}

#[test]
fn changed_sprite_is_reported_once() {
    let old = swf(10, vec![binary(7, b"child"), placed_sprite(5, 1, 7)]);
    let new = swf(10, vec![binary(7, b"child"), placed_sprite(5, 2, 7)]);
    let report = diff_swfs(&old, &new, &DiffOptions::default()).unwrap();
    assert_eq!(report.assets.len(), 1, "{report:#?}");
    assert_eq!(report.assets[0].key, "sprites:5");
    assert_eq!(report.summary.modified, 1);
}

fn named_sprite_swf(sprite_id: u16, child_id: u16, depth: u16) -> Swf {
    swf(
        10,
        vec![
            binary(child_id, b"child"),
            placed_sprite(sprite_id, depth, child_id),
            export_name(sprite_id, "assets.Sprite"),
            place2(1, sprite_id),
        ],
    )
}

#[test]
fn renumbered_sprite_and_child_keep_timelines_equal() {
    let old = named_sprite_swf(5, 7, 1);
    let new = named_sprite_swf(15, 17, 1);
    let opts = DiffOptions {
        kinds: [
            DiffKind::Export(Kind::Sprites),
            DiffKind::Export(Kind::Frames),
        ]
        .into(),
        ..Default::default()
    };
    let report = diff_swfs(&old, &new, &opts).unwrap();
    assert!(!report.has_differences(), "{report:#?}");
    assert_eq!(report.summary.non_semantic_suppressed, 1);
}

#[test]
fn edited_renumbered_sprite_keeps_its_symbol_name() {
    let old = named_sprite_swf(5, 7, 1);
    let new = named_sprite_swf(15, 17, 2);
    let opts = DiffOptions {
        filter: Some("assets.Sprite".into()),
        ..Default::default()
    };
    let report = diff_swfs(&old, &new, &opts).unwrap();
    assert_eq!(report.assets.len(), 1, "{report:#?}");
    assert_eq!(report.assets[0].key, "assets.Sprite");
    assert_eq!(report.summary.modified, 1);
    assert!(matches!(
        report.assets[0].change,
        AssetChange::Modified {
            old_id: Some(5),
            new_id: Some(15),
            ..
        }
    ));
    assert_eq!(report.summary.non_semantic_suppressed, 0);

    let same_ids = named_sprite_swf(5, 7, 2);
    let same_ids_report = diff_swfs(&old, &same_ids, &opts).unwrap();
    let AssetChange::Modified { new_hash, .. } = &report.assets[0].change else {
        unreachable!();
    };
    assert!(
        matches!(
            &same_ids_report.assets[0].change,
            AssetChange::Modified { new_hash: same_ids_sha256, .. } if new_hash == same_ids_sha256
        ),
        "the normalized hash of the edited timeline must ignore file ids"
    );
}

#[test]
fn companion_edits_and_id_shifts_are_mirror_symmetric() {
    let movie = |name, id, extra| {
        swf(
            10,
            vec![
                binary(7, b"font"),
                font_name(7, name),
                export_name(7, "face"),
                binary(id, b"fixed"),
                export_name(id, "shifted"),
                extra,
            ],
        )
    };
    let old = movie("Old Name", 20, binary(40, b"old only"));
    let new = movie("New Name", 21, binary(41, b"new only"));
    let opts = assets_only(&[DiffKind::Export(Kind::BinaryData)]);
    let forward = diff_swfs(&old, &new, &opts).unwrap();
    let reverse = diff_swfs(&new, &old, &opts).unwrap();
    assert!(forward.is_complete() && reverse.is_complete());
    assert_eq!(forward.summary, reverse.summary);
    assert_eq!(
        (
            forward.summary.added,
            forward.summary.removed,
            forward.summary.modified
        ),
        (1, 1, 2)
    );
    assert_eq!(forward.assets.len(), 4);
    assert_eq!(reverse.assets.len(), forward.assets.len());

    let change = |report, key| &asset(report, key).unwrap().change;
    for (a, b, key, id) in [
        (&forward, &reverse, "binaryData:41", 41),
        (&reverse, &forward, "binaryData:40", 40),
    ] {
        let AssetChange::Added {
            new_id,
            new_hash,
            new_bytes,
        } = change(a, key)
        else {
            panic!("expected added {key}: {a:#?}");
        };
        assert_eq!(*new_id, Some(id));
        assert_eq!(
            change(b, key),
            &AssetChange::Removed {
                old_id: *new_id,
                old_hash: new_hash.clone(),
                old_bytes: *new_bytes,
            }
        );
    }
    let AssetChange::Modified {
        old_id,
        new_id,
        old_hash,
        new_hash,
        old_bytes,
        new_bytes,
        details,
        text_hunks,
        image: _,
    } = change(&forward, "face")
    else {
        panic!("{forward:#?}");
    };
    assert_ne!(old_hash, new_hash);
    assert!(!details.is_empty());
    assert!(text_hunks.is_empty());
    assert_eq!(
        change(&reverse, "face"),
        &AssetChange::Modified {
            old_id: *new_id,
            new_id: *old_id,
            old_hash: new_hash.clone(),
            new_hash: old_hash.clone(),
            old_bytes: *new_bytes,
            new_bytes: *old_bytes,
            details: details
                .iter()
                .map(|detail| lumen::diff::FieldChange {
                    field: detail.field.clone(),
                    old: detail.new.clone(),
                    new: detail.old.clone(),
                })
                .collect(),
            text_hunks: Vec::new(),
            image: None,
        }
    );
    let AssetChange::IdShifted {
        old_id: 20,
        new_id: 21,
        hash,
    } = change(&forward, "shifted")
    else {
        panic!("{forward:#?}");
    };
    assert_eq!(
        change(&reverse, "shifted"),
        &AssetChange::IdShifted {
            old_id: 21,
            new_id: 20,
            hash: hash.clone()
        }
    );
}

fn symbol_class(entries: &[(u16, &str)]) -> Tag {
    let mut body = (entries.len() as u16).to_le_bytes().to_vec();
    for (id, name) in entries {
        body.extend(id.to_le_bytes());
        body.extend_from_slice(name.as_bytes());
        body.push(0);
    }
    Tag::new(code::SYMBOL_CLASS, body)
}

fn lossless_bitmap(id: u16) -> Tag {
    let mut body = id.to_le_bytes().to_vec();
    body.push(5); // 24/32-bit RGB
    body.extend(1u16.to_le_bytes());
    body.extend(1u16.to_le_bytes());
    // zlib compressed 4-byte pixel row [0, 0, 0, 0]
    body.extend([
        0x78, 0x9c, 0x63, 0x60, 0x60, 0x60, 0x00, 0x00, 0x00, 0x05, 0x00, 0x01,
    ]);
    Tag::new(code::DEFINE_BITS_LOSSLESS, body)
}

fn font2(id: u16, name: &str) -> Tag {
    let mut body = id.to_le_bytes().to_vec();
    body.push(0); // flags
    body.push(0); // language code
    body.push(name.len() as u8);
    body.extend_from_slice(name.as_bytes());
    body.extend(0u16.to_le_bytes()); // num_glyphs = 0
    Tag::new(code::DEFINE_FONT2, body)
}

fn solid_shape(id: u16) -> Tag {
    let mut w = lumen::io::Writer::new();
    w.u16(id);
    Rect {
        x_min: 0,
        x_max: 0,
        y_min: 0,
        y_max: 0,
    }
    .write(&mut w);
    w.u8(1); // FillStyleCount
    w.u8(0x00); // solid fill
    w.u8(0);
    w.u8(0);
    w.u8(0);
    w.u8(0); // LineStyleCount
    w.u8(0x10); // NumFillBits=1, NumLineBits=0
    w.u8(0x00); // EndShapeRecord
    Tag::new(code::DEFINE_SHAPE, w.data)
}

fn bitmap_shape(id: u16, bitmap_id: u16) -> Tag {
    let mut w = lumen::io::Writer::new();
    w.u16(id);
    Rect {
        x_min: 0,
        x_max: 0,
        y_min: 0,
        y_max: 0,
    }
    .write(&mut w);
    w.u8(1); // FillStyleCount
    w.u8(0x40); // repeating bitmap fill
    w.u16(bitmap_id);
    w.u8(0x00); // identity MATRIX
    w.u8(0); // LineStyleCount
    w.u8(0x10); // NumFillBits=1, NumLineBits=0
    w.u8(0x00); // EndShapeRecord
    Tag::new(code::DEFINE_SHAPE, w.data)
}

fn define_text(id: u16, font_id: u16) -> Tag {
    let mut w = lumen::io::Writer::new();
    w.u16(id);
    Rect {
        x_min: 0,
        x_max: 0,
        y_min: 0,
        y_max: 0,
    }
    .write(&mut w);
    w.u8(0x00); // identity MATRIX
    w.u8(0); // glyph_bits
    w.u8(0); // advance_bits
    w.u8(0x88); // TextRecordType=1 | HasFont=1
    w.u16(font_id);
    w.u16(240); // text_height
    w.u8(0); // glyph_count
    w.u8(0x00); // EndOfRecordsFlag
    Tag::new(code::DEFINE_TEXT, w.data)
}

fn define_button2(id: u16, char_id: u16) -> Tag {
    let mut w = lumen::io::Writer::new();
    w.u16(id);
    w.u8(0); // flags
    w.u16(0); // action_offset
    w.u8(0x01); // StateUp
    w.u16(char_id);
    w.u16(1); // place_depth
    w.u8(0x00); // identity MATRIX
    w.u8(0x00); // identity CXFORMWITHALPHA
    w.u8(0x00); // CharacterEndFlag
    Tag::new(code::DEFINE_BUTTON2, w.data)
}

#[test]
fn swf_meta_reports_file_attributes_script_limits_and_metadata() {
    let old = swf(
        10,
        vec![
            Tag::new(code::FILE_ATTRIBUTES, 0x08u32.to_le_bytes().to_vec()),
            Tag::new(code::SCRIPT_LIMITS, vec![100, 0, 15, 0]),
            Tag::new(code::METADATA, b"<rdf>old</rdf>\0".to_vec()),
        ],
    );
    let new = swf(
        10,
        vec![
            Tag::new(code::FILE_ATTRIBUTES, 0x09u32.to_le_bytes().to_vec()),
            Tag::new(code::SCRIPT_LIMITS, vec![200, 0, 30, 0]),
            Tag::new(code::METADATA, b"<rdf>new</rdf>\0".to_vec()),
        ],
    );
    let opts = DiffOptions {
        kinds: [DiffKind::Swf].into(),
        ..Default::default()
    };
    let report = diff_swfs(&old, &new, &opts).unwrap();
    assert!(!report.swf.is_empty(), "{report:#?}");
    assert!(
        report
            .swf
            .iter()
            .any(|f| f.field == "file_attributes.use_network"
                && f.old == "false"
                && f.new == "true"),
        "{report:#?}"
    );
    assert!(
        report
            .swf
            .iter()
            .any(|f| f.field == "script_limits.max_recursion_depth"
                && f.old == "100"
                && f.new == "200"),
        "{report:#?}"
    );
    assert!(
        report
            .swf
            .iter()
            .any(|f| f.field == "script_limits.script_timeout_seconds"
                && f.old == "15"
                && f.new == "30"),
        "{report:#?}"
    );
    assert!(
        report.swf.iter().any(|f| f.field == "metadata"
            && f.old == "<rdf>old</rdf>"
            && f.new == "<rdf>new</rdf>"),
        "{report:#?}"
    );
}

#[test]
fn bindings_report_document_class_and_multi_class_symbol_class_changes() {
    let old = swf(
        10,
        vec![
            binary(10, b"asset-a"),
            binary(11, b"asset-b"),
            symbol_class(&[(0, "OldMain"), (10, "assets.A"), (11, "assets.B")]),
        ],
    );
    let new = swf(
        10,
        vec![
            binary(10, b"asset-a"),
            binary(12, b"asset-b"),
            binary(13, b"asset-c"),
            symbol_class(&[
                (0, "NewMain"),
                (10, "assets.A"),
                (12, "assets.B"),
                (13, "assets.C"),
            ]),
        ],
    );
    let opts = DiffOptions {
        kinds: [DiffKind::Bindings].into(),
        ..Default::default()
    };
    let report = diff_swfs(&old, &new, &opts).unwrap();
    assert!(
        report.bindings.iter().any(|b| {
            b.kind == BindingKind::DocumentClass
                && b.name == "OldMain"
                && matches!(b.change, BindingChange::Removed { .. })
        }),
        "{report:#?}"
    );
    assert!(
        report.bindings.iter().any(|b| {
            b.kind == BindingKind::DocumentClass
                && b.name == "NewMain"
                && matches!(b.change, BindingChange::Added { .. })
        }),
        "{report:#?}"
    );
    assert!(
        !report.bindings.iter().any(|b| b.name == "assets.A"),
        "{report:#?}"
    );
    // assets.B moved from id 11 to id 12 together with binary(11)->binary(12), so IdMap suppresses it.
    assert!(
        !report.bindings.iter().any(|b| b.name == "assets.B"),
        "{report:#?}"
    );
    assert!(
        report.bindings.iter().any(|b| {
            b.kind == BindingKind::SymbolClass
                && b.name == "assets.C"
                && matches!(b.change, BindingChange::Added { .. })
        }),
        "{report:#?}"
    );

    // Reassigning an existing SymbolClass name to a different asset reports BindingChange::Modified.
    let reassigned = swf(
        10,
        vec![
            binary(10, b"asset-a"),
            binary(11, b"asset-b"),
            symbol_class(&[(0, "OldMain"), (10, "assets.A"), (10, "assets.B")]),
        ],
    );
    let mod_report = diff_swfs(&old, &reassigned, &opts).unwrap();
    assert!(
        mod_report.bindings.iter().any(|b| {
            b.kind == BindingKind::SymbolClass
                && b.name == "assets.B"
                && matches!(b.change, BindingChange::Modified { .. })
        }),
        "{mod_report:#?}"
    );
}

#[test]
fn composite_asset_child_id_shifts_are_suppressed_by_id_map() {
    let old = swf(
        10,
        vec![
            lossless_bitmap(10),
            font2(20, "TestFont"),
            solid_shape(30),
            bitmap_shape(101, 10),
            define_text(102, 20),
            define_button2(103, 30),
        ],
    );
    let new = swf(
        10,
        vec![
            lossless_bitmap(110),
            font2(120, "TestFont"),
            solid_shape(130),
            bitmap_shape(101, 110),
            define_text(102, 120),
            define_button2(103, 130),
        ],
    );
    let report = diff_swfs(&old, &new, &DiffOptions::default()).unwrap();
    assert!(
        !report.has_differences(),
        "child id shifts inside DefineShape/DefineText/DefineButton2 must be suppressed: {report:#?}"
    );
    assert_eq!(report.summary.non_semantic_suppressed, 3, "{report:#?}");
}

#[test]
fn free_character_and_sound_stream_head_diff_cleanly() {
    let old_fc = swf(
        10,
        vec![
            binary(1, b"a"),
            binary(2, b"b"),
            Tag::new(code::FREE_CHARACTER, 1u16.to_le_bytes().to_vec()),
        ],
    );
    let new_fc = swf(
        10,
        vec![
            binary(1, b"a"),
            binary(2, b"b"),
            Tag::new(code::FREE_CHARACTER, 2u16.to_le_bytes().to_vec()),
        ],
    );
    let fc_report = diff_swfs(&old_fc, &new_fc, &DiffOptions::default()).unwrap();
    assert_eq!(fc_report.assets.len(), 1, "{fc_report:#?}");
    assert_eq!(fc_report.assets[0].key, "frames:root");
    assert_eq!(fc_report.summary.modified, 1);

    let old_sh = swf(
        10,
        vec![Tag::new(code::SOUND_STREAM_HEAD, vec![0, 0, 0, 0, 0, 0])],
    );
    let new_sh = swf(
        10,
        vec![Tag::new(code::SOUND_STREAM_HEAD, vec![0, 1, 0, 0, 0, 0])],
    );
    let sh_report = diff_swfs(&old_sh, &new_sh, &DiffOptions::default()).unwrap();
    assert_eq!(
        sh_report.assets.len(),
        1,
        "SoundStreamHead must not be double-reported: {sh_report:#?}"
    );
    assert_eq!(sh_report.summary.modified, 1, "{sh_report:#?}");
}

// ---------------------------------------------------------------------------
// Stage-3 fixpoint, unpaired reference domains, and same-id removal/addition gates.
// ---------------------------------------------------------------------------

fn nested_sprite(id: u16, child: u16) -> Tag {
    // A sprite whose timeline places another sprite (depth 1) and shows one frame.
    sprite(
        id,
        vec![place2(1, child), Tag::new(code::SHOW_FRAME, vec![])],
    )
}

#[test]
fn nested_unnamed_sprite_chains_pair_without_false_changes() {
    // Three sprite levels, all unnamed and all renumbered in lockstep: pairing the outer
    // levels depends on the canonical ids of the inner levels, so this needs the stage-3
    // fixpoint to stay clean. Frames-only comparison: nothing else may influence the result.
    let layer = |outer: u16, mid: u16, leaf: u16| {
        swf(
            10,
            vec![
                binary(leaf, b"leaf"),
                nested_sprite(mid, leaf),
                nested_sprite(outer, mid),
                place2(1, outer),
                Tag::new(code::SHOW_FRAME, vec![]),
            ],
        )
    };
    let old = layer(100, 20, 2);
    let new = layer(300, 200, 30);
    let report = diff_swfs(
        &old,
        &new,
        &DiffOptions {
            kinds: [
                DiffKind::Export(Kind::Frames),
                DiffKind::Export(Kind::Sprites),
            ]
            .into(),
            ..Default::default()
        },
    )
    .unwrap();
    assert!(
        !report.has_differences(),
        "a synchronized renumbering of a nested sprite chain is silent by default: {report:#?}"
    );
    // With show_non_semantic the renumbering surfaces as IdShifted entries only.
    let opts = assets_only(&[
        DiffKind::Export(Kind::Frames),
        DiffKind::Export(Kind::Sprites),
    ]);
    let report = diff_swfs(&old, &new, &opts).unwrap();
    assert!(
        report
            .assets
            .iter()
            .all(|a| matches!(a.change, AssetChange::IdShifted { .. })),
        "only non-semantic shifts, no real changes: {report:#?}"
    );
    assert_eq!(report.assets.len(), 2, "{report:#?}");
    assert!(
        !report.assets.iter().any(|a| a.kind == Kind::Frames),
        "{report:#?}"
    );

    // Editing the leaf payload while keeping its export name stable: the leaf pairs across
    // the id move, exactly one Modified on the leaf, every enclosing sprite timeline clean.
    let edited = |leaf_id: u16, leaf_bytes: &[u8]| {
        let mut tags = vec![
            binary(leaf_id, leaf_bytes),
            nested_sprite(200, leaf_id),
            nested_sprite(300, 200),
            place2(1, 300),
            Tag::new(code::SHOW_FRAME, vec![]),
        ];
        tags.push(export_name(leaf_id, "leaf"));
        swf(10, tags)
    };
    let mut base_tags = vec![
        binary(2, b"leaf"),
        nested_sprite(20, 2),
        nested_sprite(100, 20),
        place2(1, 100),
        Tag::new(code::SHOW_FRAME, vec![]),
    ];
    base_tags.push(export_name(2, "leaf"));
    let old = swf(10, base_tags);
    let new = edited(30, b"edited leaf");
    // Without non-semantic detail the renumbered enclosing sprites are suppressed and the only
    // visible asset change is the edited leaf; the nested timelines stay clean.
    let plain = DiffOptions {
        kinds: [
            DiffKind::Export(Kind::Frames),
            DiffKind::Export(Kind::Sprites),
            DiffKind::Export(Kind::BinaryData),
        ]
        .into(),
        ..Default::default()
    };
    let report = diff_swfs(&old, &new, &plain).unwrap();
    let changed: Vec<_> = report
        .assets
        .iter()
        .filter(|a| a.kind != Kind::Frames)
        .map(|a| (a.kind, a.key.as_str()))
        .collect();
    assert_eq!(changed, [(Kind::BinaryData, "leaf")], "{report:#?}");
    assert!(
        !report.assets.iter().any(|a| a.kind == Kind::Frames),
        "the nested timelines must stay clean: {report:#?}"
    );
    // With non-semantic detail the sprites surface as IdShifted only — never as Modified.
    let opts = assets_only(&[
        DiffKind::Export(Kind::Frames),
        DiffKind::Export(Kind::Sprites),
        DiffKind::Export(Kind::BinaryData),
    ]);
    let report = diff_swfs(&old, &new, &opts).unwrap();
    for sprite in report.assets.iter().filter(|a| a.kind == Kind::Sprites) {
        assert!(
            matches!(sprite.change, AssetChange::IdShifted { .. }),
            "a renumbered sprite with an unchanged timeline is non-semantic: {report:#?}"
        );
    }
}

fn button_sound(button: u16, children: [u16; 4]) -> Tag {
    let mut body = button.to_le_bytes().to_vec();
    for id in children {
        body.extend(id.to_le_bytes());
        if id != 0 {
            body.push(0); // SoundInfo without optional fields
        }
    }
    Tag::new(code::DEFINE_BUTTON_SOUND, body)
}

fn one_sample_sound(id: u16, sample: i16) -> Tag {
    let mut body = id.to_le_bytes().to_vec();
    body.push(0x32); // little-endian, 16-bit mono PCM
    body.extend(1u32.to_le_bytes());
    body.extend(sample.to_le_bytes());
    Tag::new(code::DEFINE_SOUND, body)
}

#[test]
fn same_id_removal_and_addition_changes_every_composite_reference() {
    let movie = |replaced: bool| {
        let side = if replaced { "new" } else { "old" };
        let mut bitmap = lossless_bitmap(40);
        if replaced {
            bitmap.code = code::DEFINE_BITS_LOSSLESS2;
        }
        let child = if replaced {
            bitmap_shape(41, 40)
        } else {
            solid_shape(41)
        };
        let mut tags = vec![
            bitmap,
            child,
            font2(42, side),
            one_sample_sound(43, if replaced { 512 } else { 256 }),
            solid_shape(50),
            bitmap_shape(10, 40),
            define_button2(20, 41),
            define_text(21, 42),
            define_button2(30, 50),
            button_sound(30, [43, 0, 0, 0]),
            export_name(10, "parent.shape"),
            export_name(20, "parent.button"),
            export_name(21, "parent.text"),
            export_name(30, "parent.noise"),
        ];
        for (id, kind) in [(40, "bitmap"), (41, "shape"), (42, "font"), (43, "sound")] {
            tags.push(export_name(id, &format!("{side}.{kind}")));
        }
        swf(10, tags)
    };
    let old = movie(false);
    let new = movie(true);
    let report = diff_swfs(&old, &new, &DiffOptions::default()).unwrap();
    for key in [
        "parent.shape",
        "parent.button",
        "parent.text",
        "parent.noise",
    ] {
        let changes: Vec<_> = report.assets.iter().filter(|a| a.key == key).collect();
        assert_eq!(changes.len(), 1, "{key}: {report:#?}");
        assert!(
            matches!(changes[0].change, AssetChange::Modified { .. }),
            "{key}: {report:#?}"
        );
    }
    for kind in ["bitmap", "shape", "font", "sound"] {
        assert!(
            matches!(
                asset(&report, &format!("old.{kind}")).map(|a| &a.change),
                Some(AssetChange::Removed { .. })
            ),
            "{report:#?}"
        );
        assert!(
            matches!(
                asset(&report, &format!("new.{kind}")).map(|a| &a.change),
                Some(AssetChange::Added { .. })
            ),
            "{report:#?}"
        );
    }
}

#[test]
fn define_button_sound_follows_renumbered_sound_and_stays_a_non_semantic_shift() {
    let make = |b: u16, s1: u16, s2: u16, sh: u16| {
        swf(
            10,
            vec![
                solid_shape(sh),
                one_sample_sound(s1, 100),
                one_sample_sound(s2, 200),
                define_button2(b, sh),
                button_sound(b, [s1, 0, 0, 0]),
                button_sound(b, [s2, 0, 0, 0]),
                export_name(b, "noisy"),
            ],
        )
    };
    let old = make(5, 6, 7, 8);
    let new = make(15, 17, 16, 18);
    let opts = assets_only(&[
        DiffKind::Export(Kind::Buttons),
        DiffKind::Export(Kind::Sounds),
    ]);
    let report = diff_swfs(&old, &new, &opts).unwrap();
    assert!(report.warnings.is_empty(), "{report:#?}");
    let noisy = asset(&report, "noisy").expect("button paired by export name");
    assert!(
        matches!(
            noisy.change,
            AssetChange::IdShifted {
                old_id: 5,
                new_id: 15,
                ..
            }
        ),
        "{report:#?}"
    );
    assert_eq!(report.assets.len(), 3, "{report:#?}");
    assert!(
        report
            .assets
            .iter()
            .all(|a| matches!(a.change, AssetChange::IdShifted { .. })),
        "{report:#?}"
    );
    let plain = DiffOptions {
        show_non_semantic: false,
        ..opts
    };
    let report = diff_swfs(&old, &new, &plain).unwrap();
    assert!(report.assets.is_empty(), "{report:#?}");
    assert_eq!(report.summary.non_semantic_suppressed, 3, "{report:#?}");
}

#[test]
fn self_comparison_of_composite_and_dangling_references_reports_nothing() {
    // Every reference domain must be self-consistent: paired children, unpaired-on-both-sides
    // dangling ids, and companion slot streams all hash equal when a movie is diffed against
    // itself. Any domain asymmetry would show up as a phantom Modified here.
    let dangling_place = || {
        let mut body = vec![0x02];
        body.extend(9u16.to_le_bytes()); // depth
        body.extend(77u16.to_le_bytes()); // character id with no definition anywhere
        Tag::new(code::PLACE_OBJECT2, body)
    };
    let movie = |shape_child: u16, text_font: u16| {
        let mut tags = vec![
            solid_shape(shape_child),
            lossless_bitmap(31),
            font2(20, "F"),
            define_text(12, text_font),
            define_button2(11, shape_child),
            bitmap_shape(10, 31),
            dangling_place(),
            Tag::new(code::SHOW_FRAME, vec![]),
        ];
        tags.push(export_name(10, "shape"));
        tags.push(export_name(11, "button"));
        tags.push(export_name(12, "text"));
        swf(10, tags)
    };
    let x = movie(30, 20);
    for opts in [
        DiffOptions::default(),
        DiffOptions {
            show_non_semantic: true,
            ..Default::default()
        },
    ] {
        let report = diff_swfs(&x, &x, &opts).unwrap();
        assert!(
            !report.has_differences(),
            "self-comparison with dangling and composite references must be silent: {report:#?}"
        );
        assert_eq!(report.summary.non_semantic_suppressed, 0, "{report:#?}");
        assert!(report.warnings.is_empty(), "{report:#?}");
    }
}

#[test]
fn dangling_reference_disambiguation_never_breaks_the_timeline_gate() {
    // The same raw id is dangling on one side and a live paired asset on the other: the
    // frames timeline must report exactly one Modified (its reference genuinely moved from a
    // deleted character to a live one) — and when both sides are dangling on the same id, the
    // timelines must stay equal.
    let dangling = |id: u16| {
        let mut body = vec![0x02];
        body.extend(1u16.to_le_bytes());
        body.extend(id.to_le_bytes());
        Tag::new(code::PLACE_OBJECT2, body)
    };
    let old = swf(10, vec![binary(2, b"live"), dangling(9)]);
    let both_dangling = swf(10, vec![binary(2, b"live"), dangling(9)]);
    let opts = assets_only(&[DiffKind::Export(Kind::Frames)]);
    let report = diff_swfs(&old, &both_dangling, &opts).unwrap();
    assert!(
        !report.assets.iter().any(|a| a.kind == Kind::Frames),
        "identical dangling references on both sides are not a timeline change: {report:#?}"
    );

    // New side defines the previously dangling id 9: the timeline now differs.
    let new = swf(
        10,
        vec![binary(2, b"live"), binary(9, b"appeared"), dangling(9)],
    );
    let report = diff_swfs(&old, &new, &opts).unwrap();
    let frames: Vec<_> = report
        .assets
        .iter()
        .filter(|a| a.kind == Kind::Frames)
        .map(|a| &a.change)
        .collect();
    assert_eq!(frames.len(), 1, "{report:#?}");
    assert!(
        matches!(frames[0], AssetChange::Modified { .. }),
        "a dangling reference becoming a live one is a real timeline change: {report:#?}"
    );
}

// ---------------------------------------------------------------------------
// P1-5: an anonymous asset that gains a symbol/export name keeps its identity.
// ---------------------------------------------------------------------------

/// Parent sprite `5` places a child sprite whose character id is `child_id`, and the child
/// places the leaf binary `3`. `named` adds the `SymbolClass` and `ExportAssets` entries that
/// give the child a key on one side only; the child's bytes never change.
fn rekey_fixture(child_id: u16, named: bool) -> Swf {
    let child = sprite(
        child_id,
        vec![
            place2(1, 3),
            Tag::new(code::SHOW_FRAME, vec![]),
            Tag::new(code::END, vec![]),
        ],
    );
    let mut tags = vec![binary(3, b"leaf"), child, placed_sprite(5, 1, child_id)];
    if named {
        let mut symbol = export_name(child_id, "assets.Child");
        symbol.code = code::SYMBOL_CLASS;
        tags.push(symbol);
        tags.push(export_name(child_id, "assets.Child"));
    }
    swf(10, tags)
}

/// The real regression: an asset that is anonymous on the old side and carries a symbol name
/// on the new side, with identical bytes and an identical character id, used to be reported as
/// a `Removed` + `Added` pair. Because the two halves then never shared a `CanonicalId`, every
/// parent sprite that referenced the asset hashed differently per side and surfaced as a false
/// `Modified` timeline. One `Renamed` must replace the pair, and `sprites:5` must vanish.
#[test]
fn anonymous_sprite_that_gains_a_symbol_name_is_one_rename() {
    let old = rekey_fixture(7, false);
    let new = rekey_fixture(7, true);
    let opts = assets_only(&[DiffKind::Export(Kind::Sprites)]);
    let report = diff_swfs(&old, &new, &opts).unwrap();
    assert!(report.warnings.is_empty(), "{report:#?}");
    assert_eq!(
        report.assets.len(),
        1,
        "the parent timeline must not turn into a second entry: {report:#?}"
    );
    assert!(
        asset(&report, "sprites:5").is_none(),
        "a parent of a renamed child must not be reported as Modified: {report:#?}"
    );
    assert_eq!(report.assets[0].kind, Kind::Sprites);
    let AssetChange::Renamed {
        old_key,
        new_key,
        old_id,
        new_id,
        hash,
        bytes,
    } = &report.assets[0].change
    else {
        unreachable!("expected exactly one rename: {report:#?}");
    };
    assert_eq!(old_key.as_str(), "sprites:7");
    assert_eq!(new_key.as_str(), "assets.Child");
    assert_eq!((*old_id, *new_id), (Some(7), Some(7)));
    assert_eq!(
        hash.len(),
        64,
        "the full blake3 digest is kept on the entry: {hash}"
    );
    assert!(hash.chars().all(|c| c.is_ascii_hexdigit()), "{hash}");
    assert!(*bytes > 0);
    assert_eq!(
        (
            report.summary.renamed,
            report.summary.added,
            report.summary.removed,
            report.summary.modified
        ),
        (1, 0, 0, 0),
        "{report:#?}"
    );

    // Symmetry: the reverse run reports the same single rename with the keys swapped.
    let reverse = diff_swfs(&new, &old, &opts).unwrap();
    assert_eq!(reverse.summary, report.summary, "{reverse:#?}");
    assert_eq!(reverse.assets.len(), 1, "{reverse:#?}");
    assert!(asset(&reverse, "sprites:5").is_none(), "{reverse:#?}");
    let AssetChange::Renamed {
        old_key: rev_old,
        new_key: rev_new,
        old_id: rev_old_id,
        new_id: rev_new_id,
        hash: rev_hash,
        bytes: rev_bytes,
    } = &reverse.assets[0].change
    else {
        unreachable!("expected exactly one rename: {reverse:#?}");
    };
    assert_eq!(
        (rev_old.as_str(), rev_new.as_str()),
        ("assets.Child", "sprites:7")
    );
    assert_eq!((*rev_old_id, *rev_new_id), (Some(7), Some(7)));
    assert_eq!(
        (rev_hash, rev_bytes),
        (hash, bytes),
        "the payload is identical both ways"
    );
}

/// A rename that also moved the character id keeps the same shape, and the rendered line spells
/// both ids out (`id 7 -> 70`) while a same-id rename keeps the single `id 7`.
#[test]
fn renamed_sprite_that_also_moved_its_id_stays_one_rename() {
    let old = rekey_fixture(7, false);
    let new = rekey_fixture(70, true);
    let opts = assets_only(&[DiffKind::Export(Kind::Sprites)]);
    let report = diff_swfs(&old, &new, &opts).unwrap();
    assert_eq!(report.assets.len(), 1, "{report:#?}");
    assert!(
        asset(&report, "sprites:5").is_none(),
        "the parent timeline follows the renumbered child: {report:#?}"
    );
    let AssetChange::Renamed {
        old_key,
        new_key,
        old_id,
        new_id,
        ..
    } = &report.assets[0].change
    else {
        unreachable!("expected exactly one rename: {report:#?}");
    };
    assert_eq!(old_key.as_str(), "sprites:7");
    assert_eq!(new_key.as_str(), "assets.Child");
    assert_eq!((*old_id, *new_id), (Some(7), Some(70)));
    assert_eq!(
        (
            report.summary.renamed,
            report.summary.added,
            report.summary.removed
        ),
        (1, 0, 0),
        "{report:#?}"
    );

    let reverse = diff_swfs(&new, &old, &opts).unwrap();
    assert_eq!(reverse.summary, report.summary, "{reverse:#?}");
    assert_eq!(reverse.assets.len(), 1, "{reverse:#?}");
    let AssetChange::Renamed {
        old_key: rev_old,
        new_key: rev_new,
        old_id: rev_old_id,
        new_id: rev_new_id,
        ..
    } = &reverse.assets[0].change
    else {
        unreachable!("expected exactly one rename: {reverse:#?}");
    };
    assert_eq!(
        (rev_old.as_str(), rev_new.as_str()),
        ("assets.Child", "sprites:7")
    );
    assert_eq!((*rev_old_id, *rev_new_id), (Some(70), Some(7)));

    let mut buf: Vec<u8> = Vec::new();
    write_unified(&report, &mut buf, &RenderOptions::default()).unwrap();
    let text = String::from_utf8(buf).unwrap();
    let line = text
        .lines()
        .find(|line| line.starts_with("> sprites "))
        .unwrap_or_else(|| panic!("the rename needs one arrow line: {text}"));
    assert!(line.ends_with(" id 7 -> 70)"), "{line}");
}

/// Two byte-identical binaries on the old side share one payload: id `1` carries symbol
/// `assets.OldName`, id `2` is anonymous. The new side has a single copy of the payload under
/// `assets.NewName`. The anonymous old asset is the one that gained a name, so it pairs with the
/// new named copy (a `Renamed`); the differently named old asset stays a separate
/// `Removed`. The old bucket head is the *named* leftover, and the old blind queue consumed it
/// against the new named one first (`rekeyable == false`), hiding the anonymous rename pairing
/// that sorted behind it.
#[test]
fn a_named_bucket_head_does_not_swallow_the_anonymous_rename() {
    let old = swf(
        10,
        vec![
            binary(1, b"shared"),
            binary(2, b"shared"),
            export_name(1, "assets.OldName"),
        ],
    );
    let new = swf(
        10,
        vec![binary(5, b"shared"), export_name(5, "assets.NewName")],
    );
    let opts = assets_only(&[DiffKind::Export(Kind::BinaryData)]);
    let report = diff_swfs(&old, &new, &opts).unwrap();
    assert!(report.warnings.is_empty(), "{report:#?}");

    // The anonymous old asset pairs with the new named copy: one rename, one removal.
    assert_eq!(
        (
            report.summary.renamed,
            report.summary.removed,
            report.summary.added,
            report.summary.modified
        ),
        (1, 1, 0, 0),
        "{report:#?}"
    );
    let renamed = report
        .assets
        .iter()
        .find(|asset| matches!(asset.change, AssetChange::Renamed { .. }))
        .unwrap_or_else(|| {
            panic!("the anonymous asset must rename into the new name: {report:#?}")
        });
    let AssetChange::Renamed {
        old_key,
        new_key,
        old_id,
        new_id,
        hash,
        ..
    } = &renamed.change
    else {
        unreachable!()
    };
    assert_eq!(old_key.as_str(), "binaryData:2");
    assert_eq!(new_key.as_str(), "assets.NewName");
    assert_eq!((*old_id, *new_id), (Some(2), Some(5)));
    assert_eq!(renamed.key, "assets.NewName");
    assert_eq!(
        hash.len(),
        64,
        "the full blake3 digest is kept on the entry: {hash}"
    );

    // The differently named old asset cannot pair with the new name: it stays removed.
    let removed = asset(&report, "assets.OldName")
        .unwrap_or_else(|| panic!("the differently named asset must stay removed: {report:#?}"));
    assert!(
        matches!(
            removed.change,
            AssetChange::Removed {
                old_id: Some(1),
                ..
            }
        ),
        "{report:#?}"
    );

    // Mirror: the reverse run pairs the same two payloads the other way and only flips which
    // side of the summary carries the leftover.
    let reverse = diff_swfs(&new, &old, &opts).unwrap();
    assert_eq!(
        (
            reverse.summary.renamed,
            reverse.summary.removed,
            reverse.summary.added,
            reverse.summary.modified
        ),
        (1, 0, 1, 0),
        "{reverse:#?}"
    );
    let reverse_renamed = reverse
        .assets
        .iter()
        .find(|asset| matches!(asset.change, AssetChange::Renamed { .. }))
        .unwrap_or_else(|| panic!("the rename must mirror: {reverse:#?}"));
    let AssetChange::Renamed {
        old_key: rev_old,
        new_key: rev_new,
        old_id: rev_old_id,
        new_id: rev_new_id,
        ..
    } = &reverse_renamed.change
    else {
        unreachable!()
    };
    assert_eq!(
        (rev_old.as_str(), rev_new.as_str()),
        ("assets.NewName", "binaryData:2")
    );
    assert_eq!((*rev_old_id, *rev_new_id), (Some(5), Some(2)));
    let reverse_added = asset(&reverse, "assets.OldName")
        .unwrap_or_else(|| panic!("the differently named asset must stay added: {reverse:#?}"));
    assert!(
        matches!(
            reverse_added.change,
            AssetChange::Added {
                new_id: Some(1),
                ..
            }
        ),
        "{reverse:#?}"
    );
}

/// The rename gets its own semantic-summary group (`renamed sprites (1)`) and renders as a
/// single `>` line with both keys, the shared digest, and no escape sequence when color is off.
#[test]
fn renamed_assets_get_their_own_summary_group_and_one_arrow_line() {
    let old = rekey_fixture(7, false);
    let new = rekey_fixture(7, true);
    let report = diff_swfs(&old, &new, &DiffOptions::default()).unwrap();

    let group = report
        .semantic_summary(0)
        .groups
        .into_iter()
        .find(|group| group.label == "renamed sprites")
        .unwrap_or_else(|| panic!("the rename needs its own group: {report:#?}"));
    assert_eq!(group.total, 1);
    assert_eq!(group.entries, ["assets.Child"]);

    let AssetChange::Renamed { hash, bytes, .. } = &report.assets[0].change else {
        unreachable!("expected exactly one rename: {report:#?}");
    };
    let expected = format!(
        "> sprites sprites:7 -> assets.Child ({bytes} bytes, blake3 {}, id 7)",
        &hash[..12]
    );

    let mut buf: Vec<u8> = Vec::new();
    write_unified(&report, &mut buf, &RenderOptions::default()).unwrap();
    let text = String::from_utf8(buf.clone()).unwrap();
    assert!(
        !text.contains('\u{1b}'),
        "plain output must stay escape free: {text}"
    );
    assert!(text.contains("\n[assets]\n"), "{text}");
    assert_eq!(
        text.lines().find(|line| line.starts_with("> sprites ")),
        Some(expected.as_str()),
        "{text}"
    );

    // The output is plain text on every path: rendering again changes nothing.
    let mut again: Vec<u8> = Vec::new();
    write_unified(&report, &mut again, &RenderOptions::default()).unwrap();
    assert_eq!(again, buf);
}

// ---------------------------------------------------------------------------
// Sprite dependency-graph pairing: deep DAG chains in one pass, reference
// cycles with bounded oscillation-safe fixpoint rounds.
// ---------------------------------------------------------------------------

/// A deep chain of `depth` sprites: sprite i places sprite i-1, the outermost is placed on
/// the root timeline. All ids renumbered in lockstep must pair silently.
fn deep_sprite_chain(depth: u16, base: u16) -> Swf {
    let mut tags = Vec::new();
    for level in 0..depth {
        let id = base + level;
        let mut inner = Vec::new();
        if level > 0 {
            inner.push(place2(1, base + level - 1));
        }
        inner.push(Tag::new(code::SHOW_FRAME, vec![]));
        inner.push(Tag::new(code::END, vec![]));
        tags.push(sprite(id, inner));
    }
    tags.push(place2(1, base + depth - 1));
    tags.push(Tag::new(code::SHOW_FRAME, vec![]));
    tags.push(Tag::new(code::END, vec![]));
    swf(10, tags)
}

#[test]
fn deep_sprite_chain_renumbering_stays_silent_and_mirror_symmetric() {
    // 40 nested levels, every id shifted by the same delta: the reverse topological pass
    // pairs the leaf first, so each parent's digest is settled before its own pairing.
    let depth = 40;
    let old = deep_sprite_chain(depth, 100);
    let new = deep_sprite_chain(depth, 300);
    let opts = DiffOptions {
        kinds: [
            DiffKind::Export(Kind::Sprites),
            DiffKind::Export(Kind::Frames),
        ]
        .into(),
        ..Default::default()
    };
    let forward = diff_swfs(&old, &new, &opts).unwrap();
    let reverse = diff_swfs(&new, &old, &opts).unwrap();
    assert!(
        !forward.has_differences(),
        "a synchronized renumbering of a 40-deep chain is silent: {forward:#?}"
    );
    assert!(
        !reverse.has_differences(),
        "the mirror run is silent too: {reverse:#?}"
    );

    // Renumbering only the innermost leaf: the change must propagate as exactly one Edited
    // leaf plus nothing on the enclosing timelines (they pair by reference equality).
    let mut edited_tags = vec![binary(3, b"leaf")];
    for level in 0..depth {
        let id = 100 + level;
        let mut inner = Vec::new();
        if level > 0 {
            inner.push(place2(1, 100 + level - 1));
        }
        if level == 0 {
            inner.push(place2(2, 3));
        }
        inner.push(Tag::new(code::SHOW_FRAME, vec![]));
        inner.push(Tag::new(code::END, vec![]));
        tags_edited_push(&mut edited_tags, id, inner);
    }
    edited_tags.push(place2(1, 100 + depth - 1));
    edited_tags.push(Tag::new(code::SHOW_FRAME, vec![]));
    edited_tags.push(Tag::new(code::END, vec![]));
    let edited = swf(10, edited_tags);
    let plain = swf(10, {
        let mut tags = vec![binary(3, b"leaf")];
        for level in 0..depth {
            let id = 100 + level;
            let mut inner = Vec::new();
            if level > 0 {
                inner.push(place2(1, 100 + level - 1));
            }
            inner.push(Tag::new(code::SHOW_FRAME, vec![]));
            inner.push(Tag::new(code::END, vec![]));
            tags.push(sprite(id, inner));
        }
        tags.push(place2(1, 100 + depth - 1));
        tags.push(Tag::new(code::SHOW_FRAME, vec![]));
        tags.push(Tag::new(code::END, vec![]));
        tags
    });
    let report = diff_swfs(&plain, &edited, &opts).unwrap();
    let changed: Vec<_> = report
        .assets
        .iter()
        .filter(|a| a.kind == Kind::Sprites)
        .map(|a| a.change.clone())
        .collect();
    assert_eq!(
        changed.len(),
        1,
        "only the edited leaf sprite changes: {report:#?}"
    );
}

fn tags_edited_push(tags: &mut Vec<Tag>, id: u16, inner: Vec<Tag>) {
    tags.push(sprite(id, inner));
}

/// Two NAMED sprites that place each other (a reference cycle): their digests depend on
/// their own pairing, so the cyclic component's bounded fixpoint must settle. A lockstep
/// renumbering stays silent, and the mirror run reports the identical (empty) set.
#[test]
fn cyclic_sprite_pair_renumbers_silently_within_the_bounded_budget() {
    let cycle = |a: u16, b: u16| {
        // sprite a places b, sprite b places a; both carry export names so they pair as
        // named buckets.
        swf(
            10,
            vec![
                placed_sprite(a, 1, b),
                placed_sprite(b, 1, a),
                place2(1, a),
                export_name(a, "cycle.A"),
                export_name(b, "cycle.B"),
                Tag::new(code::SHOW_FRAME, vec![]),
                Tag::new(code::END, vec![]),
            ],
        )
    };
    let old = cycle(10, 11);
    let new = cycle(20, 21);
    let opts = DiffOptions {
        kinds: [
            DiffKind::Export(Kind::Sprites),
            DiffKind::Export(Kind::Frames),
        ]
        .into(),
        ..Default::default()
    };
    let forward = diff_swfs(&old, &new, &opts).unwrap();
    let reverse = diff_swfs(&new, &old, &opts).unwrap();
    assert!(
        !forward.has_differences(),
        "a synchronized renumbering of a named sprite cycle is silent: {forward:#?}"
    );
    assert!(
        !reverse.has_differences(),
        "the mirror run over a named sprite cycle is silent too: {reverse:#?}"
    );

    // Editing one member's timeline payload breaks the symmetry: exactly one Modified on the
    // sprite, none on its cycle partner.
    let edited = swf(
        10,
        vec![
            placed_sprite(20, 1, 21),
            sprite(
                21,
                vec![
                    place2(1, 20),
                    place2(2, 21),
                    Tag::new(code::SHOW_FRAME, vec![]),
                    Tag::new(code::END, vec![]),
                ],
            ),
            place2(1, 20),
            export_name(20, "cycle.A"),
            export_name(21, "cycle.B"),
            Tag::new(code::SHOW_FRAME, vec![]),
            Tag::new(code::END, vec![]),
        ],
    );
    let report = diff_swfs(&cycle(10, 11), &edited, &opts).unwrap();
    assert_eq!(report.summary.modified, 1, "{report:#?}");
    let reverse = diff_swfs(&edited, &cycle(10, 11), &opts).unwrap();
    assert_eq!(reverse.summary.modified, 1, "mirror: {reverse:#?}");
}

/// UNNAMED sprites in a reference cycle (no export names to pair by): the lockstep
/// renumbering reports one Added/Removed per sprite — the pairing itself cannot see through
/// the id move without a name — and must terminate inside the bounded budget, mirror
/// symmetrically. This pins the pre-existing behavior while guarding the no-hang guarantee.
#[test]
fn cyclic_unnamed_sprites_stay_bounded_and_mirror_symmetric() {
    let cycle = |a: u16, b: u16| {
        swf(
            10,
            vec![
                placed_sprite(a, 1, b),
                placed_sprite(b, 1, a),
                place2(1, a),
                Tag::new(code::SHOW_FRAME, vec![]),
                Tag::new(code::END, vec![]),
            ],
        )
    };
    let old = cycle(10, 11);
    let new = cycle(20, 21);
    let opts = DiffOptions {
        kinds: [DiffKind::Export(Kind::Sprites)].into(),
        ..Default::default()
    };
    let forward = diff_swfs(&old, &new, &opts).unwrap();
    let reverse = diff_swfs(&new, &old, &opts).unwrap();
    assert_eq!(
        (forward.summary.added, forward.summary.removed),
        (reverse.summary.removed, reverse.summary.added),
        "added/removed swap under the mirror: {forward:#?} vs {reverse:#?}"
    );
    assert_eq!(
        (forward.summary.added, forward.summary.removed),
        (2, 2),
        "no name to pair by: one Added/Removed per cycle member: {forward:#?}"
    );
    assert_eq!(forward.summary.modified, 0, "{forward:#?}");
}
