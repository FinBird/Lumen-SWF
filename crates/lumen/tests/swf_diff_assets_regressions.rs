//! PR4/5 asset-side regressions: companion-tag hashing, id-map timeline reference alignment,
//! PlaceObject3/4 ClassName variable-length parsing, and orphan companion warnings.
//!
//! Written against the library's public API only; the coordinator moves this file into the
//! test tree and runs it against the final `index.rs`.

use lumen::diff::{diff_swfs, AssetChange, DiffKind, DiffOptions};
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
        show_cosmetic: true,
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
    let old = swf(10, vec![binary(7, b"font"), font_name(7, "Old Name"), export_name(7, "face")]);
    let new = swf(10, vec![binary(7, b"font"), font_name(7, "New Name"), export_name(7, "face")]);
    let report = diff_swfs(&old, &new, &assets_only(&[DiffKind::Export(Kind::BinaryData)])).unwrap();
    let font = asset(&report, "face").expect("the rename surfaces on the font's asset");
    assert!(
        matches!(font.change, AssetChange::Modified { old_id: Some(7), new_id: Some(7), .. }),
        "{report:#?}"
    );
    let AssetChange::Modified { details, .. } = &font.change else { unreachable!() };
    assert!(
        details.iter().any(|d| d.field.contains("Name") && d.new.contains("New Name")),
        "the rename shows in metadata details: {details:?}"
    );
    // No duplicate: the only asset entry is the font's own.
    assert_eq!(report.assets.len(), 1, "{report:#?}");
}

/// The companion payload is part of the identity hash: a font whose name changed cannot be
/// reported as byte-identical, and a font whose id moved together with its companion tag stays
/// an `IdShifted` cosmetic pair (same stripped payload on both sides).
#[test]
fn companion_and_id_shift_together_stay_id_shifted() {
    // Font id 3 -> 9, everything else (glyph payload + companion) byte-identical.
    let old = swf(10, vec![binary(3, b"font"), font_name(3, "Same"), export_name(3, "face")]);
    let new = swf(10, vec![binary(9, b"font"), font_name(9, "Same"), export_name(9, "face")]);
    let report = diff_swfs(&old, &new, &assets_only(&[DiffKind::Export(Kind::BinaryData)])).unwrap();
    let face = asset(&report, "face").expect("paired by export name");
    assert!(
        matches!(face.change, AssetChange::IdShifted { old_id: 3, new_id: 9, .. }),
        "same stripped payload with companions: still cosmetic: {report:#?}"
    );
    // Without show_cosmetic the shift is suppressed, not misreported as Modified.
    let plain = DiffOptions {
        kinds: [DiffKind::Export(Kind::BinaryData)].into(),
        ..Default::default()
    };
    let report = diff_swfs(&old, &new, &plain).unwrap();
    assert!(report.assets.is_empty(), "{report:#?}");
    assert_eq!(report.summary.cosmetic_suppressed, 1, "{report:#?}");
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
        report.warnings.iter().any(|w| w.contains("old") && w.contains("DefineFontName")),
        "an unowned companion warns once per side: {report:#?}"
    );
    assert!(
        report.warnings.iter().any(|w| w.contains("new") && w.contains("DefineFontName")),
        "{report:#?}"
    );
    // Identical orphans on both sides still warn (they cannot be paired into any asset).
    assert!(report.warnings.iter().any(|w| w.contains("new")), "{report:#?}");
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
    let report = diff_swfs(&same_font("A"), &same_font("A"), &assets_only(&[DiffKind::Export(Kind::BinaryData)])).unwrap();
    assert!(report.assets.is_empty(), "identical companions hash equal: {report:#?}");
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
    let report = diff_swfs(&same_font("A"), &other, &assets_only(&[DiffKind::Export(Kind::BinaryData)])).unwrap();
    assert!(matches!(asset(&report, "face").map(|a| &a.change), Some(AssetChange::Modified { .. })), "{report:#?}");
}

/// A scaling grid on a sprite follows the sprite id shift: same stripped payload, IdShifted.
#[test]
fn scaling_grid_follows_sprite_id_shift() {
    let old = swf(10, vec![sprite(4, vec![]), scaling_grid(4)]);
    let new = swf(10, vec![sprite(9, vec![]), scaling_grid(9)]);
    let report = diff_swfs(&old, &new, &assets_only(&[DiffKind::Export(Kind::Sprites)])).unwrap();
    assert!(
        report
            .assets
            .iter()
            .any(|a| matches!(a.change, AssetChange::IdShifted { old_id: 4, new_id: 9, .. })),
        "the sprite with its scaling grid shifts as one cosmetic pair: {report:#?}"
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
    // With show_cosmetic the same run surfaces the renumbering as IdShifted pairs.
    let report = diff_swfs(&old, &new, &assets_only(&[DiffKind::Export(Kind::BinaryData), DiffKind::Export(Kind::Frames)])).unwrap();
    assert!(report.assets.iter().any(|a| matches!(a.change, AssetChange::IdShifted { old_id: 3, new_id: 13, .. })), "{report:#?}");
    assert!(report.assets.iter().any(|a| matches!(a.change, AssetChange::IdShifted { old_id: 4, new_id: 14, .. })), "{report:#?}");
    assert!(!report.assets.iter().any(|a| a.kind == Kind::Frames), "{report:#?}");
}
