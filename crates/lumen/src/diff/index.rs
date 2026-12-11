//! Header fields and asset indexing/alignment for the SWF diff.
//!
//! Assets are identified by their exported symbol name (ExportAssets, with a single
//! SymbolClass fallback) when available, otherwise by `(Kind, character_id)`. Unnamed assets
//! whose character id moved across versions are additionally paired by their
//! character-id-stripped payload hash, so a pure id renumbering is reported as `IdShifted`
//! (and only when `show_cosmetic` is set).
//!
//! Script tags are handled by `script.rs`. Container timelines (sprites, buttons, the root
//! frame timeline) are hashed from their display/frame/audio placement records only: nested
//! resource definitions and action payloads (DoAction/DoInitAction and clip actions) are
//! excluded, so a script edit cannot surface as an extra "asset" change.

pub(super) mod as2;
pub(super) mod as3_format;
pub(super) mod frame_scan;
pub(super) mod incomplete;
pub(super) mod hash;
pub(super) mod pair;
pub(super) mod scripts;
mod tag_slots;

use std::collections::{BTreeMap, BTreeSet};

use sha2::{Digest, Sha256};

use crate::export::Kind;
use crate::names::Names;
use crate::render::Renderer;
use crate::tags::{code, Tag, Timeline};
use crate::Swf;

#[cfg(test)]
use crate::types::Matrix;

use self::hash::*;
use self::pair::*;
use super::{
    includes, matches_filter, AssetChange, AssetDiff, DiffKind, DiffOptions, DiffReport,
    FieldChange,
};

/// Appends header and asset changes, then updates the summary and warnings.
pub(super) fn diff_assets(
    old: &Swf,
    new: &Swf,
    opts: &DiffOptions,
    parallel: bool,
    report: &mut DiffReport,
) -> IdMap {
    if includes(opts, DiffKind::Header) {
        diff_header(old, new, report);
    }
    for warning in &old.warnings {
        report.warnings.push(format!("old SWF: {warning}"));
    }
    for warning in &new.warnings {
        report.warnings.push(format!("new SWF: {warning}"));
    }
    if !needs_asset_index(old, new, opts) {
        return IdMap::default();
    }
    let (mut old_index, mut new_index) = if parallel {
        rayon::join(|| build_index(old, "old"), || build_index(new, "new"))
    } else {
        (build_index(old, "old"), build_index(new, "new"))
    };
    report.warnings.append(&mut old_index.warnings);
    report.warnings.append(&mut new_index.warnings);
    // Pair assets in stages: leaf assets -> shapes/morphs/texts -> buttons -> sprites.
    let (id_map, paired) = pair_assets(
        old_index,
        new_index,
        old.header.version,
        new.header.version,
        opts,
    );
    emit_assets(
        paired,
        old,
        new,
        &id_map,
        opts,
        report,
    );
    emit_root_frames(old, new, &id_map, opts, report);
    id_map
}

fn needs_asset_index(old: &Swf, new: &Swf, opts: &DiffOptions) -> bool {
    if opts.kinds.is_empty() || opts.kinds.contains(&DiffKind::Bindings) {
        return true;
    }
    const ASSET_KINDS: [Kind; 11] = [
        Kind::Images,
        Kind::Sounds,
        Kind::BinaryData,
        Kind::Fonts,
        Kind::Texts,
        Kind::Movies,
        Kind::Shapes,
        Kind::MorphShapes,
        Kind::Frames,
        Kind::Sprites,
        Kind::Buttons,
    ];
    if ASSET_KINDS
        .iter()
        .any(|&kind| opts.kinds.contains(&DiffKind::Export(kind)))
    {
        return true;
    }
    opts.kinds.contains(&DiffKind::Export(Kind::Scripts))
        && (has_as2_tags(old) || has_as2_tags(new))
}

fn has_as2_tags(swf: &Swf) -> bool {
    fn visit(tl: &Timeline) -> bool {
        for tag in &tl.tags {
            match tag.code {
                code::DO_ACTION
                | code::DO_INIT_ACTION
                | code::DEFINE_BUTTON
                | code::DEFINE_BUTTON2 => return true,
                code::PLACE_OBJECT2 | code::PLACE_OBJECT3 | code::PLACE_OBJECT4
                    if tag.body.first().is_some_and(|&f1| f1 & 0x80 != 0) =>
                {
                    return true;
                }
                _ => {}
            }
            if tag.sprite.as_ref().is_some_and(visit) {
                return true;
            }
        }
        false
    }
    visit(&swf.timeline)
}

/// How a character id on one side maps to the other side.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Side {
    Old,
    New,
}

/// An asset identity shared by the two sides: one ordinal per successful pairing, allocated
/// independently of file ids (old 10 -> new 11 next to old 11 -> new 10 must not collide).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct CanonicalId(pub(super) u32);

/// Per-side id -> canonical pairing results, used to rewrite placement references before
/// hashing timelines and composite assets.
#[derive(Clone, Default, PartialEq, Eq)]
pub(super) struct IdMap {
    forward: BTreeMap<u16, CanonicalId>,
    backward: BTreeMap<u16, CanonicalId>,
    /// Character ids that carry a definition on each side, independent of pairing. An id
    /// defined on neither side is a dangling reference with no payload to distinguish, so
    /// both sides may share one placeholder domain; an id defined anywhere but unpaired
    /// always gets a side-specific domain (Old=2/New=3).
    defined: [BTreeSet<u16>; 2],
}

impl IdMap {
    pub(super) fn get(&self, side: Side, id: u16) -> Option<CanonicalId> {
        match side {
            Side::Old => self.forward.get(&id).copied(),
            Side::New => self.backward.get(&id).copied(),
        }
    }

    fn record(&mut self, side: Side, id: u16, canonical: CanonicalId) {
        let map = match side {
            Side::Old => &mut self.forward,
            Side::New => &mut self.backward,
        };
        map.insert(id, canonical);
    }

    fn mark_defined(&mut self, side: Side, id: u16) {
        self.defined[usize::from(side == Side::New)].insert(id);
    }

    /// Whether `id` names a real character on `side`, pairing aside.
    fn defined_on(&self, side: Side, id: u16) -> bool {
        self.defined[usize::from(side == Side::New)].contains(&id)
    }

    /// The reference domain of an unpaired id: a shared placeholder (5) only when the id
    /// exists as a definition on neither side; otherwise side-specific (Old=2, New=3) so a
    /// deleted id and its successor on the same slot can never hash identically.
    fn unpaired_domain(&self, side: Side, id: u16) -> u8 {
        let other_side = match side {
            Side::Old => Side::New,
            Side::New => Side::Old,
        };
        if self.defined_on(side, id) || self.defined_on(other_side, id) {
            match side {
                Side::Old => 2,
                Side::New => 3,
            }
        } else {
            5
        }
    }
}

// ---------------------------------------------------------------------------
// Header

fn header_fields(swf: &Swf) -> BTreeMap<&'static str, String> {
    let mut fields = BTreeMap::new();
    fields.insert("signature", swf.header.signature.clone());
    fields.insert("compression", format!("{:?}", swf.header.compression));
    fields.insert("version", swf.header.version.to_string());
    fields.insert("encrypted", swf.header.encrypted.to_string());
    fields.insert("frame rate", format!("{}", swf.frame_rate));
    fields.insert("frame count", swf.frame_count.to_string());
    let rect = &swf.frame_rect;
    fields.insert(
        "frame rect",
        format!(
            "({}, {}) to ({}, {}) twips",
            rect.x_min, rect.y_min, rect.x_max, rect.y_max
        ),
    );
    fields
}

fn diff_header(old: &Swf, new: &Swf, report: &mut DiffReport) {
    let old_fields = header_fields(old);
    let new_fields = header_fields(new);
    let keys: BTreeSet<&'static str> = old_fields
        .keys()
        .chain(new_fields.keys())
        .copied()
        .collect();
    let mut changes = 0usize;
    for field in keys {
        let old_value = old_fields.get(field).cloned().unwrap_or_default();
        let new_value = new_fields.get(field).cloned().unwrap_or_default();
        if old_value != new_value {
            changes += 1;
            report.header.push(FieldChange {
                field: field.to_string(),
                old: old_value,
                new: new_value,
            });
        }
    }
    // One `FieldChange` per changed field; mirror that in the summary.
    report.summary.modified += changes;
}

// ---------------------------------------------------------------------------
// Index

#[derive(Clone)]
struct AssetEntry<'a> {
    kind: Kind,
    /// `None` for streamed sounds, which have no character id.
    id: Option<u16>,
    name: Option<String>,
    sha256: String,
    bytes: usize,
    tag: &'a Tag,
    path: Vec<usize>,
    companions: Vec<&'a Tag>,
    jpeg_tables: Option<&'a [u8]>,
    video_frames: Vec<(u16, &'a [u8])>,
    /// Walk order, a final deterministic tiebreaker.
    order: usize,
}

#[derive(Default)]
struct SideIndex<'a> {
    /// Keyed by `(Kind, symbol name)`. Duplicate names keep a deterministic order.
    named: BTreeMap<(Kind, String), Vec<AssetEntry<'a>>>,
    /// Assets without a symbol name, matched by payload hash or `(Kind, id)`.
    unnamed: Vec<AssetEntry<'a>>,
    warnings: Vec<String>,
}

// Scripts and the root frame timeline have their own comparison paths.
fn build_index<'a>(swf: &'a Swf, side: &str) -> SideIndex<'a> {
    let names = Names::new(swf);
    let jpeg_tables = swf
        .timeline
        .tags
        .iter()
        .find(|t| t.code == code::JPEG_TABLES)
        .map(|t| t.body.as_slice());
    let mut video_frames: BTreeMap<u16, Vec<(u16, &'a [u8])>> = BTreeMap::new();
    swf.walk(|_, t| {
        if t.code == code::VIDEO_FRAME && t.body.len() >= 4 {
            let stream = u16::from_le_bytes([t.body[0], t.body[1]]);
            let frame = u16::from_le_bytes([t.body[2], t.body[3]]);
            video_frames
                .entry(stream)
                .or_default()
                .push((frame, &t.body[4..]));
        }
    });

    let mut companions: BTreeMap<u16, Vec<&'a Tag>> = BTreeMap::new();
    let mut orphan_companions: Vec<String> = Vec::new();
    collect_companions(swf, &mut companions, &mut orphan_companions);

    let mut index = SideIndex::default();
    for orphan in orphan_companions {
        index.warnings.push(format!("{side} companion {orphan}"));
    }
    let mut order = 0usize;
    swf.walk(|path, tag| {
        let Some(kind) = Kind::of(tag.code) else {
            return;
        };
        if kind == Kind::Scripts {
            return;
        }
        let Some(id) = tag.character_id() else { return };
        if let Some(error) = &tag.error {
            index.warnings.push(format!(
                "{side} {} at 0x{:x}: {error}",
                tag.name(),
                tag.offset
            ));
        }
        order += 1;

        let tag_companions = companions.remove(&id).unwrap_or_default();
        let frames = if kind == Kind::Movies {
            video_frames.remove(&id).unwrap_or_default()
        } else {
            Vec::new()
        };
        let tables = if tag.code == code::DEFINE_BITS {
            jpeg_tables
        } else {
            None
        };
        let hash = match kind {
            Kind::Sprites => sprite_hash(tag, swf.header.version, None),
            Kind::Buttons => button_hash(tag, None),
            _ => content_hash(tag, tables, &frames, None),
        };
        let (sha256, bytes) = hash_with_companions(hash, &tag_companions, None);
        let name = asset_name(&names, id);
        let entry = AssetEntry {
            kind,
            id: Some(id),
            name,
            sha256,
            bytes,
            tag,
            path: path.to_vec(),
            companions: tag_companions,
            jpeg_tables: tables,
            video_frames: frames,
            order,
        };
        match entry.name.clone() {
            Some(name) => index.named.entry((kind, name)).or_default().push(entry),
            None => index.unnamed.push(entry),
        }
    });

    for (_, tags) in companions {
        for tag in tags {
            index.warnings.push(format!(
                "{side} companion {} at 0x{:x} references character {} without an indexed asset",
                tag.name(),
                tag.offset,
                tag.character_id().unwrap_or(0)
            ));
        }
    }
    add_stream_sounds(swf, &mut index, &mut order);
    index
}

/// ExportAssets name first, then a SymbolClass name when exactly one class is linked to the
/// character (multiple linked classes are ambiguous and stay id-keyed).
fn asset_name(names: &Names, id: u16) -> Option<String> {
    names
        .export
        .get(&id)
        .filter(|name| !name.is_empty())
        .cloned()
        .or_else(|| match names.classes.get(&id).map(Vec::as_slice) {
            Some([only]) if !only.is_empty() => Some(only.clone()),
            _ => None,
        })
}

/// Durable, decoded metadata for details. Tag offsets, lengths, the character id and the raw
/// edit-text body are excluded: they either move with unrelated editing or duplicate the text
/// hunks.
fn metadata_fields(tag: &Tag, companions: &[&Tag]) -> BTreeMap<String, String> {
    let mut metadata = BTreeMap::new();
    for field in crate::info::describe(tag) {
        if matches!(
            field.name.as_str(),
            "Tag" | "Offset" | "Length" | "Error" | "Parse error" | "Character ID" | "Initial text"
        ) {
            continue;
        }
        metadata.insert(field.name, field.value);
    }
    for companion in companions {
        if matches!(
            companion.code,
            code::DEFINE_FONT_INFO | code::DEFINE_FONT_INFO2
        ) {
            add_font_info_fields(companion, &mut metadata);
        }
        for field in crate::info::describe(companion) {
            if matches!(
                field.name.as_str(),
                "Tag"
                    | "Offset"
                    | "Length"
                    | "Error"
                    | "Parse error"
                    | "Character ID"
                    | "Button ID"
                    | "Font ID"
                    | "Text ID"
            ) {
                continue;
            }
            metadata.insert(format!("{} {}", companion.name(), field.name), field.value);
        }
    }
    metadata
}

fn add_font_info_fields(tag: &Tag, metadata: &mut BTreeMap<String, String>) {
    let Some(&name_len) = tag.body.get(2) else {
        return;
    };
    let Some((&flags, mut table)) = tag
        .body
        .get(3 + usize::from(name_len)..)
        .and_then(|rest| rest.split_first())
    else {
        return;
    };
    let label = tag.name();
    if tag.code == code::DEFINE_FONT_INFO2 {
        let Some((&language, rest)) = table.split_first() else {
            return;
        };
        metadata.insert(format!("{label} Language code"), language.to_string());
        table = rest;
    }
    let width = if flags & 1 == 0 { 1 } else { 2 };
    let preview = table
        .chunks_exact(width)
        .take(16)
        .map(|bytes| {
            let code = if width == 1 {
                u16::from(bytes[0])
            } else {
                u16::from_le_bytes([bytes[0], bytes[1]])
            };
            format!("U+{code:04X}")
        })
        .collect::<Vec<_>>()
        .join(", ");
    let value = if table.len() > width * 16 {
        let mut hash = Sha256::new();
        hash.update(table);
        format!(
            "{preview}, … ({} codes, SHA-256 {})",
            table.len() / width,
            hex_digest(hash)
        )
    } else {
        preview
    };
    metadata.insert(format!("{label} Character mapping"), value);
}

fn text_lines(tag: &Tag, renderer: &Renderer<'_>) -> crate::Result<Vec<String>> {
    let records = crate::export::text::records(tag, renderer.fonts())?;
    Ok(records
        .into_iter()
        .flat_map(|record| record.lines().map(str::to_owned).collect::<Vec<_>>())
        .collect())
}

/// Streamed sounds have no character id. Each stream head plus its same-timeline stream
/// blocks is one synthetic, ordinal-keyed asset.
fn add_stream_sounds<'a>(swf: &'a Swf, index: &mut SideIndex<'a>, order: &mut usize) {
    fn visit<'a>(
        timeline: &'a Timeline,
        base_path: &mut Vec<usize>,
        index: &mut SideIndex<'a>,
        order: &mut usize,
        counter: &mut usize,
    ) {
        for (position, tag) in timeline.tags.iter().enumerate() {
            base_path.push(position);
            if let Some(sprite) = &tag.sprite {
                visit(sprite, base_path, index, order, counter);
            }
            let head = matches!(tag.code, code::SOUND_STREAM_HEAD | code::SOUND_STREAM_HEAD2);
            if head {
                let mut hasher = Sha256::new();
                update_framed(&mut hasher, tag.code, &tag.body);
                let mut bytes = tag.body.len();
                for block in timeline.tags[position + 1..].iter() {
                    if matches!(
                        block.code,
                        code::SOUND_STREAM_HEAD | code::SOUND_STREAM_HEAD2
                    ) {
                        break;
                    }
                    if block.code == code::SOUND_STREAM_BLOCK {
                        update_framed(&mut hasher, block.code, &block.body);
                        bytes += block.body.len();
                    }
                }
                *counter += 1;
                *order += 1;
                let name = format!("{}:stream:{counter}", Kind::Sounds.dir());
                let entry = AssetEntry {
                    kind: Kind::Sounds,
                    id: None,
                    name: Some(name.clone()),
                    sha256: hex_digest(hasher),
                    bytes,
                    tag,
                    path: base_path.clone(),
                    companions: Vec::new(),
                    jpeg_tables: None,
                    video_frames: Vec::new(),
                    order: *order,
                };
                index
                    .named
                    .entry((Kind::Sounds, name))
                    .or_default()
                    .push(entry);
            }
            base_path.pop();
        }
    }
    let mut base_path = Vec::new();
    visit(&swf.timeline, &mut base_path, index, order, &mut 0);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diff::DiffSummary;
    use crate::io::Writer;
    use crate::types::Rect;
    use crate::{Compression, SaveOptions};

    fn parsed(rate: f32, mut tags: Vec<Tag>) -> Swf {
        tags.push(Tag::new(code::SHOW_FRAME, vec![]));
        tags.push(Tag::new(code::END, vec![]));
        let swf = Swf::new(
            10,
            Rect {
                x_min: 0,
                x_max: 16000,
                y_min: 0,
                y_max: 12000,
            },
            rate,
            1,
            tags,
        );
        let bytes = swf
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

    fn symbol_class(ids: &[(u16, &str)]) -> Tag {
        let mut body = (ids.len() as u16).to_le_bytes().to_vec();
        for &(id, name) in ids {
            body.extend(id.to_le_bytes());
            body.extend_from_slice(name.as_bytes());
            body.push(0);
        }
        Tag::new(code::SYMBOL_CLASS, body)
    }

    fn serialize(tags: &[Tag]) -> Vec<u8> {
        let mut writer = Writer::new();
        for tag in tags {
            tag.write(&mut writer);
        }
        writer.data
    }

    fn sprite(id: u16, children: Vec<Tag>) -> Tag {
        let mut body = id.to_le_bytes().to_vec();
        body.extend(1u16.to_le_bytes());
        body.extend(serialize(&children));
        Tag::new(code::DEFINE_SPRITE, body)
    }

    fn place(id: u16) -> Tag {
        let mut body = vec![0x02];
        body.extend(1u16.to_le_bytes());
        body.extend(id.to_le_bytes());
        Tag::new(code::PLACE_OBJECT2, body)
    }

    fn button(actions: &[u8]) -> Tag {
        let mut body = 3u16.to_le_bytes().to_vec();
        body.push(0);
        body.extend_from_slice(actions);
        Tag::new(code::DEFINE_BUTTON, body)
    }

    fn button2(actions: &[u8]) -> Tag {
        let mut body = 3u16.to_le_bytes().to_vec();
        body.push(0);
        // ActionOffset is relative to the offset field at byte 3; conditions start at byte 6.
        body.extend(3u16.to_le_bytes());
        body.push(0);
        body.extend(((actions.len() + 4) as u16).to_le_bytes());
        body.extend(0u16.to_le_bytes());
        body.extend_from_slice(actions);
        Tag::new(code::DEFINE_BUTTON2, body)
    }

    fn report() -> DiffReport {
        DiffReport {
            summary: DiffSummary::default(),
            header: Vec::new(),
            swf: Vec::new(),
            bindings: Vec::new(),
            abc: Vec::new(),
            assets: Vec::new(),
            scripts: Vec::new(),
            warnings: Vec::new(),
            incomplete: Vec::new(),
            mode: super::super::ReportMode::Semantic,
            include_hunks: true,
        }
    }

    fn run(old: &Swf, new: &Swf, opts: &DiffOptions) -> DiffReport {
        let mut report = report();
        diff_assets(old, new, opts, false, &mut report);
        report
    }

    #[test]
    fn header_and_named_binary_asset_changes() {
        let old = parsed(
            24.0,
            vec![
                binary(3, b"same"),
                binary(7, b"old bytes"),
                export_name(7, "payload"),
            ],
        );
        let new = parsed(
            30.0,
            vec![
                binary(4, b"same"),
                binary(8, b"new bytes"),
                export_name(8, "payload"),
            ],
        );
        let report = run(&old, &new, &DiffOptions::default());
        assert_eq!(report.header.len(), 1, "{report:#?}");
        assert_eq!(
            (report.header[0].old.as_str(), report.header[0].new.as_str()),
            ("24", "30")
        );
        assert_eq!(report.summary.cosmetic_suppressed, 1);
        assert_eq!(report.assets.len(), 1, "{report:#?}");
        assert_eq!(report.assets[0].key, "payload");
        assert!(matches!(
            report.assets[0].change,
            AssetChange::Modified {
                old_id: Some(7),
                new_id: Some(8),
                ..
            }
        ));

        let opts = DiffOptions {
            kinds: [DiffKind::Export(Kind::BinaryData)].into(),
            show_cosmetic: true,
            ..Default::default()
        };
        let shown = run(&old, &new, &opts);
        assert!(shown.header.is_empty());
        assert!(shown.assets.iter().any(|asset| matches!(
            &asset.change,
            AssetChange::IdShifted {
                old_id: 3,
                new_id: 4,
                ..
            }
        )));
        assert_eq!(shown.summary.modified, 2);
    }

    #[test]
    fn single_symbol_class_name_is_a_fallback_identity() {
        let old = parsed(
            24.0,
            vec![binary(3, b"old"), symbol_class(&[(3, "assets.Pic")])],
        );
        let new = parsed(
            24.0,
            vec![binary(9, b"new"), symbol_class(&[(9, "assets.Pic")])],
        );
        let report = run(&old, &new, &DiffOptions::default());
        assert!(report.header.is_empty());
        assert_eq!(report.assets.len(), 1, "{report:#?}");
        assert_eq!(report.assets[0].key, "assets.Pic");
        assert!(matches!(
            report.assets[0].change,
            AssetChange::Modified {
                old_id: Some(3),
                new_id: Some(9),
                ..
            }
        ));
    }

    #[test]
    fn sprite_timeline_ignores_actions_and_nested_definitions_but_sees_placements() {
        let old = parsed(
            24.0,
            vec![sprite(
                5,
                vec![
                    Tag::new(code::DO_ACTION, b"a".to_vec()),
                    Tag::new(code::DEFINE_SHAPE, vec![1, 2, 3]),
                ],
            )],
        );
        let new = parsed(
            24.0,
            vec![sprite(
                5,
                vec![
                    Tag::new(code::DO_ACTION, b"longer".to_vec()),
                    Tag::new(code::DEFINE_SHAPE, vec![9, 9, 9]),
                ],
            )],
        );
        let report = run(&old, &new, &DiffOptions::default());
        assert!(
            report
                .assets
                .iter()
                .all(|asset| asset.kind != Kind::Sprites),
            "{report:#?}"
        );

        let old = parsed(24.0, vec![sprite(5, vec![place(1)])]);
        let new = parsed(24.0, vec![sprite(5, vec![place(2)])]);
        let report = run(&old, &new, &DiffOptions::default());
        assert!(report.assets.iter().any(|asset| {
            asset.kind == Kind::Sprites
                && asset.key == "sprites:5"
                && matches!(
                    asset.change,
                    AssetChange::Modified {
                        old_id: Some(5),
                        new_id: Some(5),
                        ..
                    }
                )
        }));
    }

    #[test]
    fn button_actions_do_not_change_the_display_payload() {
        let old = parsed(24.0, vec![button(b"a"), button2(b"a")]);
        let new = parsed(24.0, vec![button(b"much longer"), button2(b"much longer")]);
        let report = run(&old, &new, &DiffOptions::default());
        assert!(
            report
                .assets
                .iter()
                .all(|asset| asset.kind != Kind::Buttons),
            "{report:#?}"
        );
    }

    #[test]
    fn root_placements_are_a_frame_timeline_change() {
        let old = parsed(24.0, vec![place(1)]);
        let new = parsed(24.0, vec![place(2)]);
        let report = run(&old, &new, &DiffOptions::default());
        assert!(report.assets.iter().any(|asset| {
            asset.kind == Kind::Frames
                && asset.key == "frames:root"
                && matches!(
                    asset.change,
                    AssetChange::Modified {
                        old_id: None,
                        new_id: None,
                        ..
                    }
                )
        }));
    }

    #[test]
    fn stream_sound_blocks_are_a_sound_asset() {
        let head = || Tag::new(code::SOUND_STREAM_HEAD, vec![0, 0, 0, 0, 0, 0]);
        let old = parsed(
            24.0,
            vec![head(), Tag::new(code::SOUND_STREAM_BLOCK, b"a".to_vec())],
        );
        let new = parsed(
            24.0,
            vec![
                head(),
                Tag::new(code::SOUND_STREAM_BLOCK, b"longer".to_vec()),
            ],
        );
        let report = run(&old, &new, &DiffOptions::default());
        assert!(report.assets.iter().any(|asset| {
            asset.kind == Kind::Sounds
                && asset.key == "sounds:stream:1"
                && matches!(
                    asset.change,
                    AssetChange::Modified {
                        old_id: None,
                        new_id: None,
                        ..
                    }
                )
        }));
    }

    #[test]
    fn composite_child_ids_rewrite_through_id_map() {
        let w_bmp = |id: u16| {
            let mut body = id.to_le_bytes().to_vec();
            body.extend([3u8, 1, 0, 1, 0, 0]);
            Tag::new(code::DEFINE_BITS_LOSSLESS, body)
        };
        let make_shape = |id: u16, bmp_id: u16| {
            let mut w = Writer::new();
            w.u16(id);
            Rect {
                x_min: 0,
                x_max: 200,
                y_min: 0,
                y_max: 200,
            }
            .write(&mut w);
            w.u8(1); // 1 fill style
            w.u8(0x41); // clipped bitmap fill
            w.u16(bmp_id);
            Matrix::IDENTITY.write(&mut w);
            w.u8(0); // 0 line styles
            w.ub(4, 1);
            w.ub(4, 0);
            w.ub(1, 0);
            w.ub(5, 0); // EndShapeRecord
            w.flush_bits();
            Tag::new(code::DEFINE_SHAPE, w.data)
        };
        let make_button = |id: u16, shape_id: u16| {
            let mut w = Writer::new();
            w.u16(id);
            w.u8(0x01); // up state
            w.u16(shape_id);
            w.u16(1); // depth
            Matrix::IDENTITY.write(&mut w);
            w.u8(0); // end of button records
            w.u8(0); // end of actions
            Tag::new(code::DEFINE_BUTTON, w.data)
        };
        let old = parsed(24.0, vec![w_bmp(1), make_shape(2, 1), make_button(3, 2)]);
        let new = parsed(24.0, vec![w_bmp(11), make_shape(12, 11), make_button(13, 12)]);

        let report = run(&old, &new, &DiffOptions::default());
        assert!(report.assets.is_empty(), "{report:#?}");
        assert_eq!(report.summary.cosmetic_suppressed, 3);

        let shown = run(
            &old,
            &new,
            &DiffOptions {
                show_cosmetic: true,
                ..Default::default()
            },
        );
        assert_eq!(shown.assets.len(), 3, "{shown:#?}");
        assert!(shown
            .assets
            .iter()
            .all(|a| matches!(a.change, AssetChange::IdShifted { .. })));
    }

    #[test]
    fn free_character_is_timeline_relevant_and_orphan_companion_warns() {
        let orphan = Tag::new(code::DEFINE_SCALING_GRID, vec![1]);
        let old = parsed(24.0, vec![orphan, Tag::new(code::FREE_CHARACTER, 1u16.to_le_bytes().to_vec())]);
        let new = parsed(24.0, vec![Tag::new(code::FREE_CHARACTER, 2u16.to_le_bytes().to_vec())]);
        let report = run(&old, &new, &DiffOptions::default());
        assert!(report
            .assets
            .iter()
            .any(|a| a.kind == Kind::Frames && a.key == "frames:root"));
        assert!(report
            .warnings
            .iter()
            .any(|w| w.contains("old companion") && w.contains("no character id")));
    }
}
