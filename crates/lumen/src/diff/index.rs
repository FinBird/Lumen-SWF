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

pub(super) mod scripts;

use std::collections::{BTreeMap, BTreeSet};

use sha2::{Digest, Sha256};

use crate::io::Reader;
use crate::export::Kind;
use crate::names::Names;
use crate::render::Renderer;
use crate::tags::{code, Tag, Timeline};
use crate::Swf;

use super::line_diff::diff_lines;
use super::{includes, matches_filter, AssetChange, AssetDiff, DiffKind, DiffOptions, DiffReport, FieldChange};

/// Appends header and asset changes, then updates the summary and warnings.
pub(super) fn diff_assets(old: &Swf, new: &Swf, opts: &DiffOptions, report: &mut DiffReport) {
    if includes(opts, DiffKind::Header) {
        diff_header(old, new, report);
    }
    for warning in &old.warnings {
        report.warnings.push(format!("old SWF: {warning}"));
    }
    for warning in &new.warnings {
        report.warnings.push(format!("new SWF: {warning}"));
    }
    let mut old_index = build_index(old, opts, "old");
    let mut new_index = build_index(new, opts, "new");
    report.warnings.append(&mut old_index.warnings);
    report.warnings.append(&mut new_index.warnings);
    // Pair assets first: the id mapping feeds the timeline reference alignment below.
    let id_map = pair_assets(&mut old_index, &mut new_index, opts, report);
    align_timelines(old, new, opts, report, &id_map);
}

/// How a character id on one side maps to the other side.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Side {
    Old,
    New,
}

/// An asset identity shared by the two sides: one ordinal per successful pairing, allocated
/// independently of file ids (old 10 -> new 11 next to old 11 -> new 10 must not collide).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct CanonicalId(u32);

/// Per-side id -> canonical pairing results, used to rewrite placement references before
/// hashing timelines.
#[derive(Default)]
struct IdMap {
    forward: BTreeMap<u16, CanonicalId>,
    backward: BTreeMap<u16, CanonicalId>,
}

impl IdMap {
    fn get(&self, side: Side, id: u16) -> Option<CanonicalId> {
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
        format!("({}, {}) to ({}, {}) twips", rect.x_min, rect.y_min, rect.x_max, rect.y_max),
    );
    fields
}

fn diff_header(old: &Swf, new: &Swf, report: &mut DiffReport) {
    let old_fields = header_fields(old);
    let new_fields = header_fields(new);
    let keys: BTreeSet<&'static str> = old_fields.keys().chain(new_fields.keys()).copied().collect();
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

#[derive(Debug, Clone)]
struct AssetEntry {
    kind: Kind,
    /// `None` for synthetic entries (root frame timeline, streamed sounds).
    id: Option<u16>,
    name: Option<String>,
    sha256: String,
    bytes: usize,
    metadata: BTreeMap<String, String>,
    text: Option<Vec<String>>,
    /// Walk order, a final deterministic tiebreaker.
    order: usize,
}

#[derive(Default)]
struct SideIndex {
    /// Keyed by `(Kind, symbol name)`. Duplicate names keep a deterministic order.
    named: BTreeMap<(Kind, String), Vec<AssetEntry>>,
    /// Assets without a symbol name, matched by payload hash or `(Kind, id)`.
    unnamed: Vec<AssetEntry>,
    warnings: Vec<String>,
}

/// Every export kind except scripts is represented here. Scripts have their own index in
/// `script.rs`; the frames kind is a synthetic root-timeline entry.
fn compared_kind(kind: Kind) -> bool {
    kind != Kind::Scripts
}

fn build_index(swf: &Swf, opts: &DiffOptions, side: &str) -> SideIndex {
    let names = Names::new(swf);
    let jpeg_tables = swf
        .timeline
        .tags
        .iter()
        .find(|t| t.code == code::JPEG_TABLES)
        .map(|t| t.body.as_slice());
    let text_renderer = includes(opts, DiffKind::Export(Kind::Texts)).then(|| Renderer::new(swf));
    let mut video_frames: BTreeMap<u16, Vec<(u16, Vec<u8>)>> = BTreeMap::new();
    swf.walk(|_, t| {
        if t.code == code::VIDEO_FRAME && t.body.len() >= 4 {
            let stream = u16::from_le_bytes([t.body[0], t.body[1]]);
            let frame = u16::from_le_bytes([t.body[2], t.body[3]]);
            video_frames.entry(stream).or_default().push((frame, t.body[4..].to_vec()));
        }
    });

    let mut companions: BTreeMap<u16, Vec<Tag>> = BTreeMap::new();
    let mut orphan_companions: Vec<String> = Vec::new();
    collect_companions(swf, &mut companions, &mut orphan_companions);

    let mut index = SideIndex::default();
    let mut order = 0usize;
    swf.walk(|path, tag| {
        let Some(kind) = Kind::of(tag.code) else {
            return;
        };
        if !compared_kind(kind) {
            return;
        }
        let Some(id) = tag.character_id() else { return };
        if let Some(error) = &tag.error {
            index.warnings.push(format!("{side} {} at 0x{:x}: {error}", tag.name(), tag.offset));
        }
        order += 1;

        let companions = companions.remove(&id).unwrap_or_default();
        let frames = if kind == Kind::Movies {
            video_frames.get(&id).map(Vec::as_slice)
        } else {
            None
        };
        let (sha256, bytes) = asset_hash(swf, tag, kind, jpeg_tables, frames, &companions);
        let name = asset_name(&names, id);
        let metadata = metadata_fields(tag, &companions);
        let text = if matches!(tag.code, code::DEFINE_TEXT | code::DEFINE_TEXT2 | code::DEFINE_EDIT_TEXT) {
            text_renderer.as_ref().and_then(|renderer| match text_lines(tag, renderer) {
                Ok(lines) => Some(lines),
                Err(error) => {
                    let path = path.iter().map(usize::to_string).collect::<Vec<_>>().join(".");
                    index
                        .warnings
                        .push(format!("{side} {path} {}: text unavailable: {error}", tag.name()));
                    None
                }
            })
        } else {
            None
        };
        let entry = AssetEntry {
            kind,
            id: Some(id),
            name,
            sha256,
            bytes,
            metadata,
            text,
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
    if includes(opts, DiffKind::Export(Kind::Sounds)) {
        add_stream_sounds(swf, &mut index, &mut order);
    }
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

fn asset_hash(swf: &Swf, tag: &Tag, kind: Kind, jpeg_tables: Option<&[u8]>, frames: Option<&[(u16, Vec<u8>)]>, companions: &[Tag]) -> (String, usize) {
    let (mut sha256, mut bytes) = match kind {
        Kind::Sprites => sprite_hash(swf, tag),
        Kind::Buttons => button_hash(tag),
        _ => content_hash(tag, jpeg_tables, frames),
    };
    if !companions.is_empty() {
        let mut hasher = Sha256::new();
        hasher.update(sha256.as_bytes());
        let mut ordered: Vec<_> = companions.iter().map(|tag| (tag.code, &tag.body[2..])).collect();
        ordered.sort_unstable();
        for (code, payload) in ordered {
            update_framed(&mut hasher, code, payload);
            bytes += payload.len() + 2;
        }
        sha256 = hex_digest(hasher);
    }
    (sha256, bytes)
}


/// Companion tags: display/layout data attached to a character by reference rather than by
/// definition, keyed by the character they modify. Collected for every character regardless of
/// the kind filter, because their content belongs to the referenced asset's identity wherever
/// that asset is compared.
fn collect_companions(swf: &Swf, companions: &mut BTreeMap<u16, Vec<Tag>>, orphans: &mut Vec<String>) {
    fn companion(code: u16) -> bool {
        matches!(
            code,
            code::DEFINE_FONT_INFO
                | code::DEFINE_FONT_INFO2
                | code::DEFINE_FONT_ALIGN_ZONES
                | code::DEFINE_FONT_NAME
                | code::CSM_SETTINGS
                | code::DEFINE_SCALING_GRID
                | code::DEFINE_BUTTON_SOUND
                | code::DEFINE_BUTTON_CXFORM
        )
    }
    fn push(tl: &Timeline, companions: &mut BTreeMap<u16, Vec<Tag>>, orphans: &mut Vec<String>) {
        for tag in &tl.tags {
            if companion(tag.code) {
                match tag.character_id() {
                    Some(id) => companions.entry(id).or_default().push(tag.clone()),
                    None => orphans.push(format!("{} at 0x{:x} has no character id", tag.name(), tag.offset)),
                }
            }
            if let Some(sprite) = &tag.sprite {
                push(sprite, companions, orphans);
            }
        }
    }
    push(&swf.timeline, companions, orphans);
}

/// Length-framed hash input: multi-tag payloads cannot alias by shifting bytes across the
/// boundary between components.
fn update_framed(hasher: &mut Sha256, label: u16, data: &[u8]) {
    hasher.update((label as u64).to_le_bytes());
    hasher.update((data.len() as u64).to_le_bytes());
    hasher.update(data);
}

/// Hash of the tag's payload with its own character id zeroed: an id-only move keeps the
/// same digest. Video stream payloads include the stream's `VideoFrame` data so frame payload
/// edits are visible.
fn content_hash(tag: &Tag, jpeg_tables: Option<&[u8]>, frames: Option<&[(u16, Vec<u8>)]>) -> (String, usize) {
    let mut hasher = Sha256::new();
    let mut body = tag.body.clone();
    let id_offset = usize::from(tag.code == code::IGGY_EXTERNAL_IMAGE);
    if body.len() >= id_offset + 2 {
        body[id_offset] = 0;
        body[id_offset + 1] = 0;
    }
    update_framed(&mut hasher, tag.code, &body);
    if tag.code == code::DEFINE_BITS {
        if let Some(tables) = jpeg_tables {
            hasher.update((tables.len() as u64).to_le_bytes());
            hasher.update(tables);
        }
    }
    let mut bytes = tag.body.len();
    if let Some(frames) = frames {
        let mut ordered: Vec<&(u16, Vec<u8>)> = frames.iter().collect();
        ordered.sort_by_key(|(frame, _)| *frame);
        for (frame, data) in ordered {
            update_framed(&mut hasher, *frame, data);
            bytes += data.len() + 4;
        }
    }
    (hex_digest(hasher), bytes)
}

/// A sprite is a timeline. Its header plus display/frame/audio placement records are hashed;
/// nested character definitions and action payloads are not.
fn sprite_hash(swf: &Swf, tag: &Tag) -> (String, usize) {
    let mut hasher = Sha256::new();
    let mut header = tag.body.get(..4).map(<[u8]>::to_vec).unwrap_or_else(|| tag.body.clone());
    if header.len() >= 2 {
        header[0] = 0;
        header[1] = 0;
    }
    update_framed(&mut hasher, tag.code, &header);
    let mut bytes = header.len();
    match &tag.sprite {
        Some(timeline) => bytes += hash_timeline(&mut hasher, timeline, swf.header.version),
        None => {
            let rest = &tag.body[header.len().min(tag.body.len())..];
            hasher.update((rest.len() as u64).to_le_bytes());
            hasher.update(rest);
            bytes += rest.len();
        }
    }
    (hex_digest(hasher), bytes)
}

/// A button's rendered state records, without its action list. DefineButton drops the trailing
/// actions; DefineButton2 zeroes the action-offset word and truncates at the offset when it
/// opens a records section.
fn button_hash(tag: &Tag) -> (String, usize) {
    let mut body = tag.body.clone();
    if body.len() >= 2 {
        body[0] = 0;
        body[1] = 0;
    }
    if tag.code == code::DEFINE_BUTTON {
        if let Some(start) = crate::action::scripts::button_actions_start(tag) {
            body.truncate(start.min(body.len()));
        }
    } else if tag.code == code::DEFINE_BUTTON2 && body.len() >= 5 {
        let offset = u16::from_le_bytes([body[3], body[4]]) as usize;
        body[3] = 0;
        body[4] = 0;
        if offset > 0 {
            // ActionOffset is measured from the offset field at byte 3. The condition records
            // start four bytes before their actions (size + flags); truncate before the first.
            let offset_start = 3usize.saturating_add(offset);
            let condition_start = crate::action::scripts::button_conds(tag)
                .first()
                .map_or(offset_start, |&(_, _, start, _)| start.saturating_sub(4));
            body.truncate(condition_start.min(body.len()));
        }
    }
    let mut hasher = Sha256::new();
    update_framed(&mut hasher, tag.code, &body);
    (hex_digest(hasher), body.len())
}

fn hex_digest(hasher: Sha256) -> String {
    hasher.finalize().iter().map(|byte| format!("{byte:02x}")).collect()
}

/// Durable, decoded metadata for details. Tag offsets, lengths, the character id and the raw
/// edit-text body are excluded: they either move with unrelated editing or duplicate the text
/// hunks.
fn metadata_fields(tag: &Tag, companions: &[Tag]) -> BTreeMap<String, String> {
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
        if matches!(companion.code, code::DEFINE_FONT_INFO | code::DEFINE_FONT_INFO2) {
            add_font_info_fields(companion, &mut metadata);
        }
        for field in crate::info::describe(companion) {
            if matches!(
                field.name.as_str(),
                "Tag" | "Offset" | "Length" | "Error" | "Parse error" | "Character ID" | "Button ID" | "Font ID" | "Text ID"
            ) {
                continue;
            }
            metadata.insert(format!("{} {}", companion.name(), field.name), field.value);
        }
    }
    metadata
}

fn add_font_info_fields(tag: &Tag, metadata: &mut BTreeMap<String, String>) {
    let Some(&name_len) = tag.body.get(2) else { return };
    let Some((&flags, mut table)) = tag.body.get(3 + usize::from(name_len)..).and_then(|rest| rest.split_first()) else { return };
    let label = tag.name();
    if tag.code == code::DEFINE_FONT_INFO2 {
        let Some((&language, rest)) = table.split_first() else { return };
        metadata.insert(format!("{label} Language code"), language.to_string());
        table = rest;
    }
    let width = if flags & 1 == 0 { 1 } else { 2 };
    let preview = table.chunks_exact(width).take(16).map(|bytes| {
        let code = if width == 1 { u16::from(bytes[0]) } else { u16::from_le_bytes([bytes[0], bytes[1]]) };
        format!("U+{code:04X}")
    }).collect::<Vec<_>>().join(", ");
    let value = if table.len() > width * 16 {
        let mut hash = Sha256::new();
        hash.update(table);
        format!("{preview}, … ({} codes, SHA-256 {})", table.len() / width, hex_digest(hash))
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

fn add_root_frames(swf: &Swf, index: &mut SideIndex, order: &mut usize) {
    let mut hasher = Sha256::new();
    hasher.update(b"frame timeline");
    let bytes = hash_timeline(&mut hasher, &swf.timeline, swf.header.version);
    let mut metadata = BTreeMap::new();
    metadata.insert("frame count".to_string(), swf.timeline.frame_count().to_string());
    *order += 1;
    index.unnamed.push(AssetEntry {
        kind: Kind::Frames,
        id: None,
        name: None,
        sha256: hex_digest(hasher),
        bytes,
        metadata,
        text: None,
        order: *order,
    });
}

/// Streamed sounds have no character id. Each stream head plus its same-timeline stream
/// blocks is one synthetic, ordinal-keyed asset.
fn add_stream_sounds(swf: &Swf, index: &mut SideIndex, order: &mut usize) {
    fn visit(timeline: &Timeline, index: &mut SideIndex, order: &mut usize, counter: &mut usize) {
        for (position, tag) in timeline.tags.iter().enumerate() {
            if let Some(sprite) = &tag.sprite {
                visit(sprite, index, order, counter);
            }
            let head = matches!(tag.code, code::SOUND_STREAM_HEAD | code::SOUND_STREAM_HEAD2);
            if !head {
                continue;
            }
            let mut hasher = Sha256::new();
            update_framed(&mut hasher, tag.code, &tag.body);
            let mut bytes = tag.body.len();
            for block in timeline.tags[position + 1..].iter() {
                if matches!(block.code, code::SOUND_STREAM_HEAD | code::SOUND_STREAM_HEAD2) {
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
                metadata: metadata_fields(tag, &[]),
                text: None,
                order: *order,
            };
            index.named.entry((Kind::Sounds, name)).or_default().push(entry);
        }
    }
    visit(&swf.timeline, index, order, &mut 0);
}

// ---------------------------------------------------------------------------
// Canonical timeline hashing

/// Reference-bearing, timeline-level tags, independent of every `Kind`: these ids have to be
/// aligned through the asset pairing even when the referenced kind is filtered out of the
/// report, or a synchronized renumbering reports every timeline as modified.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct TimelineRecord {
    tag_code: u16,
    body: Vec<u8>,
    rewrite: Option<(usize, usize, u32)>,
}


fn timeline_reference(tag_code: u16) -> bool {
    matches!(
        tag_code,
        code::PLACE_OBJECT
            | code::PLACE_OBJECT2
            | code::PLACE_OBJECT3
            | code::PLACE_OBJECT4
            | code::REMOVE_OBJECT
            | code::START_SOUND
            | code::VIDEO_FRAME
            | code::NAME_CHARACTER
    )
}

/// Character reference byte offset inside a relevant tag's body: `Some(offset)` when the tag
/// carries a plain leading id (PlaceObject1's and RemoveObject's, StartSound's, VideoFrame
/// stream id, NameCharacter's), `None` when the id sits behind a variable-length field
/// (PlaceObject2/3/4, resolved in `place_reference`).
fn leading_reference(tag_code: u16) -> bool {
    matches!(
        tag_code,
        code::PLACE_OBJECT | code::REMOVE_OBJECT | code::START_SOUND | code::VIDEO_FRAME | code::NAME_CHARACTER
    )
}

/// The placed/sound/stream character reference of a PlaceObject2/3/4, with the byte range it
/// occupies. The id follows the optional ClassName string (PlaceObject3/4), so the placement
/// is parsed rather than offset by a constant; a placement that fails to parse keeps its raw
/// bytes and simply does not participate in alignment.
fn place_reference(tag: &Tag, _version: u8) -> Option<(usize, usize, u16)> {
    let po3 = matches!(tag.code, code::PLACE_OBJECT3 | code::PLACE_OBJECT4);
    let mut r = Reader::new(&tag.body);
    let f1 = r.u8().ok()?;
    let f2 = if po3 { r.u8().ok()? } else { 0 };
    r.u16().ok()?; // depth
    if po3 && f2 & 0x08 != 0 {
        r.string().ok()?; // ClassName, variable length
    }
    if f1 & 0x02 == 0 {
        return None;
    }
    let start = r.pos();
    let id = r.u16().ok()?;
    Some((start, start + 2, id))
}

/// Rewrites one tag's character references to a framed, canonical form; `None` when the tag
/// carries no alignable reference, in which case the raw display body is hashed as written.
/// The canonical id is a full `u32` (pairings can exceed 65535 across both sides combined), so
/// it is hashed as a length-framed field instead of being written back into the original
/// two-byte slot: the tag body is never modified in place.
fn rewrite_reference(tag: &Tag, version: u8, side: Side, id_map: &IdMap) -> Option<(usize, usize, u32)> {
    if !timeline_reference(tag.code) {
        return None;
    }
    if leading_reference(tag.code) {
        if tag.body.len() >= 2 {
            let id = u16::from_le_bytes([tag.body[0], tag.body[1]]);
            return Some((0, 2, id_map.get(side, id).map_or(u32::from(id), |c| c.0)));
        }
        return None;
    }
    let (start, end, id) = place_reference(tag, version)?;
    Some((start, end, id_map.get(side, id).map_or(u32::from(id), |c| c.0)))
}

/// The reference-normalized records of one timeline, in tag order. Each reference is hashed as
/// an explicit 6-byte field (2-byte slot offset, 4-byte canonical value) so canonical ids and
/// raw ids can never alias by shifting across the boundary.
fn timeline_records(timeline: &Timeline, version: u8, side: Side, id_map: &IdMap) -> Vec<TimelineRecord> {
    let mut records = Vec::new();
    for tag in &timeline.tags {
        if !timeline_relevant(tag.code) {
            continue;
        }
        let mut body = timeline_tag_body(tag, version);
        let rewrite = rewrite_reference(tag, version, side, id_map);
        if let Some((slot, slot_end, _)) = rewrite {
            if let Some(field) = body.get_mut(slot..slot_end) {
                field.fill(0);
            }
        }
        records.push(TimelineRecord {
            tag_code: tag.code,
            body,
            rewrite,
        });
    }
    records
}

fn hash_records(hasher: &mut Sha256, records: &[TimelineRecord]) -> usize {
    let mut bytes = 0usize;
    for record in records {
        update_framed(hasher, record.tag_code, &record.body);
        match record.rewrite {
            Some((slot, slot_end, canonical)) => {
                // Frame the slot and the canonical value separately: a `u32` canonical id can
                // never be confused with raw body bytes, and equal pairings on both sides hash
                // equal regardless of their file ids.
                hasher.update(b"ref");
                hasher.update((slot as u64).to_le_bytes());
                hasher.update((slot_end as u64).to_le_bytes());
                hasher.update(canonical.to_le_bytes());
            }
            None => hasher.update(b"raw"),
        }
        bytes += record.body.len();
    }
    bytes
}

/// Compares the two root frame timelines and every sprite pair's timeline after reference
/// alignment. Sprite records are collected by walking each side once; a sprite pair whose
/// timelines differ after normalization is a `Frames`-keyed timeline change attached to the
/// sprite's own report key.
fn align_timelines(old: &Swf, new: &Swf, opts: &DiffOptions, report: &mut DiffReport, id_map: &IdMap) {
    if !includes(opts, DiffKind::Export(Kind::Frames)) && !includes(opts, DiffKind::Export(Kind::Sprites)) {
        return;
    }
    let compare_frames = includes(opts, DiffKind::Export(Kind::Frames));
    let compare_sprites = includes(opts, DiffKind::Export(Kind::Sprites));
    let mut old_sprites: BTreeMap<u16, &Tag> = BTreeMap::new();
    let mut new_sprites: BTreeMap<u16, &Tag> = BTreeMap::new();
    old.walk(|_, t| {
        if t.code == code::DEFINE_SPRITE && t.character_id().is_some() {
            old_sprites.entry(t.character_id().unwrap()).or_insert(t);
        }
    });
    new.walk(|_, t| {
        if t.code == code::DEFINE_SPRITE && t.character_id().is_some() {
            new_sprites.entry(t.character_id().unwrap()).or_insert(t);
        }
    });

    // Root frame timeline, only when frames are compared.
    if compare_frames {
        let old_records = timeline_records(&old.timeline, old.header.version, Side::Old, id_map);
        let new_records = timeline_records(&new.timeline, new.header.version, Side::New, id_map);
        if old_records != new_records {
            push_timeline_change(None, &old_records, &new_records, opts, report);
        }
    }

    // Sprite timelines: pairs first (any pairing direction), then single-sided sprites,
    // ordered deterministically by the canonical id map.
    let mut keys: Vec<u16> = old_sprites.keys().chain(new_sprites.keys()).copied().collect();
    keys.sort_by_key(|id| id_map.get(Side::Old, *id).or_else(|| id_map.get(Side::New, *id)).map_or(u32::MAX, |c| c.0));
    for id in keys {
        if !compare_sprites {
            break;
        }
        let (Some(a), Some(b)) = (old_sprites.get(&id), new_sprites.get(&id)) else {
            continue; // added/removed sprites are reported by the asset pass
        };
        let old_records = timeline_records(a.sprite.as_ref().unwrap_or(&a_fake_empty()), old.header.version, Side::Old, id_map);
        let new_records = timeline_records(b.sprite.as_ref().unwrap_or(&a_fake_empty()), new.header.version, Side::New, id_map);
        if old_records != new_records {
            push_timeline_change(Some(id), &old_records, &new_records, opts, report);
        }
    }
}

/// Placeholder for a sprite tag without a parsed sub-timeline: the empty timeline.
fn a_fake_empty() -> Timeline {
    Timeline {
        tags: Vec::new(),
        trailer: Vec::new(),
        has_end: true,
    }
}

fn push_timeline_change(id: Option<u16>, old_records: &[TimelineRecord], new_records: &[TimelineRecord], opts: &DiffOptions, report: &mut DiffReport) {
    let key = match id {
        Some(id) => format!("sprites:{id}"),
        None => "frames:root".to_string(),
    };
    if !matches_filter(opts, &key) {
        return;
    }
    let mut old_hasher = Sha256::new();
    old_hasher.update(b"frame timeline");
    let old_bytes = hash_records(&mut old_hasher, old_records);
    let mut new_hasher = Sha256::new();
    new_hasher.update(b"frame timeline");
    let new_bytes = hash_records(&mut new_hasher, new_records);
    report.assets.push(AssetDiff {
        kind: id.map_or(Kind::Frames, |_| Kind::Sprites),
        key,
        change: AssetChange::Modified {
            old_id: id,
            new_id: id,
            old_sha256: hex_digest(old_hasher),
            new_sha256: hex_digest(new_hasher),
            old_bytes,
            new_bytes,
            details: Vec::new(),
            text_hunks: Vec::new(),
        },
    });
    report.summary.modified += 1;
}

fn timeline_relevant(tag_code: u16) -> bool {
    matches!(
        tag_code,
        code::SHOW_FRAME
            | code::FRAME_LABEL
            | code::PLACE_OBJECT
            | code::PLACE_OBJECT2
            | code::PLACE_OBJECT3
            | code::PLACE_OBJECT4
            | code::REMOVE_OBJECT
            | code::REMOVE_OBJECT2
            | code::SET_BACKGROUND_COLOR
            | code::START_SOUND
            | code::START_SOUND2
            | code::SOUND_STREAM_HEAD
            | code::SOUND_STREAM_HEAD2
            | code::VIDEO_FRAME
            | code::DEFINE_SCENE_AND_FRAME_LABEL_DATA
            | code::NAME_CHARACTER
            | code::SET_TAB_INDEX
    )
}

fn hash_timeline(hasher: &mut Sha256, timeline: &Timeline, version: u8) -> usize {
    let mut bytes = 0usize;
    for tag in &timeline.tags {
        if !timeline_relevant(tag.code) {
            continue;
        }
        let body = timeline_tag_body(tag, version);
        update_framed(hasher, tag.code, &body);
        bytes += body.len();
    }
    bytes
}

/// Placement clip actions are script records, not display fields; remove their whole region
/// (including the 2-byte clip-actions reserved word) so an action edit or size change cannot
/// change a sprite/frame hash. PlaceObject4's AMF tail is display data and is preserved.
fn timeline_tag_body(tag: &Tag, version: u8) -> Vec<u8> {
    // Video frame bytes are handled by the `Movies` asset; only the stream id and timing
    // fields belong to the timeline identity.
    if tag.code == code::VIDEO_FRAME {
        return tag.body.get(..4).map(<[u8]>::to_vec).unwrap_or_else(|| tag.body.clone());
    }
    if !matches!(tag.code, code::PLACE_OBJECT2 | code::PLACE_OBJECT3 | code::PLACE_OBJECT4) {
        return tag.body.clone();
    }
    let Some((_, _, _, all_at)) = crate::action::scripts::clip_actions(tag, version) else {
        return tag.body.clone();
    };
    if all_at < 2 {
        return tag.body.clone();
    }
    let mut body = tag.body.clone();
    let amf_len = if tag.code == code::PLACE_OBJECT4 {
        crate::action::scripts::place_object_amf(tag, version).map_or(0, |data| data.len())
    } else {
        0
    };
    let end = body.len().saturating_sub(amf_len);
    let start = all_at - 2;
    if start < end {
        body.drain(start..end);
    }
    if !body.is_empty() {
        body[0] &= 0x7f;
    }
    body
}

// ---------------------------------------------------------------------------
// Alignment

fn align(old: SideIndex, new: SideIndex, opts: &DiffOptions, report: &mut DiffReport) {
    let mut old = old;
    let mut new = new;
    let named_keys: BTreeSet<(Kind, String)> = old.named.keys().chain(new.named.keys()).cloned().collect();
    for key in named_keys {
        let a = old.named.remove(&key).unwrap_or_default();
        let b = new.named.remove(&key).unwrap_or_default();
        align_named(key, a, b, opts, report);
    }
    align_unnamed(old.unnamed, new.unnamed, opts, report);
}

fn align_named(
    (kind, name): (Kind, String),
    mut old: Vec<AssetEntry>,
    mut new: Vec<AssetEntry>,
    opts: &DiffOptions,
    report: &mut DiffReport,
) {
    sort_entries(&mut old);
    sort_entries(&mut new);
    let mut ordinal = 0usize;

    // Same id first: an edited asset keeps its identity even when its payload changed.
    let mut old_left = Vec::new();
    for entry in old.drain(..) {
        if entry.id.is_some() {
            if let Some(position) = new.iter().position(|candidate| candidate.id == entry.id) {
                let other = new.remove(position);
                compare_pair(&entry, &other, Some(&name), kind, opts, report, ordinal);
                ordinal += 1;
                continue;
            }
        }
        old_left.push(entry);
    }
    // Then byte-identical payloads whose id moved: a cosmetic id shift.
    let mut old_rest = Vec::new();
    for entry in old_left {
        if let Some(position) = new.iter().position(|candidate| candidate.sha256 == entry.sha256) {
            let other = new.remove(position);
            compare_pair(&entry, &other, Some(&name), kind, opts, report, ordinal);
            ordinal += 1;
        } else {
            old_rest.push(entry);
        }
    }
    // Duplicate names with neither the id nor the bytes lining up: pair by stable order.
    for entry in old_rest {
        if new.is_empty() {
            record_removed(&entry, Some(&name), kind, opts, report, ordinal);
        } else {
            let other = new.remove(0);
            compare_pair(&entry, &other, Some(&name), kind, opts, report, ordinal);
            ordinal += 1;
        }
    }
    for entry in new {
        record_added(&entry, Some(&name), kind, opts, report, ordinal);
    }
}

fn align_unnamed(mut old: Vec<AssetEntry>, mut new: Vec<AssetEntry>, opts: &DiffOptions, report: &mut DiffReport) {
    let mut old_hash: BTreeMap<(Kind, String), Vec<AssetEntry>> = BTreeMap::new();
    let mut new_hash: BTreeMap<(Kind, String), Vec<AssetEntry>> = BTreeMap::new();
    for entry in old.drain(..) {
        old_hash.entry((entry.kind, entry.sha256.clone())).or_default().push(entry);
    }
    for entry in new.drain(..) {
        new_hash.entry((entry.kind, entry.sha256.clone())).or_default().push(entry);
    }
    let hash_keys: BTreeSet<(Kind, String)> = old_hash.keys().chain(new_hash.keys()).cloned().collect();
    let (mut old_left, mut new_left) = (Vec::new(), Vec::new());

    // Phase 1: identical character-id-stripped payloads, regardless of id.
    for key in hash_keys {
        let mut a = old_hash.remove(&key).unwrap_or_default();
        let mut b = new_hash.remove(&key).unwrap_or_default();
        sort_entries(&mut a);
        sort_entries(&mut b);
        let mut ordinal = 0usize;
        let mut a_left = Vec::new();
        for entry in a.drain(..) {
            // Prefer staying on the same id before pairing a duplicate by walk order.
            if entry.id.is_some() {
                if let Some(position) = b.iter().position(|candidate| candidate.id == entry.id) {
                    let other = b.remove(position);
                    compare_pair(&entry, &other, None, key.0, opts, report, ordinal);
                    ordinal += 1;
                    continue;
                }
            }
            a_left.push(entry);
        }
        for entry in a_left {
            if b.is_empty() {
                old_left.push(entry);
            } else {
                let other = b.remove(0);
                compare_pair(&entry, &other, None, key.0, opts, report, ordinal);
                ordinal += 1;
            }
        }
        new_left.extend(b);
    }

    // Phase 2: remaining assets with the same (Kind, id) are edits with differing payloads.
    let mut old_id: BTreeMap<(Kind, Option<u16>), Vec<AssetEntry>> = BTreeMap::new();
    let mut new_id: BTreeMap<(Kind, Option<u16>), Vec<AssetEntry>> = BTreeMap::new();
    for entry in old_left {
        old_id.entry((entry.kind, entry.id)).or_default().push(entry);
    }
    for entry in new_left {
        new_id.entry((entry.kind, entry.id)).or_default().push(entry);
    }
    let id_keys: BTreeSet<(Kind, Option<u16>)> = old_id.keys().chain(new_id.keys()).copied().collect();
    for key in id_keys {
        let mut a = old_id.remove(&key).unwrap_or_default();
        let mut b = new_id.remove(&key).unwrap_or_default();
        a.sort_by_key(|entry| entry.order);
        b.sort_by_key(|entry| entry.order);
        let mut ordinal = 0usize;
        for entry in a.drain(..) {
            if b.is_empty() {
                record_removed(&entry, None, key.0, opts, report, ordinal);
            } else {
                let other = b.remove(0);
                compare_pair(&entry, &other, None, key.0, opts, report, ordinal);
            }
            ordinal += 1;
        }
        for entry in b {
            record_added(&entry, None, key.0, opts, report, ordinal);
            ordinal += 1;
        }
    }
}

/// Outcome of pairing one logical asset across the two sides.
struct Paired {
    name: Option<String>,
    outcome: Outcome,
}

enum Outcome {
    /// Same asset on both sides, whether bytes, ids or both changed.
    Pair(Box<AssetEntry>, Box<AssetEntry>),
    Removed(Box<AssetEntry>),
    Added(Box<AssetEntry>),
}

/// A pairing decision shared by the named and unnamed alignment passes. Successful pairs get
/// one independently allocated `CanonicalId` each; the id mapping is what timeline reference
/// alignment consumes, so it must cover every indexed asset kind and ignore the caller's kind
/// filter (a filtered-out asset still renumbers).
fn pair_assets(old: &mut SideIndex, new: &mut SideIndex, opts: &DiffOptions, report: &mut DiffReport) -> IdMap {
    let mut id_map = IdMap::default();
    let mut paired = BTreeMap::new();
    let named_keys: BTreeSet<(Kind, String)> = old.named.keys().chain(new.named.keys()).cloned().collect();
    for (kind, name) in named_keys {
        let a = old.named.remove(&(kind, name.clone())).unwrap_or_default();
        let b = new.named.remove(&(kind, name.clone())).unwrap_or_default();
        let named = Some(name);
        pair_named((kind, String::new()), a, b, &named, &mut id_map, &mut paired);
    }
    pair_unnamed(std::mem::take(&mut old.unnamed), std::mem::take(&mut new.unnamed), &mut id_map, &mut paired);
    emit_assets(paired, opts, report);
    id_map
}

/// Records a pair in the id map. Ids move together: an id paired on one side is spent on both
/// sides even when its counterpart is synthetic (no id), so a cross-side reuse cannot alias.
fn record_pair(id_map: &mut IdMap, old: &AssetEntry, new: &AssetEntry, canonical: CanonicalId) {
    if let Some(id) = old.id {
        id_map.record(Side::Old, id, canonical);
    }
    if let Some(id) = new.id {
        id_map.record(Side::New, id, canonical);
    }
}

fn pair_named(
    (kind, _): (Kind, String),
    mut old: Vec<AssetEntry>,
    mut new: Vec<AssetEntry>,
    named: &Option<String>,
    id_map: &mut IdMap,
    paired: &mut BTreeMap<(Kind, usize, usize), Paired>,
) {
    sort_entries(&mut old);
    sort_entries(&mut new);

    // Same id first: an edited asset keeps its identity even when its payload changed.
    let mut old_left = Vec::new();
    for entry in old.drain(..) {
        if entry.id.is_some() {
            if let Some(position) = new.iter().position(|candidate| candidate.id == entry.id) {
                let other = new.remove(position);
                record_pair(id_map, &entry, &other, CanonicalId(entry_id_key(&entry)));
                push_pair(paired, kind, named, &entry, Some(other));
                continue;
            }
        }
        old_left.push(entry);
    }
    // Then byte-identical payloads whose id moved: a cosmetic id shift.
    let mut old_rest = Vec::new();
    for entry in old_left {
        if let Some(position) = new.iter().position(|candidate| candidate.sha256 == entry.sha256) {
            let other = new.remove(position);
            record_pair(id_map, &entry, &other, CanonicalId(entry_id_key(&entry)));
            push_pair(paired, kind, named, &entry, Some(other));
        } else {
            old_rest.push(entry);
        }
    }
    // Duplicate names with neither the id nor the bytes lining up: pair by stable order.
    for entry in old_rest {
        if new.is_empty() {
            push_side(paired, kind, named, One::Removed(Box::new(entry)));
        } else {
            let other = new.remove(0);
            record_pair(id_map, &entry, &other, CanonicalId(entry_id_key(&entry)));
            push_pair(paired, kind, named, &entry, Some(other));
        }
    }
    for entry in new {
        push_side(paired, kind, &None, One::Added(Box::new(entry)));
    }
}

/// A stable, deterministic pairing order key independent of file ids: kind ordinal, then the
/// entry's walk order.
fn entry_id_key(entry: &AssetEntry) -> u32 {
    entry.order as u32
}

/// One-side asset with its role: a single-sided entry is either removed (old only) or added
/// (new only). The walk order keys the report deterministically in both directions.
enum One {
    Removed(Box<AssetEntry>),
    Added(Box<AssetEntry>),
}

fn push_side(paired: &mut BTreeMap<(Kind, usize, usize), Paired>, kind: Kind, name: &Option<String>, side: One) {
    match side {
        One::Removed(entry) => {
            let entry = *entry;
            paired.insert((kind, entry.order, usize::MAX), Paired { name: name.clone(), outcome: Outcome::Removed(Box::new(entry)) });
        }
        One::Added(entry) => {
            let entry = *entry;
            paired.insert((kind, usize::MAX, entry.order), Paired { name: name.clone(), outcome: Outcome::Added(Box::new(entry)) });
        }
    }
}

fn push_pair(paired: &mut BTreeMap<(Kind, usize, usize), Paired>, kind: Kind, name: &Option<String>, old: &AssetEntry, new: Option<AssetEntry>) {
    match new {
        Some(new) => {
            let key = (kind, old.order, new.order);
            paired.insert(key, Paired { name: name.clone(), outcome: Outcome::Pair(Box::new(old.clone()), Box::new(new)) });
        }
        None => push_side(paired, kind, name, One::Removed(Box::new(old.clone()))),
    }
}

fn pair_unnamed(
    old: Vec<AssetEntry>,
    new: Vec<AssetEntry>,
    id_map: &mut IdMap,
    paired: &mut BTreeMap<(Kind, usize, usize), Paired>,
) {
    let mut old_hash: BTreeMap<(Kind, String), Vec<AssetEntry>> = BTreeMap::new();
    let mut new_hash: BTreeMap<(Kind, String), Vec<AssetEntry>> = BTreeMap::new();
    for entry in old {
        old_hash.entry((entry.kind, entry.sha256.clone())).or_default().push(entry);
    }
    for entry in new {
        new_hash.entry((entry.kind, entry.sha256.clone())).or_default().push(entry);
    }
    let hash_keys: BTreeSet<(Kind, String)> = old_hash.keys().chain(new_hash.keys()).cloned().collect();
    let (mut old_left, mut new_left) = (Vec::new(), Vec::new());

    // Phase 1: identical character-id-stripped payloads, regardless of id.
    for key in hash_keys {
        let mut a = old_hash.remove(&key).unwrap_or_default();
        let mut b = new_hash.remove(&key).unwrap_or_default();
        sort_entries(&mut a);
        sort_entries(&mut b);
        let mut a_left = Vec::new();
        for entry in a.drain(..) {
            // Prefer staying on the same id before pairing a duplicate by walk order.
            if entry.id.is_some() {
                if let Some(position) = b.iter().position(|candidate| candidate.id == entry.id) {
                    let other = b.remove(position);
                    record_pair(id_map, &entry, &other, CanonicalId(entry_id_key(&entry)));
                    push_pair(paired, key.0, &None, &entry, Some(other));
                    continue;
                }
            }
            a_left.push(entry);
        }
        for entry in a_left {
            if b.is_empty() {
                old_left.push(entry);
            } else {
                let other = b.remove(0);
                record_pair(id_map, &entry, &other, CanonicalId(entry_id_key(&entry)));
                push_pair(paired, key.0, &None, &entry, Some(other));
            }
        }
        new_left.extend(b);
    }

    // Phase 2: remaining assets with the same (Kind, id) are edits with differing payloads.
    let mut old_id: BTreeMap<(Kind, Option<u16>), Vec<AssetEntry>> = BTreeMap::new();
    let mut new_id: BTreeMap<(Kind, Option<u16>), Vec<AssetEntry>> = BTreeMap::new();
    for entry in old_left {
        old_id.entry((entry.kind, entry.id)).or_default().push(entry);
    }
    for entry in new_left {
        new_id.entry((entry.kind, entry.id)).or_default().push(entry);
    }
    let id_keys: BTreeSet<(Kind, Option<u16>)> = old_id.keys().chain(new_id.keys()).copied().collect();
    for key in id_keys {
        let mut a = old_id.remove(&key).unwrap_or_default();
        let mut b = new_id.remove(&key).unwrap_or_default();
        a.sort_by_key(|entry| entry.order);
        b.sort_by_key(|entry| entry.order);
        for entry in a.drain(..) {
            if b.is_empty() {
                push_side(paired, key.0, &None, One::Removed(Box::new(entry.clone())));
            } else {
                let other = b.remove(0);
                record_pair(id_map, &entry, &other, CanonicalId(entry_id_key(&entry)));
                push_pair(paired, key.0, &None, &entry, Some(other));
            }
        }
        for entry in b {
            push_side(paired, key.0, &None, One::Added(Box::new(entry.clone())));
        }
    }
}

/// `Added` needs a deterministic key with no old side: use the new entry's walk order.
fn emit_assets(paired: BTreeMap<(Kind, usize, usize), Paired>, opts: &DiffOptions, report: &mut DiffReport) {
    for ((kind, _, _), pair) in paired {
        if !includes(opts, DiffKind::Export(kind)) {
            continue;
        }
        let ordinal_base = 0;
        match pair.outcome {
            Outcome::Pair(old, new) => compare_pair(&old, &new, pair.name.as_deref(), kind, opts, report, ordinal_base),
            Outcome::Removed(entry) => record_removed(&entry, pair.name.as_deref(), kind, opts, report, ordinal_base),
            Outcome::Added(entry) => record_added(&entry, pair.name.as_deref(), kind, opts, report, ordinal_base),
        }
    }
}

fn sort_entries(entries: &mut [AssetEntry]) {
    entries.sort_by(|a, b| (a.id, a.order).cmp(&(b.id, b.order)));
}

/// Emits `Modified`, `IdShifted`, or nothing for a paired asset.
fn compare_pair(
    old: &AssetEntry,
    new: &AssetEntry,
    name: Option<&str>,
    kind: Kind,
    opts: &DiffOptions,
    report: &mut DiffReport,
    ordinal: usize,
) {
    if old.sha256 == new.sha256 {
        if old.id == new.id {
            return;
        }
        let (Some(old_id), Some(new_id)) = (old.id, new.id) else {
            return;
        };
        if !visible(opts, old, Some(new)) {
            return;
        }
        let key = display_key(name, kind, new.id, ordinal);
        record_id_shifted(kind, old_id, new_id, &new.sha256, key, opts, report);
        return;
    }
    if !visible(opts, old, Some(new)) {
        return;
    }
    let key = display_key(name, kind, new.id, ordinal);
    let details = field_changes(&old.metadata, &new.metadata);
    let text_hunks = match (&old.text, &new.text) {
        (Some(a), Some(b)) if a != b => diff_lines(a, b, opts.context_lines, None),
        _ => Vec::new(),
    };
    report.assets.push(AssetDiff {
        kind,
        key,
        change: AssetChange::Modified {
            old_id: old.id,
            new_id: new.id,
            old_sha256: old.sha256.clone(),
            new_sha256: new.sha256.clone(),
            old_bytes: old.bytes,
            new_bytes: new.bytes,
            details,
            text_hunks,
        },
    });
    report.summary.modified += 1;
}

fn record_id_shifted(kind: Kind, old_id: u16, new_id: u16, sha256: &str, key: String, opts: &DiffOptions, report: &mut DiffReport) {
    if opts.show_cosmetic {
        report.assets.push(AssetDiff {
            kind,
            key,
            change: AssetChange::IdShifted {
                old_id,
                new_id,
                sha256: sha256.to_string(),
            },
        });
        report.summary.modified += 1;
    } else {
        report.summary.cosmetic_suppressed += 1;
    }
}

fn record_removed(entry: &AssetEntry, name: Option<&str>, kind: Kind, opts: &DiffOptions, report: &mut DiffReport, ordinal: usize) {
    if !matches_filter(opts, &base_key(entry)) {
        return;
    }
    let key = display_key(name, kind, entry.id, ordinal);
    report.assets.push(AssetDiff {
        kind,
        key,
        change: AssetChange::Removed {
            old_id: entry.id,
            old_sha256: entry.sha256.clone(),
            old_bytes: entry.bytes,
        },
    });
    report.summary.removed += 1;
}

fn record_added(entry: &AssetEntry, name: Option<&str>, kind: Kind, opts: &DiffOptions, report: &mut DiffReport, ordinal: usize) {
    if !matches_filter(opts, &base_key(entry)) {
        return;
    }
    let key = display_key(name, kind, entry.id, ordinal);
    report.assets.push(AssetDiff {
        kind,
        key,
        change: AssetChange::Added {
            new_id: entry.id,
            new_sha256: entry.sha256.clone(),
            new_bytes: entry.bytes,
        },
    });
    report.summary.added += 1;
}

/// Whether either side of a pair passes the caller's asset-key filter.
fn visible(opts: &DiffOptions, old: &AssetEntry, new: Option<&AssetEntry>) -> bool {
    matches_filter(opts, &base_key(old)) || new.is_some_and(|new| matches_filter(opts, &base_key(new)))
}

fn base_key(entry: &AssetEntry) -> String {
    entry.name.clone().unwrap_or_else(|| match entry.id {
        Some(id) => format!("{}:{}", entry.kind.dir(), id),
        None => format!("{}:root", entry.kind.dir()),
    })
}

fn display_key(name: Option<&str>, kind: Kind, id: Option<u16>, ordinal: usize) -> String {
    let base = name.map_or_else(
        || match id {
            Some(id) => format!("{}:{}", kind.dir(), id),
            None => format!("{}:root", kind.dir()),
        },
        str::to_owned,
    );
    if ordinal == 0 {
        base
    } else {
        format!("{base} #{}", ordinal + 1)
    }
}

fn field_changes(old: &BTreeMap<String, String>, new: &BTreeMap<String, String>) -> Vec<FieldChange> {
    let keys: BTreeSet<&String> = old.keys().chain(new.keys()).collect();
    keys.into_iter()
        .filter_map(|field| {
            let old_value = old.get(field).cloned().unwrap_or_default();
            let new_value = new.get(field).cloned().unwrap_or_default();
            (old_value != new_value).then(|| FieldChange {
                field: field.clone(),
                old: old_value,
                new: new_value,
            })
        })
        .collect()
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
            assets: Vec::new(),
            scripts: Vec::new(),
            warnings: Vec::new(),
            incomplete: Vec::new(),
        }
    }

    fn run(old: &Swf, new: &Swf, opts: &DiffOptions) -> DiffReport {
        let mut report = report();
        diff_assets(old, new, opts, &mut report);
        report
    }

    #[test]
    fn header_and_named_binary_asset_changes() {
        let old = parsed(24.0, vec![binary(3, b"same"), binary(7, b"old bytes"), export_name(7, "payload")]);
        let new = parsed(30.0, vec![binary(4, b"same"), binary(8, b"new bytes"), export_name(8, "payload")]);
        let report = run(&old, &new, &DiffOptions::default());
        assert_eq!(report.header.len(), 1, "{report:#?}");
        assert_eq!((report.header[0].old.as_str(), report.header[0].new.as_str()), ("24", "30"));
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
        assert!(shown
            .assets
            .iter()
            .any(|asset| matches!(&asset.change, AssetChange::IdShifted { old_id: 3, new_id: 4, .. })));
        assert_eq!(shown.summary.modified, 2);
    }

    #[test]
    fn single_symbol_class_name_is_a_fallback_identity() {
        let old = parsed(24.0, vec![binary(3, b"old"), symbol_class(&[(3, "assets.Pic")])]);
        let new = parsed(24.0, vec![binary(9, b"new"), symbol_class(&[(9, "assets.Pic")])]);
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
        assert!(report.assets.iter().all(|asset| asset.kind != Kind::Sprites), "{report:#?}");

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
        assert!(report.assets.iter().all(|asset| asset.kind != Kind::Buttons), "{report:#?}");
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
        let old = parsed(24.0, vec![head(), Tag::new(code::SOUND_STREAM_BLOCK, b"a".to_vec())]);
        let new = parsed(24.0, vec![head(), Tag::new(code::SOUND_STREAM_BLOCK, b"longer".to_vec())]);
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
}
