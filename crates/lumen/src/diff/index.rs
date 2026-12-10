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

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use sha2::{Digest, Sha256};

use crate::export::Kind;
use crate::io::Reader;
use crate::names::Names;
use crate::render::Renderer;
use crate::tags::{code, Tag, Timeline};
use crate::types::{ColorTransform, Matrix, Rect};
use crate::Swf;

use super::line_diff::diff_lines;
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
                code::PLACE_OBJECT2 | code::PLACE_OBJECT3 | code::PLACE_OBJECT4 => {
                    if tag.body.first().is_some_and(|&f1| f1 & 0x80 != 0) {
                        return true;
                    }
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

fn hash_with_companions(
    (mut sha256, mut bytes): (String, usize),
    companions: &[&Tag],
    references: Option<(Side, &IdMap)>,
) -> (String, usize) {
    if !companions.is_empty() {
        let mut hasher = Sha256::new();
        hasher.update(sha256.as_bytes());
        // Id-only moves must not reorder or re-length the folded companion stream, so the
        // order key of a DefineButtonSound is its reference-canonicalized digest, never the
        // raw body bytes (a rewritten slot would otherwise sort differently across sides).
        let mut ordered: Vec<(u16, Vec<u8>, Option<String>)> = companions
            .iter()
            .map(|tag| {
                if tag.code == code::DEFINE_BUTTON_SOUND {
                    if let (Some((side, id_map)), Some(slots)) =
                        (references, button_sound_slots(tag))
                    {
                        let start = 2usize.min(tag.body.len());
                        let mut hashed = Sha256::new();
                        hashed.update((tag.code as u64).to_le_bytes());
                        hashed.update((tag.body.len().saturating_sub(start) as u64).to_le_bytes());
                        hash_slice_with_slots(
                            &mut hashed,
                            &tag.body,
                            start,
                            tag.body.len(),
                            &[],
                            &slots,
                            side,
                            id_map,
                        );
                        return (tag.code, tag.body[2..].to_vec(), Some(hex_digest(hashed)));
                    }
                }
                (tag.code, tag.body[2..].to_vec(), None)
            })
            .collect();
        ordered.sort_unstable_by(|a, b| {
            (a.0, a.2.as_deref().unwrap_or(""), &a.1).cmp(&(b.0, b.2.as_deref().unwrap_or(""), &b.1))
        });
        for (code, payload, digest) in ordered {
            match digest {
                Some(digest) => update_framed(&mut hasher, code, digest.as_bytes()),
                None => update_framed(&mut hasher, code, &payload),
            }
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
fn collect_companions<'a>(
    swf: &'a Swf,
    companions: &mut BTreeMap<u16, Vec<&'a Tag>>,
    orphans: &mut Vec<String>,
) {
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
    fn push<'a>(
        tl: &'a Timeline,
        companions: &mut BTreeMap<u16, Vec<&'a Tag>>,
        orphans: &mut Vec<String>,
    ) {
        for tag in &tl.tags {
            if companion(tag.code) {
                match tag.character_id() {
                    Some(id) => companions.entry(id).or_default().push(tag),
                    None => orphans.push(format!(
                        "{} at 0x{:x} has no character id",
                        tag.name(),
                        tag.offset
                    )),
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

#[allow(clippy::too_many_arguments)]
fn hash_slice_with_slots(
    hasher: &mut Sha256,
    body: &[u8],
    from: usize,
    to: usize,
    extra_zeros: &[(usize, usize)],
    slots: &[(usize, u16)],
    side: Side,
    id_map: &IdMap,
) {
    let mut zero_ranges: Vec<(usize, usize)> = Vec::with_capacity(extra_zeros.len() + slots.len());
    for &(s, e) in extra_zeros {
        if s >= from && e <= to && s < e {
            zero_ranges.push((s, e));
        }
    }
    for &(pos, _) in slots {
        if pos >= from && pos + 2 <= to {
            zero_ranges.push((pos, pos + 2));
        }
    }
    zero_ranges.sort_unstable();
    let mut cursor = from;
    for (s, e) in zero_ranges {
        if s > cursor {
            hasher.update(&body[cursor..s]);
        }
        if e > cursor {
            let zstart = s.max(cursor);
            for _ in zstart..e {
                hasher.update([0u8]);
            }
            cursor = e;
        }
    }
    if cursor < to {
        hasher.update(&body[cursor..to]);
    }
    // One length-framed slot stream per call: the explicit u64 slot count keeps the stream
    // self-delimiting when slots interleave with zeroed payload ranges. Reference domains:
    // 1 = resolved through the id map (canonical ordinal); for unpaired ids the domain comes
    // from `unpaired_domain` — 2 (Old) / 3 (New) when the id exists as a definition on at
    // least one side, and a shared placeholder 5 when it is defined on neither side, so two
    // movies with the same dangling reference hash identically.
    let active: Vec<&(usize, u16)> = slots
        .iter()
        .filter(|(pos, _)| *pos >= from && *pos + 2 <= to)
        .collect();
    hasher.update((active.len() as u64).to_le_bytes());
    for &(pos, id) in active {
        let (domain, resolved) = match id_map.get(side, id) {
            Some(CanonicalId(cid)) => (1u8, cid),
            None => (id_map.unpaired_domain(side, id), u32::from(id)),
        };
        hasher.update([domain]);
        hasher.update((pos as u64).to_le_bytes());
        hasher.update(resolved.to_le_bytes());
    }
}

/// Hash of the tag's payload with its own character id zeroed: an id-only move keeps the
/// same digest. Video stream payloads include the stream's `VideoFrame` data so frame payload
/// edits are visible. When `references` is `Some`, composite child character IDs are
/// canonicalized through `IdMap`.
fn content_hash(
    tag: &Tag,
    jpeg_tables: Option<&[u8]>,
    frames: &[(u16, &[u8])],
    references: Option<(Side, &IdMap)>,
) -> (String, usize) {
    let mut hasher = Sha256::new();
    let body = tag.body.as_slice();
    let id_offset = usize::from(tag.code == code::IGGY_EXTERNAL_IMAGE);
    let slots = references.and_then(|_| composite_slots(tag));
    hasher.update((tag.code as u64).to_le_bytes());
    hasher.update((body.len() as u64).to_le_bytes());
    if let (Some((side, id_map)), Some(slots)) = (references, slots.as_deref()) {
        let id_zero = if body.len() >= id_offset + 2 {
            [(id_offset, id_offset + 2)]
        } else {
            [(0, 0)]
        };
        hash_slice_with_slots(&mut hasher, body, 0, body.len(), &id_zero, slots, side, id_map);
    } else if body.len() >= id_offset + 2 {
        hasher.update(&body[..id_offset]);
        hasher.update([0u8, 0u8]);
        hasher.update(&body[id_offset + 2..]);
    } else {
        hasher.update(body);
    }
    if tag.code == code::DEFINE_BITS {
        if let Some(tables) = jpeg_tables {
            hasher.update((tables.len() as u64).to_le_bytes());
            hasher.update(tables);
        }
    }
    let mut bytes = body.len();
    if !frames.is_empty() {
        let mut ordered: Vec<&(u16, &[u8])> = frames.iter().collect();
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
fn sprite_hash(tag: &Tag, version: u8, references: Option<(Side, &IdMap)>) -> (String, usize) {
    let mut hasher = Sha256::new();
    let header_len = tag.body.len().min(4);
    hasher.update((tag.code as u64).to_le_bytes());
    hasher.update((header_len as u64).to_le_bytes());
    if header_len >= 2 {
        hasher.update([0u8, 0u8]);
        hasher.update(&tag.body[2..header_len]);
    } else {
        hasher.update(&tag.body[..header_len]);
    }
    let mut bytes = header_len;
    match &tag.sprite {
        Some(timeline) => {
            bytes += hash_records(&mut hasher, timeline_records(timeline, version, references))
        }
        None => {
            let rest = &tag.body[header_len..];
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
fn button_hash(tag: &Tag, references: Option<(Side, &IdMap)>) -> (String, usize) {
    let body = tag.body.as_slice();
    let end = if tag.code == code::DEFINE_BUTTON {
        crate::action::scripts::button_actions_start(tag).map_or(body.len(), |s| s.min(body.len()))
    } else if tag.code == code::DEFINE_BUTTON2 && body.len() >= 5 {
        let offset = u16::from_le_bytes([body[3], body[4]]) as usize;
        if offset > 0 {
            let offset_start = 3usize.saturating_add(offset);
            let condition_start = crate::action::scripts::button_conds(tag)
                .first()
                .map_or(offset_start, |&(_, _, start, _)| start.saturating_sub(4));
            condition_start.min(body.len())
        } else {
            body.len()
        }
    } else {
        body.len()
    };
    let mut zeros = [(0usize, 0usize); 2];
    let mut nzeros = 0usize;
    if end >= 2 {
        zeros[nzeros] = (0, 2);
        nzeros += 1;
    }
    if tag.code == code::DEFINE_BUTTON2 && end >= 5 {
        zeros[nzeros] = (3, 5);
        nzeros += 1;
    }
    let slots = references.and_then(|_| button_slots(tag, end));
    let mut hasher = Sha256::new();
    hasher.update((tag.code as u64).to_le_bytes());
    hasher.update((end as u64).to_le_bytes());
    if let (Some((side, id_map)), Some(slots)) = (references, slots.as_deref()) {
        hash_slice_with_slots(&mut hasher, body, 0, end, &zeros[..nzeros], slots, side, id_map);
    } else {
        hash_slice_with_slots(
            &mut hasher,
            body,
            0,
            end,
            &zeros[..nzeros],
            &[],
            Side::Old,
            &IdMap::default(),
        );
    }
    (hex_digest(hasher), end)
}

fn hex_digest(hasher: Sha256) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let digest = hasher.finalize();
    let mut buf = [0u8; 64];
    for (i, &byte) in digest.iter().enumerate() {
        buf[i * 2] = HEX[(byte >> 4) as usize];
        buf[i * 2 + 1] = HEX[(byte & 0x0f) as usize];
    }
    String::from_utf8(buf.to_vec()).unwrap()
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

// ---------------------------------------------------------------------------
// Canonical timeline hashing

/// Reference-bearing, timeline-level tags, independent of every `Kind`: these ids have to be
/// aligned through the asset pairing even when the referenced kind is filtered out of the
/// report, or a synchronized renumbering reports every timeline as modified.
#[derive(PartialEq, Eq)]
enum ReferenceId {
    Paired(CanonicalId),
    /// Unpaired while the id exists as a definition somewhere: side-specific so a deleted
    /// definition and its id-slot successor can never hash identically.
    UnpairedOld(u16),
    UnpairedNew(u16),
    /// Unpaired and defined on neither side: identical dangling reference, one shared
    /// placeholder domain on both sides.
    DanglingBoth(u16),
}

#[derive(PartialEq, Eq)]
struct TimelineRecord {
    tag_code: u16,
    body: Vec<u8>,
    rewrite: Option<(usize, usize, ReferenceId)>,
}

fn timeline_reference(tag_code: u16) -> bool {
    matches!(
        tag_code,
        code::FREE_CHARACTER
            | code::PLACE_OBJECT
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
/// carries a plain leading id (FreeCharacter's, PlaceObject1's and RemoveObject's, StartSound's,
/// VideoFrame stream id, NameCharacter's), `None` when the id sits behind a variable-length
/// field (PlaceObject2/3/4, resolved in `place_reference`).
fn leading_reference(tag_code: u16) -> bool {
    matches!(
        tag_code,
        code::FREE_CHARACTER
            | code::PLACE_OBJECT
            | code::REMOVE_OBJECT
            | code::START_SOUND
            | code::VIDEO_FRAME
            | code::NAME_CHARACTER
    )
}

/// The placed/sound/stream character reference of a PlaceObject2/3/4, with the byte range it
/// occupies. The id follows the optional ClassName string (PlaceObject3/4), so the placement
/// is parsed rather than offset by a constant; a placement that fails to parse keeps its raw
/// bytes and simply does not participate in alignment.
fn place_reference(tag: &Tag) -> Option<(usize, usize, u16)> {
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

/// Resolves the id in a reference-bearing tag without changing its two-byte slot.
fn rewrite_reference(tag: &Tag, side: Side, id_map: &IdMap) -> Option<(usize, usize, ReferenceId)> {
    if !timeline_reference(tag.code) {
        return None;
    }
    let (start, end, id) = if leading_reference(tag.code) {
        let id = u16::from_le_bytes(tag.body.get(..2)?.try_into().ok()?);
        (0, 2, id)
    } else {
        place_reference(tag)?
    };
    let reference = match id_map.get(side, id) {
        Some(canonical) => ReferenceId::Paired(canonical),
        None => match id_map.unpaired_domain(side, id) {
            2 => ReferenceId::UnpairedOld(id),
            3 => ReferenceId::UnpairedNew(id),
            _ => ReferenceId::DanglingBoth(id),
        },
    };
    Some((start, end, reference))
}

fn timeline_records<'a>(
    timeline: &'a Timeline,
    version: u8,
    references: Option<(Side, &'a IdMap)>,
) -> impl Iterator<Item = TimelineRecord> + 'a {
    timeline
        .tags
        .iter()
        .filter(|tag| timeline_relevant(tag.code))
        .map(move |tag| {
            let mut body = timeline_tag_body(tag, version);
            let rewrite =
                references.and_then(|(side, id_map)| rewrite_reference(tag, side, id_map));
            if let Some((slot, slot_end, _)) = &rewrite {
                if let Some(field) = body.get_mut(*slot..*slot_end) {
                    field.fill(0);
                }
            }
            TimelineRecord {
                tag_code: tag.code,
                body,
                rewrite,
            }
        })
}

fn hash_records(hasher: &mut Sha256, records: impl IntoIterator<Item = TimelineRecord>) -> usize {
    let mut bytes = 0usize;
    for record in records {
        update_framed(hasher, record.tag_code, &record.body);
        if let Some((slot, slot_end, reference)) = record.rewrite {
            let (domain, id) = match reference {
                ReferenceId::Paired(CanonicalId(id)) => (1u8, id),
                ReferenceId::UnpairedOld(id) => (2, u32::from(id)),
                ReferenceId::UnpairedNew(id) => (3, u32::from(id)),
                ReferenceId::DanglingBoth(id) => (5, u32::from(id)),
            };
            hasher.update([domain]);
            hasher.update((slot as u64).to_le_bytes());
            hasher.update((slot_end as u64).to_le_bytes());
            hasher.update(id.to_le_bytes());
        } else {
            hasher.update([0]);
        }
        bytes += record.body.len();
    }
    bytes
}

fn emit_root_frames(
    old: &Swf,
    new: &Swf,
    id_map: &IdMap,
    opts: &DiffOptions,
    report: &mut DiffReport,
) {
    let key = "frames:root";
    if !includes(opts, DiffKind::Export(Kind::Frames)) || !matches_filter(opts, key) {
        return;
    }
    let old_records: Vec<_> =
        timeline_records(&old.timeline, old.header.version, Some((Side::Old, id_map))).collect();
    let new_records: Vec<_> =
        timeline_records(&new.timeline, new.header.version, Some((Side::New, id_map))).collect();
    if old_records == new_records {
        return;
    }
    let mut old_hasher = Sha256::new();
    old_hasher.update(b"frame timeline");
    let old_bytes = hash_records(&mut old_hasher, old_records);
    let mut new_hasher = Sha256::new();
    new_hasher.update(b"frame timeline");
    let new_bytes = hash_records(&mut new_hasher, new_records);
    report.assets.push(AssetDiff {
        kind: Kind::Frames,
        key: key.to_string(),
        change: AssetChange::Modified {
            old_id: None,
            new_id: None,
            old_sha256: hex_digest(old_hasher),
            new_sha256: hex_digest(new_hasher),
            old_bytes,
            new_bytes,
            details: Vec::new(),
            text_hunks: Vec::new(),
            image: None,
        },
    });
    report.summary.modified += 1;
}

fn timeline_relevant(tag_code: u16) -> bool {
    matches!(
        tag_code,
        code::SHOW_FRAME
            | code::FREE_CHARACTER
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
            | code::VIDEO_FRAME
            | code::DEFINE_SCENE_AND_FRAME_LABEL_DATA
            | code::NAME_CHARACTER
            | code::SET_TAB_INDEX
    )
}

/// Placement clip actions are script records, not display fields; remove their whole region
/// (including the 2-byte clip-actions reserved word) so an action edit or size change cannot
/// change a sprite/frame hash. PlaceObject4's AMF tail is display data and is preserved.
fn timeline_tag_body(tag: &Tag, version: u8) -> Vec<u8> {
    // Video frame bytes are handled by the `Movies` asset; only the stream id and timing
    // fields belong to the timeline identity.
    if tag.code == code::VIDEO_FRAME {
        return tag
            .body
            .get(..4)
            .map(<[u8]>::to_vec)
            .unwrap_or_else(|| tag.body.clone());
    }
    if !matches!(
        tag.code,
        code::PLACE_OBJECT2 | code::PLACE_OBJECT3 | code::PLACE_OBJECT4
    ) {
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

/// A pairing outcome with its report key, assigned before output filters run.
struct Paired<'a> {
    key: String,
    outcome: Outcome<'a>,
}

enum Outcome<'a> {
    Pair(Box<AssetEntry<'a>>, Box<AssetEntry<'a>>),
    Removed(Box<AssetEntry<'a>>),
    Added(Box<AssetEntry<'a>>),
}

impl<'a> Outcome<'a> {
    fn order_key(&self) -> (Kind, usize, usize) {
        match self {
            Self::Pair(old, new) => (old.kind, old.order, new.order),
            Self::Removed(old) => (old.kind, old.order, usize::MAX),
            Self::Added(new) => (new.kind, usize::MAX, new.order),
        }
    }

    fn report_entry(&self) -> &AssetEntry<'a> {
        match self {
            Self::Pair(_, new) | Self::Added(new) => new,
            Self::Removed(old) => old,
        }
    }
}

fn stage_of(kind: Kind) -> u8 {
    match kind {
        Kind::Images | Kind::Sounds | Kind::BinaryData | Kind::Fonts | Kind::Movies => 0,
        Kind::Shapes | Kind::MorphShapes | Kind::Texts => 1,
        Kind::Buttons => 2,
        Kind::Sprites => 3,
        Kind::Frames | Kind::Scripts => 4,
    }
}

/// Pair every indexed asset kind in dependency stages so references resolve even when the
/// target is filtered out.
fn pair_assets<'a>(
    mut old: SideIndex<'a>,
    mut new: SideIndex<'a>,
    old_version: u8,
    new_version: u8,
    opts: &DiffOptions,
) -> (IdMap, Vec<Paired<'a>>) {
    let mut id_map = IdMap::default();
    let mut outcomes = Vec::new();
    let mut next_canonical: u32 = 0;

    let mut old_unnamed_by_stage: [Vec<AssetEntry<'a>>; 4] = Default::default();
    for entry in old.unnamed.drain(..) {
        let stage = usize::from(stage_of(entry.kind)).min(3);
        old_unnamed_by_stage[stage].push(entry);
    }
    let mut new_unnamed_by_stage: [Vec<AssetEntry<'a>>; 4] = Default::default();
    for entry in new.unnamed.drain(..) {
        let stage = usize::from(stage_of(entry.kind)).min(3);
        new_unnamed_by_stage[stage].push(entry);
    }

    let named_keys: Vec<(Kind, String)> = old
        .named
        .keys()
        .chain(new.named.keys())
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();

    // Definition existence is a property of the indexed files, not of pairing or report
    // filters: it decides which unpaired references share the placeholder domain. The unnamed
    // buckets were drained above, so read them from their per-stage staging arrays.
    for entries in old.named.values() {
        for e in entries {
            if let Some(id) = e.id {
                id_map.mark_defined(Side::Old, id);
            }
        }
    }
    for bucket in &old_unnamed_by_stage {
        for e in bucket {
            if let Some(id) = e.id {
                id_map.mark_defined(Side::Old, id);
            }
        }
    }
    for entries in new.named.values() {
        for e in entries {
            if let Some(id) = e.id {
                id_map.mark_defined(Side::New, id);
            }
        }
    }
    for bucket in &new_unnamed_by_stage {
        for e in bucket {
            if let Some(id) = e.id {
                id_map.mark_defined(Side::New, id);
            }
        }
    }
    let old_named_sprites: usize = named_keys
        .iter()
        .filter(|(kind, _)| *kind == Kind::Sprites)
        .map(|key| old.named.get(key).map_or(0, Vec::len))
        .sum();
    let new_named_sprites: usize = named_keys
        .iter()
        .filter(|(kind, _)| *kind == Kind::Sprites)
        .map(|key| new.named.get(key).map_or(0, Vec::len))
        .sum();

    for stage in 0u8..=2 {
        // Re-hash composite entries for stages >= 1 using child IDs resolved in earlier stages.
        if stage >= 1 {
            for key in &named_keys {
                if stage_of(key.0) == stage {
                    if let Some(entries) = old.named.get_mut(key) {
                        for e in entries {
                            normalize_entry(e, old_version, Side::Old, &id_map);
                        }
                    }
                    if let Some(entries) = new.named.get_mut(key) {
                        for e in entries {
                            normalize_entry(e, new_version, Side::New, &id_map);
                        }
                    }
                }
            }
            for e in &mut old_unnamed_by_stage[usize::from(stage)] {
                normalize_entry(e, old_version, Side::Old, &id_map);
            }
            for e in &mut new_unnamed_by_stage[usize::from(stage)] {
                normalize_entry(e, new_version, Side::New, &id_map);
            }
        }

        let mut stage_pairs: Vec<(AssetEntry<'a>, AssetEntry<'a>)> = Vec::new();
        for key in &named_keys {
            if stage_of(key.0) == stage {
                let a = old.named.remove(key).unwrap_or_default();
                let b = new.named.remove(key).unwrap_or_default();
                pair_named(a, b, &mut stage_pairs, &mut outcomes);
            }
        }
        let a_unnamed = std::mem::take(&mut old_unnamed_by_stage[usize::from(stage)]);
        let b_unnamed = std::mem::take(&mut new_unnamed_by_stage[usize::from(stage)]);
        if !a_unnamed.is_empty() || !b_unnamed.is_empty() {
            pair_unnamed(a_unnamed, b_unnamed, &mut stage_pairs, &mut outcomes);
        }
        assign_stage_canonicals(stage_pairs, &mut next_canonical, &mut id_map, &mut outcomes);
    }

    // Sprites nest arbitrarily deep, so a sprite's digest depends on its children's canonical
    // pairing: one pass can pair a nested sprite against the wrong partner and poison every
    // ancestor hash above it. Re-pair the whole sprite stage until the pairing set stops
    // changing. The stage 0-2 map and ordinal cursor stay fixed (base_map/base_next): each
    // round normalizes against the previous round's mapping, and the final back-fill rebuilds
    // canonical assignments from the base so stale intermediate numbering cannot leak.
    let sprite_keys: Vec<(Kind, String)> = named_keys
        .iter()
        .filter(|(kind, _)| *kind == Kind::Sprites)
        .cloned()
        .collect();
    let base_map = id_map.clone();
    let base_next = next_canonical;
    let mut sprite_outcomes: Vec<Outcome<'a>> = Vec::new();
    let rounds = old_named_sprites + new_named_sprites
        + old_unnamed_by_stage[3].len() + new_unnamed_by_stage[3].len();
    let mut previous_pairs: Option<Vec<(String, String)>> = None;
    for _round in 0..=rounds {
        // Normalize every sprite against the last round's map, then re-pair from scratch so a
        // partner chosen on a stale digest cannot survive into the final report.
        for key in &sprite_keys {
            if let Some(entries) = old.named.get_mut(key) {
                for e in entries {
                    normalize_entry(e, old_version, Side::Old, &id_map);
                }
            }
            if let Some(entries) = new.named.get_mut(key) {
                for e in entries {
                    normalize_entry(e, new_version, Side::New, &id_map);
                }
            }
        }
        for e in &mut old_unnamed_by_stage[3] {
            normalize_entry(e, old_version, Side::Old, &id_map);
        }
        for e in &mut new_unnamed_by_stage[3] {
            normalize_entry(e, new_version, Side::New, &id_map);
        }
        let mut round_outcomes = Vec::new();
        let mut stage_pairs: Vec<(AssetEntry<'a>, AssetEntry<'a>)> = Vec::new();
        for key in &sprite_keys {
            let a = old.named.get(key).cloned().unwrap_or_default();
            let b = new.named.get(key).cloned().unwrap_or_default();
            pair_named(a, b, &mut stage_pairs, &mut round_outcomes);
        }
        let a_unnamed = old_unnamed_by_stage[3].clone();
        let b_unnamed = new_unnamed_by_stage[3].clone();
        if !a_unnamed.is_empty() || !b_unnamed.is_empty() {
            pair_unnamed(a_unnamed, b_unnamed, &mut stage_pairs, &mut round_outcomes);
        }
        // Convergence is judged on the pairing itself (both sides' ids), not on hashes:
        // canonical ids are deterministic in the pairing, and digests settle one round after
        // the pairing does.
        let mut pair_key: Vec<(String, String)> = stage_pairs
            .iter()
            .map(|(a, b)| {
                (
                    a.id.map(|id| id.to_string()).unwrap_or_default(),
                    b.id.map(|id| id.to_string()).unwrap_or_default(),
                )
            })
            .collect();
        pair_key.sort_unstable();
        let converged = previous_pairs.as_deref() == Some(pair_key.as_slice());
        // Back-fill from the fixed base: drop this stage's mappings, then re-assign
        // canonicals for exactly the settled pairing.
        id_map = base_map.clone();
        next_canonical = base_next;
        assign_stage_canonicals(
            stage_pairs,
            &mut next_canonical,
            &mut id_map,
            &mut round_outcomes,
        );
        sprite_outcomes = round_outcomes;
        previous_pairs = Some(pair_key);
        if converged {
            break;
        }
    }
    outcomes.append(&mut sprite_outcomes);

    // Reserve ordinals for unchanged and filtered entries as well. New-only entries
    // follow the baseline entries, in new walk order. Skip ordinal consumption on
    // suppressed unnamed IdShifted entries so they never perturb Added/Removed keys.
    outcomes.sort_unstable_by_key(Outcome::order_key);
    let mut ordinals = BTreeMap::new();
    let paired = outcomes
        .into_iter()
        .map(|outcome| {
            let suppressed_unnamed_shift = match &outcome {
                Outcome::Pair(a, b) => {
                    !opts.show_cosmetic
                        && a.name.is_none()
                        && b.name.is_none()
                        && a.id != b.id
                        && a.sha256 == b.sha256
                }
                _ => false,
            };
            let entry = outcome.report_entry();
            let base = base_key(entry);
            let key = if suppressed_unnamed_shift {
                base
            } else {
                let ordinal = ordinals.entry((entry.kind, base.clone())).or_insert(0);
                *ordinal += 1;
                if *ordinal == 1 {
                    base
                } else {
                    format!("{base} #{}", *ordinal)
                }
            };
            Paired { key, outcome }
        })
        .collect();
    (id_map, paired)
}

/// Symmetric pair ordering key. Uses only round-stable fields (name, original file id, walk
/// order): the normalized digest changes between fixpoint rounds, and folding it in would
/// churn the canonical numbering forever.
fn entry_sym_key<'b>(e: &'b AssetEntry<'_>) -> (Kind, Option<&'b str>, Option<u16>, usize) {
    (e.kind, e.name.as_deref(), e.id, e.order)
}

/// Assigns `CanonicalId`s symmetrically from unordered pair keys so `diff(A, B)` and `diff(B, A)`
/// compute identical canonical hashes and AS2 sprite keys.
fn assign_stage_canonicals<'a>(
    mut stage_pairs: Vec<(AssetEntry<'a>, AssetEntry<'a>)>,
    next_canonical: &mut u32,
    id_map: &mut IdMap,
    outcomes: &mut Vec<Outcome<'a>>,
) {
    stage_pairs.sort_unstable_by(|(a1, b1), (a2, b2)| {
        let k1 = {
            let (ka, kb) = (entry_sym_key(a1), entry_sym_key(b1));
            if ka <= kb { (ka, kb) } else { (kb, ka) }
        };
        let k2 = {
            let (ka, kb) = (entry_sym_key(a2), entry_sym_key(b2));
            if ka <= kb { (ka, kb) } else { (kb, ka) }
        };
        k1.cmp(&k2)
    });
    for (old, new) in stage_pairs {
        let canonical = CanonicalId(*next_canonical);
        *next_canonical += 1;
        if let Some(id) = old.id {
            id_map.record(Side::Old, id, canonical);
        }
        if let Some(id) = new.id {
            id_map.record(Side::New, id, canonical);
        }
        outcomes.push(Outcome::Pair(Box::new(old), Box::new(new)));
    }
}

fn record_pair<'a>(
    stage_pairs: &mut Vec<(AssetEntry<'a>, AssetEntry<'a>)>,
    old: AssetEntry<'a>,
    new: AssetEntry<'a>,
) {
    stage_pairs.push((old, new));
}

fn pair_named<'a>(
    mut old: Vec<AssetEntry<'a>>,
    mut new: Vec<AssetEntry<'a>>,
    stage_pairs: &mut Vec<(AssetEntry<'a>, AssetEntry<'a>)>,
    paired: &mut Vec<Outcome<'a>>,
) {
    sort_entries(&mut old);
    sort_entries(&mut new);

    // Same id first (O(N + M) two-pointer merge on sorted entries): an edited asset keeps its
    // identity even when its payload changed.
    let mut old_left = Vec::new();
    let mut new_mid = Vec::new();
    let mut old_it = old.into_iter().peekable();
    let mut new_it = new.into_iter().peekable();
    while let (Some(a), Some(b)) = (old_it.peek(), new_it.peek()) {
        if a.id.is_some() && a.id == b.id {
            let a = old_it.next().unwrap();
            let b = new_it.next().unwrap();
            record_pair(stage_pairs, a, b);
        } else if a.id <= b.id {
            old_left.push(old_it.next().unwrap());
        } else {
            new_mid.push(new_it.next().unwrap());
        }
    }
    old_left.extend(old_it);
    new_mid.extend(new_it);

    // Then byte-identical payloads whose id moved: a cosmetic id shift.
    let mut new_by_hash: BTreeMap<String, VecDeque<usize>> = BTreeMap::new();
    let mut new_slots: Vec<Option<AssetEntry<'a>>> = Vec::with_capacity(new_mid.len());
    for (idx, entry) in new_mid.into_iter().enumerate() {
        new_by_hash
            .entry(entry.sha256.clone())
            .or_default()
            .push_back(idx);
        new_slots.push(Some(entry));
    }
    let mut old_rest = Vec::new();
    for entry in old_left {
        if let Some(queue) = new_by_hash.get_mut(&entry.sha256) {
            if let Some(idx) = queue.pop_front() {
                let other = new_slots[idx].take().unwrap();
                record_pair(stage_pairs, entry, other);
                continue;
            }
        }
        old_rest.push(entry);
    }

    // Duplicate names with neither the id nor the bytes lining up: pair by stable order.
    let mut new_rest: VecDeque<AssetEntry<'a>> = new_slots.into_iter().flatten().collect();
    for entry in old_rest {
        if let Some(other) = new_rest.pop_front() {
            record_pair(stage_pairs, entry, other);
        } else {
            paired.push(Outcome::Removed(Box::new(entry)));
        }
    }
    for entry in new_rest {
        paired.push(Outcome::Added(Box::new(entry)));
    }
}

fn pair_unnamed<'a>(
    old: Vec<AssetEntry<'a>>,
    new: Vec<AssetEntry<'a>>,
    stage_pairs: &mut Vec<(AssetEntry<'a>, AssetEntry<'a>)>,
    paired: &mut Vec<Outcome<'a>>,
) {
    let mut old_hash: BTreeMap<(Kind, String), Vec<_>> = BTreeMap::new();
    let mut new_hash: BTreeMap<(Kind, String), Vec<_>> = BTreeMap::new();
    for entry in old {
        old_hash
            .entry((entry.kind, entry.sha256.clone()))
            .or_default()
            .push(entry);
    }
    for entry in new {
        new_hash
            .entry((entry.kind, entry.sha256.clone()))
            .or_default()
            .push(entry);
    }
    let hash_keys: BTreeSet<(Kind, String)> =
        old_hash.keys().chain(new_hash.keys()).cloned().collect();
    let (mut old_left, mut new_left) = (Vec::new(), Vec::new());

    // Phase 1: identical character-id-stripped payloads, regardless of id.
    for key in hash_keys {
        let mut a = old_hash.remove(&key).unwrap_or_default();
        let mut b = new_hash.remove(&key).unwrap_or_default();
        sort_entries(&mut a);
        sort_entries(&mut b);
        let mut a_left = Vec::new();
        let mut b_rest = VecDeque::new();
        let mut a_it = a.into_iter().peekable();
        let mut b_it = b.into_iter().peekable();
        // Prefer staying on the same id before pairing a duplicate by walk order.
        while let (Some(ae), Some(be)) = (a_it.peek(), b_it.peek()) {
            if ae.id.is_some() && ae.id == be.id {
                let ae = a_it.next().unwrap();
                let be = b_it.next().unwrap();
                record_pair(stage_pairs, ae, be);
            } else if ae.id <= be.id {
                a_left.push(a_it.next().unwrap());
            } else {
                b_rest.push_back(b_it.next().unwrap());
            }
        }
        a_left.extend(a_it);
        b_rest.extend(b_it);

        for entry in a_left {
            if let Some(other) = b_rest.pop_front() {
                record_pair(stage_pairs, entry, other);
            } else {
                old_left.push(entry);
            }
        }
        new_left.extend(b_rest);
    }

    // Phase 2: remaining assets with the same (Kind, id) are edits with differing payloads.
    let mut old_id: BTreeMap<(Kind, Option<u16>), Vec<_>> = BTreeMap::new();
    let mut new_id: BTreeMap<(Kind, Option<u16>), Vec<_>> = BTreeMap::new();
    for entry in old_left {
        old_id
            .entry((entry.kind, entry.id))
            .or_default()
            .push(entry);
    }
    for entry in new_left {
        new_id
            .entry((entry.kind, entry.id))
            .or_default()
            .push(entry);
    }
    let id_keys: BTreeSet<(Kind, Option<u16>)> =
        old_id.keys().chain(new_id.keys()).copied().collect();
    for key in id_keys {
        let mut a = old_id.remove(&key).unwrap_or_default();
        let mut b = new_id.remove(&key).unwrap_or_default();
        a.sort_by_key(|entry| entry.order);
        b.sort_by_key(|entry| entry.order);
        let mut b = VecDeque::from(b);
        for entry in a {
            if let Some(other) = b.pop_front() {
                record_pair(stage_pairs, entry, other);
            } else {
                paired.push(Outcome::Removed(Box::new(entry)));
            }
        }
        for entry in b {
            paired.push(Outcome::Added(Box::new(entry)));
        }
    }
}

fn normalize_entry(entry: &mut AssetEntry<'_>, version: u8, side: Side, id_map: &IdMap) {
    let hash = match entry.kind {
        Kind::Sprites => {
            let has_refs = entry.tag.sprite.as_ref().is_some_and(|timeline| {
                timeline.tags.iter().any(|tag| timeline_reference(tag.code))
            });
            if !has_refs && entry.companions.is_empty() {
                return;
            }
            sprite_hash(entry.tag, version, Some((side, id_map)))
        }
        Kind::Buttons => button_hash(entry.tag, Some((side, id_map))),
        Kind::Shapes | Kind::MorphShapes | Kind::Texts => content_hash(
            entry.tag,
            entry.jpeg_tables,
            &entry.video_frames,
            Some((side, id_map)),
        ),
        _ => return,
    };
    (entry.sha256, entry.bytes) =
        hash_with_companions(hash, &entry.companions, Some((side, id_map)));
}

fn emit_assets<'a>(
    paired: Vec<Paired<'a>>,
    old_swf: &'a Swf,
    new_swf: &'a Swf,
    id_map: &IdMap,
    opts: &DiffOptions,
    report: &mut DiffReport,
) {
    let old_renderer = OnceCell::new();
    let new_renderer = OnceCell::new();
    let old_version = old_swf.header.version;
    let new_version = new_swf.header.version;

    for Paired { key, outcome } in paired {
        let entry = outcome.report_entry();
        let kind = entry.kind;
        if !includes(opts, DiffKind::Export(kind)) {
            continue;
        }
        if opts.filter.is_some()
            && !matches_filter(opts, &key)
            && !matches_filter(opts, &base_key(entry))
        {
            match &outcome {
                Outcome::Pair(old, _) if matches_filter(opts, &base_key(old)) => {}
                _ => continue,
            }
        }
        match outcome {
            Outcome::Pair(mut old, mut new) => {
                // Final normalization pass handles Button->Sprite and Sprite->Sprite references.
                if matches!(old.kind, Kind::Buttons | Kind::Sprites) {
                    normalize_entry(&mut old, old_version, Side::Old, id_map);
                    normalize_entry(&mut new, new_version, Side::New, id_map);
                }
                compare_pair(
                    &old,
                    &new,
                    key,
                    opts,
                    old_swf,
                    new_swf,
                    &old_renderer,
                    &new_renderer,
                    report,
                );
            }
            Outcome::Removed(mut old) => {
                if matches!(old.kind, Kind::Buttons | Kind::Sprites) {
                    normalize_entry(&mut old, old_version, Side::Old, id_map);
                }
                record_removed(&old, key, report);
            }
            Outcome::Added(mut new) => {
                if matches!(new.kind, Kind::Buttons | Kind::Sprites) {
                    normalize_entry(&mut new, new_version, Side::New, id_map);
                }
                record_added(&new, key, report);
            }
        }
    }
}

fn sort_entries(entries: &mut [AssetEntry<'_>]) {
    entries.sort_by_key(|entry| (entry.id, entry.order));
}

fn lazy_text_lines<'a>(
    entry: &AssetEntry<'a>,
    side: &str,
    swf: &'a Swf,
    cell: &OnceCell<Renderer<'a>>,
    warnings: &mut Vec<String>,
) -> Option<Vec<String>> {
    if !matches!(
        entry.tag.code,
        code::DEFINE_TEXT | code::DEFINE_TEXT2 | code::DEFINE_EDIT_TEXT
    ) {
        return None;
    }
    let renderer = cell.get_or_init(|| Renderer::new(swf));
    match text_lines(entry.tag, renderer) {
        Ok(lines) => Some(lines),
        Err(error) => {
            let path = entry
                .path
                .iter()
                .map(usize::to_string)
                .collect::<Vec<_>>()
                .join(".");
            warnings.push(format!(
                "{side} {path} {}: text unavailable: {error}",
                entry.tag.name()
            ));
            None
        }
    }
}

/// Emits `Modified`, `IdShifted`, or nothing for a paired asset.
#[allow(clippy::too_many_arguments)]
fn compare_pair<'a>(
    old: &AssetEntry<'a>,
    new: &AssetEntry<'a>,
    key: String,
    opts: &DiffOptions,
    old_swf: &'a Swf,
    new_swf: &'a Swf,
    old_renderer: &OnceCell<Renderer<'a>>,
    new_renderer: &OnceCell<Renderer<'a>>,
    report: &mut DiffReport,
) {
    let kind = old.kind;
    if old.sha256 == new.sha256 {
        if old.id == new.id {
            return;
        }
        let (Some(old_id), Some(new_id)) = (old.id, new.id) else {
            return;
        };
        record_id_shifted(kind, old_id, new_id, &new.sha256, key, opts, report);
        return;
    }
    let old_meta = metadata_fields(old.tag, &old.companions);
    let new_meta = metadata_fields(new.tag, &new.companions);
    let details = field_changes(&old_meta, &new_meta);
    let text_hunks = if opts.include_hunks {
        let old_text = lazy_text_lines(old, "old", old_swf, old_renderer, &mut report.warnings);
        let new_text = lazy_text_lines(new, "new", new_swf, new_renderer, &mut report.warnings);
        match (&old_text, &new_text) {
            (Some(a), Some(b)) if a != b => diff_lines(a, b, opts.context_lines, None),
            _ => Vec::new(),
        }
    } else {
        // Verdict-only run: no asset text is rendered or diffed.
        Vec::new()
    };
    // Decoding happens only here: the hashes differ, the asset is an image, and both sides
    // parsed. A format that cannot be decoded leaves the comparison out and warns instead
    // of failing the whole diff.
    let image = if kind == Kind::Images {
        match super::image::compare_images(old.tag, old.jpeg_tables, new.tag, new.jpeg_tables) {
            Ok(image) => Some(image),
            Err(error) => {
                report
                    .warnings
                    .push(format!("{key}: image pixels unavailable: {error}"));
                None
            }
        }
    } else {
        None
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
            image,
        },
    });
    report.summary.modified += 1;
}

fn record_id_shifted(
    kind: Kind,
    old_id: u16,
    new_id: u16,
    sha256: &str,
    key: String,
    opts: &DiffOptions,
    report: &mut DiffReport,
) {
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

fn record_removed(entry: &AssetEntry<'_>, key: String, report: &mut DiffReport) {
    report.assets.push(AssetDiff {
        kind: entry.kind,
        key,
        change: AssetChange::Removed {
            old_id: entry.id,
            old_sha256: entry.sha256.clone(),
            old_bytes: entry.bytes,
        },
    });
    report.summary.removed += 1;
}

fn record_added(entry: &AssetEntry<'_>, key: String, report: &mut DiffReport) {
    report.assets.push(AssetDiff {
        kind: entry.kind,
        key,
        change: AssetChange::Added {
            new_id: entry.id,
            new_sha256: entry.sha256.clone(),
            new_bytes: entry.bytes,
        },
    });
    report.summary.added += 1;
}

fn base_key(entry: &AssetEntry<'_>) -> String {
    entry.name.clone().unwrap_or_else(|| match entry.id {
        Some(id) => format!("{}:{}", entry.kind.dir(), id),
        None => format!("{}:root", entry.kind.dir()),
    })
}

fn field_changes(
    old: &BTreeMap<String, String>,
    new: &BTreeMap<String, String>,
) -> Vec<FieldChange> {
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

// ---------------------------------------------------------------------------
// Composite asset child character-ID slot extraction (bounds-checked)

fn composite_slots(tag: &Tag) -> Option<Vec<(usize, u16)>> {
    match tag.code {
        code::DEFINE_SHAPE
        | code::DEFINE_SHAPE2
        | code::DEFINE_SHAPE3
        | code::DEFINE_SHAPE4 => shape_slots(tag),
        code::DEFINE_MORPH_SHAPE | code::DEFINE_MORPH_SHAPE2 => morph_slots(tag),
        code::DEFINE_TEXT | code::DEFINE_TEXT2 | code::DEFINE_EDIT_TEXT => text_slots(tag),
        _ => None,
    }
}

fn read_fill_slot(
    r: &mut Reader,
    shape_num: u8,
    slots: &mut Vec<(usize, u16)>,
) -> crate::Result<()> {
    let kind = r.u8()?;
    let color_bytes = if shape_num >= 3 { 4 } else { 3 };
    match kind {
        0x00 => r.skip(color_bytes),
        0x10 | 0x12 | 0x13 => {
            Matrix::read(r)?;
            r.ub(2)?;
            r.ub(2)?;
            let n = r.ub(4)?;
            for _ in 0..n {
                r.skip(1 + color_bytes)?;
            }
            if kind == 0x13 {
                r.skip(2)?;
            }
            Ok(())
        }
        0x40..=0x43 => {
            let pos = r.pos();
            let id = r.u16()?;
            slots.push((pos, id));
            Matrix::read(r)?;
            Ok(())
        }
        _ => Err(crate::error::Error::Eof),
    }
}

fn read_styles_slots(
    r: &mut Reader,
    shape_num: u8,
    slots: &mut Vec<(usize, u16)>,
) -> crate::Result<()> {
    let color_bytes = if shape_num >= 3 { 4 } else { 3 };
    let mut n = r.u8()? as usize;
    if shape_num > 1 && n == 0xff {
        n = r.u16()? as usize;
    }
    for _ in 0..n {
        read_fill_slot(r, shape_num, slots)?;
    }
    let mut n = r.u8()? as usize;
    if n == 0xff {
        n = r.u16()? as usize;
    }
    for _ in 0..n {
        r.u16()?;
        if shape_num < 4 {
            r.skip(color_bytes)?;
        } else {
            r.ub(2)?;
            let join = r.ub(2)?;
            let has_fill = r.bit()?;
            r.ub(11)?;
            if join == 2 {
                r.u16()?;
            }
            if has_fill {
                read_fill_slot(r, shape_num, slots)?;
            } else {
                r.skip(4)?;
            }
        }
    }
    Ok(())
}

fn shape_slots(tag: &Tag) -> Option<Vec<(usize, u16)>> {
    let shape_num = crate::shape::shape_num(tag.code)?;
    let mut r = Reader::new(&tag.body);
    r.u16().ok()?;
    Rect::read(&mut r).ok()?;
    if shape_num == 4 {
        Rect::read(&mut r).ok()?;
        r.u8().ok()?;
    }
    let mut slots = Vec::new();
    read_styles_slots(&mut r, shape_num, &mut slots).ok()?;
    let mut fill_bits = r.ub(4).ok()?;
    let mut line_bits = r.ub(4).ok()?;
    loop {
        if r.bit().ok()? {
            if r.bit().ok()? {
                let n = r.ub(4).ok()? + 2;
                if r.bit().ok()? {
                    r.sb(n).ok()?;
                    r.sb(n).ok()?;
                } else {
                    r.bit().ok()?;
                    r.sb(n).ok()?;
                }
            } else {
                let n = r.ub(4).ok()? + 2;
                for _ in 0..4 {
                    r.sb(n).ok()?;
                }
            }
            continue;
        }
        let flags = r.ub(5).ok()?;
        if flags == 0 {
            break;
        }
        if flags & 1 != 0 {
            let n = r.ub(5).ok()?;
            r.sb(n).ok()?;
            r.sb(n).ok()?;
        }
        if flags & 2 != 0 {
            r.ub(fill_bits).ok()?;
        }
        if flags & 4 != 0 {
            r.ub(fill_bits).ok()?;
        }
        if flags & 8 != 0 {
            r.ub(line_bits).ok()?;
        }
        if flags & 16 != 0 {
            read_styles_slots(&mut r, shape_num, &mut slots).ok()?;
            fill_bits = r.ub(4).ok()?;
            line_bits = r.ub(4).ok()?;
        }
    }
    Some(slots)
}

fn read_morph_fill_slot(r: &mut Reader, slots: &mut Vec<(usize, u16)>) -> crate::Result<()> {
    let kind = r.u8()?;
    match kind {
        0x00 => r.skip(8),
        0x10 | 0x12 | 0x13 => {
            Matrix::read(r)?;
            Matrix::read(r)?;
            r.ub(2)?;
            r.ub(2)?;
            let n = r.ub(4)?;
            for _ in 0..n {
                r.skip(10)?;
            }
            if kind == 0x13 {
                r.skip(4)?;
            }
            Ok(())
        }
        0x40..=0x43 => {
            let pos = r.pos();
            let id = r.u16()?;
            slots.push((pos, id));
            Matrix::read(r)?;
            Matrix::read(r)?;
            Ok(())
        }
        _ => Err(crate::error::Error::Eof),
    }
}

fn morph_slots(tag: &Tag) -> Option<Vec<(usize, u16)>> {
    let version = match tag.code {
        code::DEFINE_MORPH_SHAPE => 1,
        code::DEFINE_MORPH_SHAPE2 => 2,
        _ => return None,
    };
    let mut r = Reader::new(&tag.body);
    r.u16().ok()?;
    Rect::read(&mut r).ok()?;
    Rect::read(&mut r).ok()?;
    if version == 2 {
        Rect::read(&mut r).ok()?;
        Rect::read(&mut r).ok()?;
        r.u8().ok()?;
    }
    r.u32().ok()?;
    let mut slots = Vec::new();
    let mut n = r.u8().ok()? as usize;
    if n == 0xff {
        n = r.u16().ok()? as usize;
    }
    for _ in 0..n {
        read_morph_fill_slot(&mut r, &mut slots).ok()?;
    }
    let mut n = r.u8().ok()? as usize;
    if n == 0xff {
        n = r.u16().ok()? as usize;
    }
    for _ in 0..n {
        r.skip(4).ok()?;
        if version == 1 {
            r.skip(8).ok()?;
        } else {
            r.ub(2).ok()?;
            let join = r.ub(2).ok()?;
            let has_fill = r.bit().ok()?;
            r.ub(11).ok()?;
            if join == 2 {
                r.u16().ok()?;
            }
            if has_fill {
                read_morph_fill_slot(&mut r, &mut slots).ok()?;
            } else {
                r.skip(8).ok()?;
            }
        }
    }
    Some(slots)
}

fn text_slots(tag: &Tag) -> Option<Vec<(usize, u16)>> {
    let mut r = Reader::new(&tag.body);
    if tag.code == code::DEFINE_EDIT_TEXT {
        r.u16().ok()?;
        Rect::read(&mut r).ok()?;
        let f1 = r.u8().ok()?;
        r.u8().ok()?;
        if f1 & 0x01 != 0 {
            let pos = r.pos();
            let id = r.u16().ok()?;
            return Some(vec![(pos, id)]);
        }
        return Some(Vec::new());
    }
    if tag.code != code::DEFINE_TEXT && tag.code != code::DEFINE_TEXT2 {
        return None;
    }
    r.u16().ok()?;
    Rect::read(&mut r).ok()?;
    Matrix::read(&mut r).ok()?;
    let glyph_bits = r.u8().ok()? as u32;
    let advance_bits = r.u8().ok()? as u32;
    if glyph_bits > 32 || advance_bits > 32 {
        return None;
    }
    let mut slots = Vec::new();
    loop {
        let flags = r.u8().ok()?;
        if flags == 0 {
            break;
        }
        if flags & 0x08 != 0 {
            let pos = r.pos();
            let id = r.u16().ok()?;
            slots.push((pos, id));
        }
        if flags & 0x04 != 0 {
            r.skip(if tag.code == code::DEFINE_TEXT2 { 4 } else { 3 })
                .ok()?;
        }
        if flags & 0x01 != 0 {
            r.skip(2).ok()?;
        }
        if flags & 0x02 != 0 {
            r.skip(2).ok()?;
        }
        if flags & 0x08 != 0 {
            r.u16().ok()?;
        }
        let count = r.u8().ok()?;
        for _ in 0..count {
            r.ub(glyph_bits).ok()?;
            r.sb(advance_bits).ok()?;
        }
        r.align();
    }
    Some(slots)
}

fn button_slots(tag: &Tag, limit: usize) -> Option<Vec<(usize, u16)>> {
    let v2 = match tag.code {
        code::DEFINE_BUTTON => false,
        code::DEFINE_BUTTON2 => true,
        _ => return None,
    };
    let mut r = Reader::new(&tag.body[..limit.min(tag.body.len())]);
    r.u16().ok()?;
    if v2 {
        r.u8().ok()?;
        r.u16().ok()?;
    }
    let mut slots = Vec::new();
    loop {
        let flags = r.u8().ok()?;
        if flags == 0 {
            break;
        }
        let pos = r.pos();
        let id = r.u16().ok()?;
        slots.push((pos, id));
        r.u16().ok()?;
        Matrix::read(&mut r).ok()?;
        if v2 {
            ColorTransform::read(&mut r, true).ok()?;
        }
        if flags & 0x10 != 0 {
            crate::filters::read_filter_list(&mut r).ok()?;
        }
        if flags & 0x20 != 0 {
            r.u8().ok()?;
        }
    }
    Some(slots)
}

fn button_sound_slots(tag: &Tag) -> Option<Vec<(usize, u16)>> {
    if tag.code != code::DEFINE_BUTTON_SOUND {
        return None;
    }
    let mut r = Reader::new(&tag.body);
    r.u16().ok()?;
    let mut slots = Vec::new();
    for _ in 0..4 {
        let pos = r.pos();
        let sound_id = r.u16().ok()?;
        if sound_id != 0 {
            slots.push((pos, sound_id));
            let flags = r.u8().ok()?;
            if flags & 0x01 != 0 {
                r.skip(4).ok()?;
            }
            if flags & 0x02 != 0 {
                r.skip(4).ok()?;
            }
            if flags & 0x04 != 0 {
                r.skip(2).ok()?;
            }
            if flags & 0x08 != 0 {
                let pts = r.u8().ok()? as usize;
                r.skip(pts * 8).ok()?;
            }
        }
    }
    Some(slots)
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
