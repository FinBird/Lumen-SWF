//! Content hashing for asset identity.
//!
//! An asset's identity is its SHA-256 over the tag payload plus every companion tag that
//! belongs to it, with character IDs rewritten through [`IdMap`] first so a pure
//! renumbering cannot read as a payload change. Timeline-bearing assets (sprites, buttons,
//! root frames) additionally fold in the referenced records, which is why this module also
//! owns the timeline reference walk.

use std::collections::BTreeMap;

use sha2::{Digest, Sha256};

use crate::export::Kind;
use crate::io::Reader;
use crate::tags::{code, Tag, Timeline};
use crate::Swf;

use super::tag_slots::{button_slots, button_sound_slots, composite_slots};
use super::*;
use crate::diff::{includes, matches_filter, AssetChange, AssetDiff, DiffKind, DiffOptions, DiffReport};

pub(super) fn hash_with_companions(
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
pub(super) fn collect_companions<'a>(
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
pub(super) fn update_framed(hasher: &mut Sha256, label: u16, data: &[u8]) {
    hasher.update((label as u64).to_le_bytes());
    hasher.update((data.len() as u64).to_le_bytes());
    hasher.update(data);
}

#[allow(clippy::too_many_arguments)]
pub(super) fn hash_slice_with_slots(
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
pub(super) fn content_hash(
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
pub(super) fn sprite_hash(tag: &Tag, version: u8, references: Option<(Side, &IdMap)>) -> (String, usize) {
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
pub(super) fn button_hash(tag: &Tag, references: Option<(Side, &IdMap)>) -> (String, usize) {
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

pub(super) fn hex_digest(hasher: Sha256) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let digest = hasher.finalize();
    let mut buf = [0u8; 64];
    for (i, &byte) in digest.iter().enumerate() {
        buf[i * 2] = HEX[(byte >> 4) as usize];
        buf[i * 2 + 1] = HEX[(byte & 0x0f) as usize];
    }
    String::from_utf8(buf.to_vec()).unwrap()
}

/// Reference-bearing, timeline-level tags, independent of every `Kind`: these ids have to be
/// aligned through the asset pairing even when the referenced kind is filtered out of the
/// report, or a synchronized renumbering reports every timeline as modified.
#[derive(PartialEq, Eq)]
pub(super) enum ReferenceId {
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
pub(super) struct TimelineRecord {
    tag_code: u16,
    body: Vec<u8>,
    rewrite: Option<(usize, usize, ReferenceId)>,
}

pub(super) fn timeline_reference(tag_code: u16) -> bool {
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
pub(super) fn leading_reference(tag_code: u16) -> bool {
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
pub(super) fn place_reference(tag: &Tag) -> Option<(usize, usize, u16)> {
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
pub(super) fn rewrite_reference(tag: &Tag, side: Side, id_map: &IdMap) -> Option<(usize, usize, ReferenceId)> {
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

pub(super) fn timeline_records<'a>(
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

pub(super) fn hash_records(hasher: &mut Sha256, records: impl IntoIterator<Item = TimelineRecord>) -> usize {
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

pub(super) fn emit_root_frames(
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

pub(super) fn timeline_relevant(tag_code: u16) -> bool {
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
pub(super) fn timeline_tag_body(tag: &Tag, version: u8) -> Vec<u8> {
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
