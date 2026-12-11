//! Asset pairing and report emission.
//!
//! Pairing runs in stages: named assets by symbol, then unnamed assets by payload hash, then
//! by character ID, and finally by a single SymbolClass fallback. Every stage is reported as
//! an [`Outcome`] so the emitted [`AssetDiff`] list is deterministic and mirrors under a
//! swapped old/new pair.

use std::cell::OnceCell;
use std::collections::{BTreeMap, VecDeque};

use crate::export::Kind;
use crate::render::Renderer;

use super::*;
use crate::diff::line_diff::diff_lines;

/// A pairing outcome with its report key, assigned before output filters run.
pub(super) struct Paired<'a> {
    key: String,
    outcome: Outcome<'a>,
}

pub(super) enum Outcome<'a> {
    Pair(Box<AssetEntry<'a>>, Box<AssetEntry<'a>>),
    Removed(Box<AssetEntry<'a>>),
    Added(Box<AssetEntry<'a>>),
}

pub(super) fn stage_of(kind: Kind) -> u8 {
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
pub(super) fn pair_assets<'a>(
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
pub(super) fn entry_sym_key<'b>(e: &'b AssetEntry<'_>) -> (Kind, Option<&'b str>, Option<u16>, usize) {
    (e.kind, e.name.as_deref(), e.id, e.order)
}

/// Assigns `CanonicalId`s symmetrically from unordered pair keys so `diff(A, B)` and `diff(B, A)`
/// compute identical canonical hashes and AS2 sprite keys.
pub(super) fn assign_stage_canonicals<'a>(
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

pub(super) fn record_pair<'a>(
    stage_pairs: &mut Vec<(AssetEntry<'a>, AssetEntry<'a>)>,
    old: AssetEntry<'a>,
    new: AssetEntry<'a>,
) {
    stage_pairs.push((old, new));
}

pub(super) fn pair_named<'a>(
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

pub(super) fn pair_unnamed<'a>(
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

pub(super) fn normalize_entry(entry: &mut AssetEntry<'_>, version: u8, side: Side, id_map: &IdMap) {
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

pub(super) fn emit_assets<'a>(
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

pub(super) fn sort_entries(entries: &mut [AssetEntry<'_>]) {
    entries.sort_by_key(|entry| (entry.id, entry.order));
}

pub(super) fn lazy_text_lines<'a>(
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
pub(super) fn compare_pair<'a>(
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
        match crate::diff::image::compare_images(old.tag, old.jpeg_tables, new.tag, new.jpeg_tables) {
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

pub(super) fn record_id_shifted(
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

pub(super) fn record_removed(entry: &AssetEntry<'_>, key: String, report: &mut DiffReport) {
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

pub(super) fn record_added(entry: &AssetEntry<'_>, key: String, report: &mut DiffReport) {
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

pub(super) fn base_key(entry: &AssetEntry<'_>) -> String {
    entry.name.clone().unwrap_or_else(|| match entry.id {
        Some(id) => format!("{}:{}", entry.kind.dir(), id),
        None => format!("{}:root", entry.kind.dir()),
    })
}

pub(super) fn field_changes(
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
