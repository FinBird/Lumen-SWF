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

use crate::diff::util::diff_field_maps;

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
        pair_rekeyed_payloads(&mut outcomes, &mut stage_pairs);
        assign_stage_canonicals(stage_pairs, &mut next_canonical, &mut id_map, &mut outcomes);
    }

    // Sprites nest arbitrarily deep, so a sprite's digest depends on its children's canonical
    // pairing: one pass can pair a nested sprite against the wrong partner and poison every
    // ancestor hash above it. Instead of re-pairing the whole stage round after round, the
    // sprite buckets are ordered by their child-reference graph: acyclic buckets run once in
    // reverse topological order (every child's canonical id is final before the parent
    // normalizes against it), and only buckets inside a reference cycle keep iterating until
    // their pairing set settles or starts to oscillate. The stage 0-2 map and ordinal cursor
    // stay fixed (base_map/base_next); the final back-fill rebuilds canonical assignments from
    // the base so stale intermediate numbering cannot leak.
    let sprite_keys: Vec<(Kind, String)> = named_keys
        .iter()
        .filter(|(kind, _)| *kind == Kind::Sprites)
        .cloned()
        .collect();
    let base_map = id_map.clone();
    let base_next = next_canonical;
    // Bucket graph: one node per named sprite key plus one node for the unnamed sprite pool.
    // A node depends on another when any of its entries places the other's character id on
    // either side; the union across sides keeps the order input-swap-invariant.
    let unnamed_node = sprite_keys.len();
    let graph_nodes = sprite_keys.len() + 1;
    let mut deps: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); graph_nodes];
    let named_node_of = |side: &SideIndex<'_>, id: u16| -> Option<usize> {
        // A reference targets a sprite when the id carries a sprite definition with that
        // export name; duplicates share the bucket.
        side.named
            .iter()
            .position(|((kind, _), entries)| {
                *kind == Kind::Sprites && entries.iter().any(|e| e.id == Some(id))
            })
    };
    for (bucket, key) in sprite_keys.iter().enumerate() {
        for entry in old.named.get(key).map_or(&[][..], Vec::as_slice) {
            for child in sprite_references(entry.tag) {
                if let Some(node) = named_node_of(&old, child) {
                    deps[bucket].insert(node);
                }
            }
        }
        for entry in new.named.get(key).map_or(&[][..], Vec::as_slice) {
            for child in sprite_references(entry.tag) {
                if let Some(node) = named_node_of(&new, child) {
                    deps[bucket].insert(node);
                }
            }
        }
    }
    for entry in old_unnamed_by_stage[3].iter().chain(new_unnamed_by_stage[3].iter()) {
        for child in sprite_references(entry.tag) {
            if let Some(node) = named_node_of(&old, child).or_else(|| named_node_of(&new, child)) {
                deps[unnamed_node].insert(node);
            }
        }
    }
    // Named buckets also depend on the unnamed pool when they place an unnamed sprite.
    for (bucket, key) in sprite_keys.iter().enumerate() {
        for entry in old.named.get(key).map_or(&[][..], Vec::as_slice) {
            for child in sprite_references(entry.tag) {
                let named_somewhere = named_node_of(&old, child).is_some()
                    || named_node_of(&new, child).is_some();
                if !named_somewhere
                    && (old_unnamed_by_stage[3].iter().chain(new_unnamed_by_stage[3].iter()))
                        .any(|e| e.id == Some(child))
                {
                    deps[bucket].insert(unnamed_node);
                }
            }
        }
        for entry in new.named.get(key).map_or(&[][..], Vec::as_slice) {
            for child in sprite_references(entry.tag) {
                let named_somewhere = named_node_of(&old, child).is_some()
                    || named_node_of(&new, child).is_some();
                if !named_somewhere
                    && (old_unnamed_by_stage[3].iter().chain(new_unnamed_by_stage[3].iter()))
                        .any(|e| e.id == Some(child))
                {
                    deps[bucket].insert(unnamed_node);
                }
            }
        }
    }

    // Tarjan strongly connected components over the dependency graph. Components emitted in
    // reverse discovery order are in reverse topological order of dependencies: a component's
    // dependencies are always emitted before the component itself.
    struct Tarjan {
        deps: Vec<BTreeSet<usize>>,
        index: Vec<Option<u32>>,
        low: Vec<u32>,
        stack: Vec<usize>,
        on_stack: Vec<bool>,
        next: u32,
        components: Vec<Vec<usize>>,
    }
    impl Tarjan {
        fn push_component(&mut self, node: usize) {
            let mut component = Vec::new();
            while let Some(top) = self.stack.pop() {
                self.on_stack[top] = false;
                component.push(top);
                if top == node {
                    break;
                }
            }
            self.components.push(component);
        }
        fn connect(&mut self, node: usize) {
            self.index[node] = Some(self.next);
            self.low[node] = self.next;
            self.next += 1;
            self.stack.push(node);
            self.on_stack[node] = true;
            let deps = std::mem::take(&mut self.deps[node]);
            for dep in deps {
                match self.index[dep] {
                    None => {
                        self.connect(dep);
                        self.low[node] = self.low[node].min(self.low[dep]);
                    }
                    Some(dep_index) if self.on_stack[dep] => {
                        self.low[node] = self.low[node].min(dep_index);
                    }
                    _ => {}
                }
            }
            self.deps[node] = BTreeSet::new();
            if Some(self.low[node]) == self.index[node] {
                self.push_component(node);
            }
        }
    }
    let components = {
        let mut tarjan = Tarjan {
            deps,
            index: vec![None; graph_nodes],
            low: vec![0; graph_nodes],
            stack: Vec::new(),
            on_stack: vec![false; graph_nodes],
            next: 0,
            components: Vec::new(),
        };
        for node in 0..graph_nodes {
            if tarjan.index[node].is_none() {
                tarjan.connect(node);
            }
        }
        tarjan.components
    };

    let mut sprite_outcomes: Vec<Outcome<'a>> = Vec::new();
    // All pairings and canonical ids recorded so far; a component's rounds normalize against
    // this map and back-fill canonicals into it, so a settled component stays settled.
    let mut sprite_id_map = base_map.clone();
    // Historical pairing signatures per component for oscillation detection.
    let mut component_history: Vec<std::collections::BTreeSet<Vec<(String, String)>>> =
        vec![std::collections::BTreeSet::new(); components.len()];
    // Per-component settled pairings, kept separately so the cross-bucket rekey pass below
    // can splice in late-resolved renames.
    let mut all_pairs: Vec<(AssetEntry<'a>, AssetEntry<'a>)> = Vec::new();
    let mut all_leftovers: Vec<Outcome<'a>> = Vec::new();
    for (component_index, component) in components.iter().enumerate() {
        // The unnamed pool pairs all its sprites against each other in one shot; its
        // internal cycles are invisible to the bucket graph, so it always gets the
        // iterative budget.
        let cyclic = component.len() > 1 || component.contains(&unnamed_node);
        // Bounded iteration budget for cyclic components: each round either makes progress or
        // the history check below cuts an oscillation short. Two full sweeps of the component
        // (one round per member per sweep) bounds the work by the old fixpoint's per-round
        // cost while typically converging in one or two rounds.
        let rounds = if cyclic { 2 * component.len() + 2 } else { 1 };
        let mut component_outcomes: Vec<Outcome<'a>> = Vec::new();
        let mut component_pairs: Vec<(AssetEntry<'a>, AssetEntry<'a>)> = Vec::new();
        for _round in 0..rounds {
            // Normalize the component's buckets against the map as it stands, then pair them.
            for &node in component {
                if node == unnamed_node {
                    for e in &mut old_unnamed_by_stage[3] {
                        normalize_entry(e, old_version, Side::Old, &sprite_id_map);
                    }
                    for e in &mut new_unnamed_by_stage[3] {
                        normalize_entry(e, new_version, Side::New, &sprite_id_map);
                    }
                } else {
                    let key = &sprite_keys[node];
                    if let Some(entries) = old.named.get_mut(key) {
                        for e in entries {
                            normalize_entry(e, old_version, Side::Old, &sprite_id_map);
                        }
                    }
                    if let Some(entries) = new.named.get_mut(key) {
                        for e in entries {
                            normalize_entry(e, new_version, Side::New, &sprite_id_map);
                        }
                    }
                }
            }
            let mut round_outcomes = Vec::new();
            let mut round_pairs: Vec<(AssetEntry<'a>, AssetEntry<'a>)> = Vec::new();
            for &node in component {
                if node == unnamed_node {
                    let a_unnamed = old_unnamed_by_stage[3].clone();
                    let b_unnamed = new_unnamed_by_stage[3].clone();
                    if !a_unnamed.is_empty() || !b_unnamed.is_empty() {
                        pair_unnamed(a_unnamed, b_unnamed, &mut round_pairs, &mut round_outcomes);
                    }
                } else {
                    let key = &sprite_keys[node];
                    let a = old.named.get(key).cloned().unwrap_or_default();
                    let b = new.named.get(key).cloned().unwrap_or_default();
                    pair_named(a, b, &mut round_pairs, &mut round_outcomes);
                }
            }
            // NOTE: pair_rekeyed_payloads runs once globally after all components (below), not
            // here: an anonymous rename spans two buckets that can sit in different
            // components, and matching it per component would fold one-sided entries too
            // early and diverge from the whole-stage semantics.
            // Convergence on the pairing set (both sides' ids), as before; a repeat signature
            // means the component oscillates, and the settled set from the previous round is
            // the one to keep.
            let mut pair_key: Vec<(String, String)> = round_pairs
                .iter()
                .map(|(a, b)| {
                    (
                        a.id.map(|id| id.to_string()).unwrap_or_default(),
                        b.id.map(|id| id.to_string()).unwrap_or_default(),
                    )
                })
                .collect();
            pair_key.sort_unstable();
            let converged = component_history[component_index].contains(&pair_key);
            component_pairs = round_pairs;
            component_outcomes = round_outcomes;
            if !component_history[component_index].insert(pair_key) || converged {
                break;
            }
            // Between rounds the canonical ids this component assigned are stale: back-fill
            // them again from the map as it stood before this component ran, so the next
            // round's normalization reads consistent child ids.
            sprite_id_map = base_map.clone();
            for prior in &components[..component_index] {
                for &node in prior {
                    if node == unnamed_node {
                        for e in &mut old_unnamed_by_stage[3] {
                            normalize_entry(e, old_version, Side::Old, &sprite_id_map);
                        }
                        for e in &mut new_unnamed_by_stage[3] {
                            normalize_entry(e, new_version, Side::New, &sprite_id_map);
                        }
                    } else {
                        let key = &sprite_keys[node];
                        if let Some(entries) = old.named.get_mut(key) {
                            for e in entries {
                                normalize_entry(e, old_version, Side::Old, &sprite_id_map);
                            }
                        }
                        if let Some(entries) = new.named.get_mut(key) {
                            for e in entries {
                                normalize_entry(e, new_version, Side::New, &sprite_id_map);
                            }
                        }
                    }
                }
            }
            // Re-assign canonicals of the settled prior components into the restored map so
            // this component's rounds read the same child ids the previous rounds used.
            let mut reassign_next = base_next;
            let reassign_pairs = all_pairs.clone();
            assign_stage_canonicals(
                reassign_pairs,
                &mut reassign_next,
                &mut sprite_id_map,
                &mut Vec::new(),
            );
        }
        // Back-fill from the fixed base: drop this component's mappings, then re-assign
        // canonicals for exactly the settled pairing.
        let mut settled_map = base_map.clone();
        let mut settled_next = base_next;
        // Canonicals accumulate over components in emission order; replay all settled pairs
        // first, then this component's, so numbering stays deterministic across components.
        let mut replay_outcomes = Vec::new();
        assign_stage_canonicals(
            all_pairs.clone(),
            &mut settled_next,
            &mut settled_map,
            &mut replay_outcomes,
        );
        assign_stage_canonicals(
            component_pairs,
            &mut settled_next,
            &mut settled_map,
            &mut component_outcomes,
        );
        sprite_id_map = settled_map;
        let _ = replay_outcomes;
        // Split this component's outcomes into pairs and leftovers for the global rekey pass.
        for outcome in component_outcomes {
            match &outcome {
                Outcome::Pair(..) => sprite_outcomes.push(outcome),
                _ => all_leftovers.push(outcome),
            }
        }
    }
    // Cross-bucket rekey pass over every sprite bucket's leftovers at once: an anonymous
    // sprite that gains a symbol name pairs across two different buckets, which no single
    // component's pool can see. The resulting matches join the settled pairings.
    pair_rekeyed_payloads(&mut all_leftovers, &mut all_pairs);
    // The rekey pass can change pairings after children already hashed against the old ids.
    // Re-normalize and re-pair every bucket once against the final map; repeat until the
    // pairing set stops changing (bounded by the old fixpoint's argument, and a no-op in the
    // common case where the DAG pass already settled everything).
    let mut previous_pairs: Option<Vec<(String, String)>> = None;
    loop {
        let mut round_pairs: Vec<(AssetEntry<'a>, AssetEntry<'a>)> = Vec::new();
        let mut round_outcomes = Vec::new();
        for key in &sprite_keys {
            if let Some(entries) = old.named.get_mut(key) {
                for e in entries {
                    normalize_entry(e, old_version, Side::Old, &sprite_id_map);
                }
            }
            if let Some(entries) = new.named.get_mut(key) {
                for e in entries {
                    normalize_entry(e, new_version, Side::New, &sprite_id_map);
                }
            }
        }
        for e in &mut old_unnamed_by_stage[3] {
            normalize_entry(e, old_version, Side::Old, &sprite_id_map);
        }
        for e in &mut new_unnamed_by_stage[3] {
            normalize_entry(e, new_version, Side::New, &sprite_id_map);
        }
        for key in &sprite_keys {
            let a = old.named.get(key).cloned().unwrap_or_default();
            let b = new.named.get(key).cloned().unwrap_or_default();
            pair_named(a, b, &mut round_pairs, &mut round_outcomes);
        }
        let a_unnamed = old_unnamed_by_stage[3].clone();
        let b_unnamed = new_unnamed_by_stage[3].clone();
        if !a_unnamed.is_empty() || !b_unnamed.is_empty() {
            pair_unnamed(a_unnamed, b_unnamed, &mut round_pairs, &mut round_outcomes);
        }
        pair_rekeyed_payloads(&mut round_outcomes, &mut round_pairs);
        let mut pair_key: Vec<(String, String)> = round_pairs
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
        // Back-fill from the fixed base: drop the stage's mappings, then re-assign
        // canonicals for exactly the settled pairing.
        sprite_id_map = base_map.clone();
        let mut stage_next = base_next;
        assign_stage_canonicals(round_pairs, &mut stage_next, &mut sprite_id_map, &mut round_outcomes);
        let settled = converged;
        sprite_outcomes = round_outcomes;
        previous_pairs = Some(pair_key);
        if settled {
            break;
        }
    }
    id_map = sprite_id_map;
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
                    !opts.show_non_semantic
                        && a.name.is_none()
                        && b.name.is_none()
                        && a.id != b.id
                        && a.hash == b.hash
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

    // Then byte-identical payloads whose id moved: a non-semantic id shift.
    let mut new_by_hash: BTreeMap<String, VecDeque<usize>> = BTreeMap::new();
    let mut new_slots: Vec<Option<AssetEntry<'a>>> = Vec::with_capacity(new_mid.len());
    for (idx, entry) in new_mid.into_iter().enumerate() {
        new_by_hash
            .entry(entry.hash.clone())
            .or_default()
            .push_back(idx);
        new_slots.push(Some(entry));
    }
    let mut old_rest = Vec::new();
    for entry in old_left {
        if let Some(queue) = new_by_hash.get_mut(&entry.hash) {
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
            .entry((entry.kind, entry.hash.clone()))
            .or_default()
            .push(entry);
    }
    for entry in new {
        new_hash
            .entry((entry.kind, entry.hash.clone()))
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

/// Re-pairs the leftovers that no same-name, same-id or same-payload stage claimed but whose
/// payloads are byte identical: an asset that was anonymous on one side and carries a
/// symbol/export name on the other. Operates on the `Outcome::Removed` / `Outcome::Added`
/// halves `pair_named` and `pair_unnamed` produced, before `assign_stage_canonicals`, so both
/// halves of a match receive one `CanonicalId` and every composite referencing the asset hashes
/// the same on both sides (otherwise a purely renamed child would turn each of its parents
/// into a false `Modified`).
///
/// Leftovers are grouped by whether they carry a name, and only the groups that can be one
/// renamed asset meet: `old_named <-> new_unnamed`, `old_unnamed <-> new_named`, and
/// `old_unnamed <-> new_unnamed`. A named leftover only exists on one side (the same-name
/// stage already consumed both sides), so a `named <-> named` match between two *different*
/// names would be two distinct substitutions, not a rename; pairing it blind also consumed the
/// cross-boundary partner that an anonymous entry sorted behind it still needed.
///
/// Symmetric and deterministic: buckets are keyed by `(Kind, digest)`, so differently sized or
/// differently hashed assets can never meet; within a group entries are matched front-to-front
/// in `(id, walk order)` order, preferring an equal character id first, exactly like
/// `pair_unnamed`. Swapping the two inputs only swaps which half of a match is the old one.
pub(super) fn pair_rekeyed_payloads<'a>(
    outcomes: &mut Vec<Outcome<'a>>,
    stage_pairs: &mut Vec<(AssetEntry<'a>, AssetEntry<'a>)>,
) {
    let mut old_left: Vec<AssetEntry<'a>> = Vec::new();
    let mut new_left: Vec<AssetEntry<'a>> = Vec::new();
    for outcome in std::mem::take(outcomes) {
        match outcome {
            Outcome::Removed(entry) => old_left.push(*entry),
            Outcome::Added(entry) => new_left.push(*entry),
            paired => outcomes.push(paired),
        }
    }
    if old_left.is_empty() || new_left.is_empty() {
        outcomes.extend(old_left.into_iter().map(|entry| Outcome::Removed(Box::new(entry))));
        outcomes.extend(new_left.into_iter().map(|entry| Outcome::Added(Box::new(entry))));
        return;
    }

    let mut old_hash: BTreeMap<(Kind, String), Vec<AssetEntry<'a>>> = BTreeMap::new();
    for entry in old_left {
        old_hash
            .entry((entry.kind, entry.hash.clone()))
            .or_default()
            .push(entry);
    }
    let mut new_hash: BTreeMap<(Kind, String), Vec<AssetEntry<'a>>> = BTreeMap::new();
    for entry in new_left {
        new_hash
            .entry((entry.kind, entry.hash.clone()))
            .or_default()
            .push(entry);
    }
    let hash_keys: BTreeSet<(Kind, String)> =
        old_hash.keys().chain(new_hash.keys()).cloned().collect();
    for key in hash_keys {
        let mut a = old_hash.remove(&key).unwrap_or_default();
        let mut b = new_hash.remove(&key).unwrap_or_default();
        sort_entries(&mut a);
        sort_entries(&mut b);
        // Split each side by whether it carries a name; only the groups that can be one renamed
        // asset meet. The order is fixed so the result does not depend on which side is old.
        let mut a_named = Vec::new();
        let mut a_unnamed = Vec::new();
        for entry in a {
            match entry.name {
                Some(_) => a_named.push(entry),
                None => a_unnamed.push(entry),
            }
        }
        let mut b_named = Vec::new();
        let mut b_unnamed = Vec::new();
        for entry in b {
            match entry.name {
                Some(_) => b_named.push(entry),
                None => b_unnamed.push(entry),
            }
        }
        pair_leftovers(&mut a_named, &mut b_unnamed, stage_pairs);
        pair_leftovers(&mut a_unnamed, &mut b_named, stage_pairs);
        pair_leftovers(&mut a_unnamed, &mut b_unnamed, stage_pairs);

        // Anything no allowed group pair claimed stays one-sided.
        for left in a_named.into_iter().chain(a_unnamed) {
            outcomes.push(Outcome::Removed(Box::new(left)));
        }
        for right in b_named.into_iter().chain(b_unnamed) {
            outcomes.push(Outcome::Added(Box::new(right)));
        }
    }
}

/// Pairs the entries of two naming groups that may form one renamed asset: an equal character
/// id first, then front-to-front in the sorted `(id, walk order)` order. Matched entries are
/// removed from both vectors, so the callers can report whatever stays one-sided. The
/// front-to-front step pairs index `i` with index `i` on both sides, which is what keeps a
/// swapped old/new pair mirrored.
fn pair_leftovers<'a>(
    a: &mut Vec<AssetEntry<'a>>,
    b: &mut Vec<AssetEntry<'a>>,
    stage_pairs: &mut Vec<(AssetEntry<'a>, AssetEntry<'a>)>,
) {
    if a.is_empty() || b.is_empty() {
        return;
    }
    // A rename that kept the character id is the common case (a SymbolClass/ExportAssets
    // entry added to an already placed character), so an equal-id partner must not lose to
    // walk order while it is still available.
    let mut a_keep = Vec::with_capacity(a.len());
    for entry in std::mem::take(a) {
        if entry.id.is_some() {
            if let Some(idx) = b.iter().position(|other| other.id == entry.id) {
                let other = b.remove(idx);
                record_pair(stage_pairs, entry, other);
                continue;
            }
        }
        a_keep.push(entry);
    }
    *a = a_keep;

    let take = a.len().min(b.len());
    let a_rest = a.split_off(take);
    let b_rest = b.split_off(take);
    let a_front = std::mem::replace(a, a_rest);
    let b_front = std::mem::replace(b, b_rest);
    for (old, new) in a_front.into_iter().zip(b_front) {
        record_pair(stage_pairs, old, new);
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
    (entry.hash, entry.bytes) =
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

/// The character ids a sprite timeline places, in timeline order. The same extraction the
/// reference rewrite uses, minus the id-map resolution: the dependency graph is a property of
/// the tag bytes.
fn sprite_references(tag: &Tag) -> Vec<u16> {
    let Some(timeline) = &tag.sprite else {
        return Vec::new();
    };
    timeline
        .tags
        .iter()
        .filter(|tag| timeline_reference(tag.code))
        .filter_map(|tag| {
            if leading_reference(tag.code) {
                let id = u16::from_le_bytes(tag.body.get(..2)?.try_into().ok()?);
                Some(id)
            } else {
                place_reference(tag).map(|(_, _, id)| id)
            }
        })
        .collect()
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
    if old.hash == new.hash {
        // A rename must be decided before the id check: an anonymous asset that gained a
        // symbol name keeps its character id, so `old.id == new.id` would swallow the change.
        if old.name != new.name {
            record_renamed(kind, old, new, key, report);
            return;
        }
        if old.id == new.id {
            return;
        }
        let (Some(old_id), Some(new_id)) = (old.id, new.id) else {
            return;
        };
        record_id_shifted(kind, old_id, new_id, &new.hash, key, opts, report);
        return;
    }
    let old_meta = metadata_fields(old.tag, &old.companions);
    let new_meta = metadata_fields(new.tag, &new.companions);
    let details = diff_field_maps(&old_meta, &new_meta);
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
            old_hash: old.hash.clone(),
            new_hash: new.hash.clone(),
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
    hash: &str,
    key: String,
    opts: &DiffOptions,
    report: &mut DiffReport,
) {
    if opts.show_non_semantic {
        report.assets.push(AssetDiff {
            kind,
            key,
            change: AssetChange::IdShifted {
                old_id,
                new_id,
                hash: hash.to_string(),
            },
        });
        report.summary.modified += 1;
    } else {
        report.summary.non_semantic_suppressed += 1;
    }
}

/// Emits one `Renamed` entry for a pair whose payload is byte identical but whose key moved.
/// Both keys are kept because `key` alone is the new side's: a reader has to see what the asset
/// used to be addressed by to recognise the rename.
pub(super) fn record_renamed(
    kind: Kind,
    old: &AssetEntry<'_>,
    new: &AssetEntry<'_>,
    key: String,
    report: &mut DiffReport,
) {
    report.assets.push(AssetDiff {
        kind,
        key,
        change: AssetChange::Renamed {
            old_key: base_key(old),
            new_key: base_key(new),
            old_id: old.id,
            new_id: new.id,
            hash: new.hash.clone(),
            bytes: new.bytes,
        },
    });
    report.summary.renamed += 1;
}

pub(super) fn record_removed(entry: &AssetEntry<'_>, key: String, report: &mut DiffReport) {
    report.assets.push(AssetDiff {
        kind: entry.kind,
        key,
        change: AssetChange::Removed {
            old_id: entry.id,
            old_hash: entry.hash.clone(),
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
            new_hash: entry.hash.clone(),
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
