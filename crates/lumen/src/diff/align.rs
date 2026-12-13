use std::collections::{BTreeMap, BTreeSet};

use rayon::prelude::*;
use rustc_hash::FxHashMap;

use super::hungarian::{HUNGARIAN_MAX_NODES, max_weight_matching};

/// Similarity reported for a rename locked by exact canonical pack bytes.
const EXACT_MATCH_BPS: u16 = 10_000;

#[derive(Default)]
pub(super) struct ScriptFingerprint {
    pub opcodes: FxHashMap<u16, usize>,
    pub constants: Vec<u128>,
    pub total_ops: usize,
    /// Canonical pack bytes used for exact identity matching. `None` or an empty
    /// vector never locks a rename; the bytes are only trusted when they are
    /// unique on both sides.
    pub exact: Option<Vec<u8>>,
    /// Canonical fingerprint of each pack unit. Only used to break similarity
    /// ties; `finalize` sorts them and the matcher treats the values as a
    /// multiset, so duplicates count and their order is irrelevant.
    pub units: Vec<u128>,
    /// Immediate/operand values kept out of the 6:4 constant bucket so that its
    /// historical similarity semantics stay intact. `finalize` sorts and dedups
    /// them; they only break ties between equal scores.
    pub immediates: Vec<u128>,
}

impl ScriptFingerprint {
    pub(super) fn finalize(&mut self) {
        self.total_ops = self.opcodes.values().sum();
        self.constants.sort_unstable();
        self.constants.dedup();
        self.immediates.sort_unstable();
        self.immediates.dedup();
        self.units.sort_unstable();
    }

    fn similarity(&self, other: &Self, threshold: u16) -> Option<u16> {
        #[inline]
        fn jaccard(overlap: usize, total: usize) -> u64 {
            (overlap as u64 * 10_000).checked_div(total as u64).unwrap_or(0)
        }
        // Exact Jaccard upper bound: overlap <= min(total_a, total_b), union >= max(total_a, total_b).
        let max_op_overlap = self.total_ops.min(other.total_ops);
        let max_op_total = self.total_ops + other.total_ops - max_op_overlap;
        let max_op_bps = jaccard(max_op_overlap, max_op_total);
        let max_const_overlap = self.constants.len().min(other.constants.len());
        let max_const_total = self.constants.len() + other.constants.len() - max_const_overlap;
        let max_score = if max_const_total == 0 {
            max_op_bps
        } else {
            (max_op_bps * 6 + jaccard(max_const_overlap, max_const_total) * 4) / 10
        };
        if (max_score as u16) < threshold {
            return None;
        }
        // Iterate over the smaller opcode map for O(min(|A|, |B|)).
        let (small, large) = if self.opcodes.len() <= other.opcodes.len() {
            (&self.opcodes, &other.opcodes)
        } else {
            (&other.opcodes, &self.opcodes)
        };
        let op_overlap: usize = small
            .iter()
            .map(|(op, &count)| count.min(*large.get(op).unwrap_or(&0)))
            .sum();
        if op_overlap == 0 {
            return None;
        }
        let op_total = self.total_ops + other.total_ops - op_overlap;
        let op_score = jaccard(op_overlap, op_total);
        let constant_overlap = sorted_intersection_count(&self.constants, &other.constants);
        let constant_total = self.constants.len() + other.constants.len() - constant_overlap;
        let score = if constant_total == 0 {
            op_score
        } else {
            (op_score * 6 + jaccard(constant_overlap, constant_total) * 4) / 10
        };
        let score = score as u16;
        (score >= threshold).then_some(score)
    }
}

fn sorted_intersection_count(a: &[u128], b: &[u128]) -> usize {
    let (mut i, mut j, mut count) = (0, 0, 0);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => i += 1,
            std::cmp::Ordering::Greater => j += 1,
            std::cmp::Ordering::Equal => {
                count += 1;
                i += 1;
                j += 1;
            }
        }
    }
    count
}

/// Shared proportion in basis points of two sorted multisets, symmetric in
/// `a` and `b`. Inputs must be sorted so the intersection is a linear merge.
fn hit_bps(a: &[u128], b: &[u128]) -> u16 {
    if a.is_empty() || b.is_empty() {
        return 0;
    }
    let common = sorted_intersection_count(a, b);
    ((common as u64 * 10_000) / a.len().max(b.len()) as u64) as u16
}

/// One scored old/new rename candidate. `old` and `new` index the caller's old/new key
/// lists; `score` is the real similarity in basis points, and `units`/`immediates` break
/// score ties (each compared descending). The position in the sorted candidate list is the
/// sequence number that drives the greedy pass and output order.
struct Candidate {
    old: usize,
    new: usize,
    score: u16,
    units: u16,
    immediates: u16,
}

/// Order key for a candidate pair that is invariant under swapping old/new:
/// the unordered `{a, b}`. The two sides passed to [`pair_renames`] are disjoint
/// key sets, so `(a, b)` and `(b, a)` can never both be candidates and the key
/// is unique per candidate. Ties left after this key are deterministic only.
fn mirrored_pair<'a, K: Ord>(a: &'a K, b: &'a K) -> (&'a K, &'a K) {
    if a <= b {
        (a, b)
    } else {
        (b, a)
    }
}

/// Resolve a digest bucket entry by its full canonical bytes.
///
/// The bucket digest is only a lookup hint: several distinct byte strings may
/// share a bucket, so this returns `None` unless exactly one entry in the
/// bucket has byte-for-byte equal content.
fn exact_index<'k, 'f, K>(features: &'f BTreeMap<&'k K, ScriptFingerprint>) -> BTreeMap<([u8; 32], &'f [u8]), Option<&'k K>> {
    let mut index = BTreeMap::new();
    for (&key, fingerprint) in features {
        if let Some(bytes) = fingerprint.exact.as_deref().filter(|bytes| !bytes.is_empty()) {
            index.entry((crate::digest::candidate(bytes), bytes))
                .and_modify(|found| *found = None)
                .or_insert(Some(key));
        }
    }
    index
}

fn pair_renames<'a, K: Ord + Sync>(
    old: &BTreeMap<&'a K, ScriptFingerprint>,
    new: &BTreeMap<&'a K, ScriptFingerprint>,
    threshold: u16,
    compatible: &(impl Fn(&K, &K) -> bool + Sync),
    parallel: bool,
) -> Vec<(&'a K, &'a K, u16)> {
    if threshold == 0 {
        return Vec::new();
    }
    let mut pairs = Vec::new();
    let mut exact_pairs = Vec::new();
    let mut locked_old = BTreeSet::new();
    let mut locked_new = BTreeSet::new();

    // The secondary byte key decides identity and bounds lookup cost even if all digests collide.
    let old_exact = exact_index(old);
    let new_exact = exact_index(new);
    for (key, old) in &old_exact {
        let (Some(a), Some(Some(b))) = (old, new_exact.get(key)) else { continue; };
        if compatible(a, b) {
            locked_old.insert(*a);
            locked_new.insert(*b);
            exact_pairs.push((*a, *b));
        }
    }
    // Emit the locked pairs under the swap-invariant key so the order mirrors too.
    exact_pairs.sort_unstable_by(|x, y| mirrored_pair(x.0, x.1).cmp(&mirrored_pair(y.0, y.1)));
    pairs.extend(exact_pairs.into_iter().map(|(a, b)| (a, b, EXACT_MATCH_BPS)));

    // Pass 2: similarity ranking over the unmatched remainder. `finalize` already sorted the
    // tie-break vectors (and deduplicated `immediates` and `constants`), so the matcher reads
    // them in place.
    let old_list: Vec<(&'a K, &ScriptFingerprint)> = old
        .iter()
        .map(|(&key, fingerprint)| (key, fingerprint))
        .filter(|&(key, _)| !locked_old.contains(key))
        .collect();
    let new_list: Vec<(&'a K, &ScriptFingerprint)> = new
        .iter()
        .map(|(&key, fingerprint)| (key, fingerprint))
        .filter(|&(key, _)| !locked_new.contains(key))
        .collect();

    // Vertex ids are positions in these ascending key lists; candidates store both ids so
    // every later step reads keys back through the lists instead of duplicating them.
    let old_keys: Vec<&'a K> = old_list.iter().map(|&(key, _)| key).collect();
    let new_keys: Vec<&'a K> = new_list.iter().map(|&(key, _)| key).collect();

    let score_row = |old_index: usize, entry: &(&'a K, &ScriptFingerprint)| {
        let (a, old_features) = *entry;
        let old_units = old_features.units.as_slice();
        let old_immediates = old_features.immediates.as_slice();
        let mut row: Vec<Candidate> = Vec::new();
        for (new_index, &(b, new_features)) in new_list.iter().enumerate() {
            if !compatible(a, b) {
                continue;
            }
            let Some(score) = old_features.similarity(new_features, threshold) else {
                continue;
            };
            let units = hit_bps(old_units, new_features.units.as_slice());
            let immediates = hit_bps(old_immediates, new_features.immediates.as_slice());
            row.push(Candidate {
                old: old_index,
                new: new_index,
                score,
                units,
                immediates,
            });
        }
        row
    };
    let parallel_rows = parallel && old_list.len() * new_list.len() >= 64;
    let mut candidates: Vec<Candidate> = if parallel_rows {
        old_list
            .par_iter()
            .enumerate()
            .flat_map_iter(|(old_index, entry)| score_row(old_index, entry))
            .collect()
    } else {
        old_list
            .iter()
            .enumerate()
            .flat_map(|(old_index, entry)| score_row(old_index, entry))
            .collect()
    };
    // Candidate order: real score first, then the tie-breakers, then the swap-invariant
    // unordered key pair, which is unique per candidate. The position in this list is the
    // candidate's sequence number; it drives the greedy pass and the output order but is
    // never part of the optimization objective.
    candidates.sort_unstable_by(|x, y| {
        y.score
            .cmp(&x.score)
            .then_with(|| y.units.cmp(&x.units))
            .then_with(|| y.immediates.cmp(&x.immediates))
            .then_with(|| {
                mirrored_pair(old_keys[x.old], new_keys[x.new])
                    .cmp(&mirrored_pair(old_keys[y.old], new_keys[y.new]))
            })
            .then_with(|| x.old.cmp(&y.old))
    });
    // Greedy marking over the candidate sequence: the first free edge wins. The marks feed
    // both the common no-improvement path and the oversized-component fallback.
    let mut used_old = vec![false; old_keys.len()];
    let mut used_new = vec![false; new_keys.len()];
    let mut greedy = vec![false; candidates.len()];
    for (edge_index, candidate) in candidates.iter().enumerate() {
        if used_old[candidate.old] || used_new[candidate.new] {
            continue;
        }
        used_old[candidate.old] = true;
        used_new[candidate.new] = true;
        greedy[edge_index] = true;
    }
    for (a, b, score) in hungarian_improvements(&candidates, &greedy, &old_keys, &new_keys) {
        pairs.push((a, b, score));
    }
    pairs
}

/// Re-solves each connected component of the full candidate graph with a maximum-weight
/// bipartite matching over the real candidate scores.
///
/// Components are vertex components of every scored candidate edge, so a rename the greedy
/// pass dropped still joins its endpoints and can gain a partner. A component that exceeds
/// [`HUNGARIAN_MAX_NODES`] on either side keeps its greedy assignment: the side counts are
/// known before a weight matrix or assignment is allocated, and only its greedy edges are
/// retained. A greedy assignment that already reaches the maximum total score — including a
/// tie — also stays greedy.
///
/// Deterministic and mirror-invariant: rows are the side owning the component's smallest
/// key; pairs are emitted component by component in minimum-key order, and in candidate
/// order within each component.
fn hungarian_improvements<'a, K: Ord>(
    candidates: &[Candidate],
    greedy: &[bool],
    old_keys: &[&'a K],
    new_keys: &[&'a K],
) -> Vec<(&'a K, &'a K, u16)> {
    if candidates.is_empty() {
        return Vec::new();
    }
    debug_assert_eq!(greedy.len(), candidates.len());
    // Vertex-indexed union-find: old vertices are positions in `old_keys`, new vertices are
    // offset by `old_keys.len()`. Path compression plus union by size keeps it near-linear.
    let old_len = old_keys.len();
    let vertices = old_len + new_keys.len();
    let mut parent: Vec<usize> = (0..vertices).collect();
    let mut size: Vec<usize> = vec![1; vertices];
    fn find(parent: &mut [usize], mut index: usize) -> usize {
        let mut root = index;
        while parent[root] != root {
            root = parent[root];
        }
        while parent[index] != root {
            let next = parent[index];
            parent[index] = root;
            index = next;
        }
        root
    }
    fn union(parent: &mut [usize], size: &mut [usize], left: usize, right: usize) {
        let (mut left, mut right) = (find(parent, left), find(parent, right));
        if left == right {
            return;
        }
        if size[left] < size[right] || (size[left] == size[right] && right < left) {
            std::mem::swap(&mut left, &mut right);
        }
        parent[right] = left;
        size[left] += size[right];
    }
    for candidate in candidates {
        union(
            &mut parent,
            &mut size,
            candidate.old,
            old_len + candidate.new,
        );
    }
    // One scan of each key list collects that component's nodes in ascending key order and
    // skips vertices with no candidate edge. Every candidate component is created by an old
    // vertex, so the new scan always finds its id.
    let mut root_component: Vec<usize> = vec![usize::MAX; vertices];
    let mut component_old: Vec<Vec<usize>> = Vec::new();
    let mut component_new: Vec<Vec<usize>> = Vec::new();
    for old_index in 0..old_len {
        let root = find(&mut parent, old_index);
        if size[root] == 1 {
            continue;
        }
        let id = if root_component[root] == usize::MAX {
            let id = component_old.len();
            root_component[root] = id;
            component_old.push(Vec::new());
            component_new.push(Vec::new());
            id
        } else {
            root_component[root]
        };
        component_old[id].push(old_index);
    }
    for new_index in 0..new_keys.len() {
        let root = find(&mut parent, old_len + new_index);
        if size[root] == 1 {
            continue;
        }
        let id = root_component[root];
        component_new[id].push(new_index);
    }
    let component_count = component_old.len();
    let min_key = |id: usize| {
        let old = old_keys[component_old[id][0]];
        let new = new_keys[component_new[id][0]];
        if old < new {
            old
        } else {
            new
        }
    };
    let mut order: Vec<usize> = (0..component_count).collect();
    order.sort_unstable_by(|&a, &b| min_key(a).cmp(min_key(b)));
    let oversized: Vec<bool> = (0..component_count)
        .map(|id| {
            component_old[id].len() > HUNGARIAN_MAX_NODES
                || component_new[id].len() > HUNGARIAN_MAX_NODES
        })
        .collect();
    let mut component_edges: Vec<Vec<usize>> = vec![Vec::new(); component_count];
    let mut component_out: Vec<Vec<(&'a K, &'a K, u16)>> = vec![Vec::new(); component_count];
    // One candidate-order scan buckets small components' edges for the solver and keeps only
    // greedy edges for oversized ones. Every bucket stays in candidate order.
    for (edge, candidate) in candidates.iter().enumerate() {
        let root = find(&mut parent, candidate.old);
        let id = root_component[root];
        if oversized[id] {
            if greedy[edge] {
                component_out[id].push((
                    old_keys[candidate.old],
                    new_keys[candidate.new],
                    candidate.score,
                ));
            }
        } else {
            component_edges[id].push(edge);
        }
    }
    let absent = usize::MAX;
    for &id in &order {
        if oversized[id] {
            continue;
        }
        let old_nodes = &component_old[id];
        let new_nodes = &component_new[id];
        let rows_are_old = old_keys[old_nodes[0]] < new_keys[new_nodes[0]];
        let (rows, cols) = if rows_are_old {
            (old_nodes.len(), new_nodes.len())
        } else {
            (new_nodes.len(), old_nodes.len())
        };
        debug_assert!(
            rows <= HUNGARIAN_MAX_NODES && cols <= HUNGARIAN_MAX_NODES,
            "the size guard must keep oversized components out of the solver"
        );
        let coords = |candidate: &Candidate| {
            let old_local = old_nodes
                .binary_search(&candidate.old)
                .expect("component old vertex");
            let new_local = new_nodes
                .binary_search(&candidate.new)
                .expect("component new vertex");
            if rows_are_old {
                (old_local, new_local)
            } else {
                (new_local, old_local)
            }
        };
        let mut weights = vec![vec![absent; cols]; rows];
        for &edge in &component_edges[id] {
            let candidate = &candidates[edge];
            let (row, col) = coords(candidate);
            weights[row][col] = candidate.score as usize;
        }
        let mut greedy_assignment = vec![None; rows];
        for &edge in &component_edges[id] {
            if !greedy[edge] {
                continue;
            }
            let (row, col) = coords(&candidates[edge]);
            greedy_assignment[row] = Some(col);
        }
        let better = max_weight_matching(&weights, absent)
            .expect("component size checked against HUNGARIAN_MAX_NODES");
        if total_score(&weights, absent, &better)
            <= total_score(&weights, absent, &greedy_assignment)
        {
            for &edge in &component_edges[id] {
                if greedy[edge] {
                    let candidate = &candidates[edge];
                    component_out[id].push((
                        old_keys[candidate.old],
                        new_keys[candidate.new],
                        candidate.score,
                    ));
                }
            }
            continue;
        }
        for &edge in &component_edges[id] {
            let candidate = &candidates[edge];
            let (row, col) = coords(candidate);
            if better[row] == Some(col) {
                component_out[id].push((
                    old_keys[candidate.old],
                    new_keys[candidate.new],
                    candidate.score,
                ));
            }
        }
    }
    let mut result = Vec::new();
    for id in order {
        result.append(&mut component_out[id]);
    }
    result
}

/// Sum of the assignment's real scores; an unmatched or forbidden cell adds nothing,
/// so the objective is purely the score sum with no count bonus.
fn total_score(weights: &[Vec<usize>], absent: usize, assignment: &[Option<usize>]) -> u128 {
    assignment
        .iter()
        .enumerate()
        .map(|(row, col)| {
            col.map(|col| weights[row][col])
                .filter(|&score| score != absent)
                .unwrap_or(0) as u128
        })
        .sum()
}

pub(super) enum Pair<'a, K> {
    Same(&'a K),
    Renamed(&'a K, &'a K, u16),
    Added(&'a K),
    Removed(&'a K),
}

fn build_fp_map<'a, K: Ord + Sync, V: Sync>(
    only: &BTreeSet<&'a K>,
    map: &'a BTreeMap<K, V>,
    parallel: bool,
    fp: &(impl Fn(&K, &V) -> ScriptFingerprint + Sync),
) -> BTreeMap<&'a K, ScriptFingerprint> {
    let keys: Vec<&'a K> = only.iter().copied().collect();
    let entries: Vec<_> = if parallel && keys.len() > 1 {
        keys.into_par_iter()
            .map(|k| {
                let mut f = fp(k, &map[k]);
                f.finalize();
                (k, f)
            })
            .collect()
    } else {
        keys.into_iter()
            .map(|k| {
                let mut f = fp(k, &map[k]);
                f.finalize();
                (k, f)
            })
            .collect()
    };
    entries.into_iter().collect()
}

pub(super) fn align<'a, K: Ord + Sync, V: Sync>(
    old: &'a BTreeMap<K, V>,
    new: &'a BTreeMap<K, V>,
    threshold: u16,
    parallel: bool,
    old_fingerprint: impl Fn(&K, &V) -> ScriptFingerprint + Sync,
    new_fingerprint: impl Fn(&K, &V) -> ScriptFingerprint + Sync,
    compatible: impl Fn(&K, &K) -> bool + Sync,
) -> Vec<Pair<'a, K>> {
    let mut pairs = Vec::new();
    let mut old_only: BTreeSet<_> = old.keys().filter(|k| !new.contains_key(*k)).collect();
    let mut new_only: BTreeSet<_> = new.keys().filter(|k| !old.contains_key(*k)).collect();
    pairs.extend(old.keys().filter(|k| new.contains_key(*k)).map(Pair::Same));
    if threshold > 0 && !old_only.is_empty() && !new_only.is_empty() {
        let (old_features, new_features) = if parallel {
            rayon::join(
                || build_fp_map(&old_only, old, parallel, &old_fingerprint),
                || build_fp_map(&new_only, new, parallel, &new_fingerprint),
            )
        } else {
            (
                build_fp_map(&old_only, old, parallel, &old_fingerprint),
                build_fp_map(&new_only, new, parallel, &new_fingerprint),
            )
        };
        for (a, b, score) in pair_renames(&old_features, &new_features, threshold, &compatible, parallel) {
            old_only.remove(a);
            new_only.remove(b);
            pairs.push(Pair::Renamed(a, b, score));
        }
    }
    pairs.extend(old_only.into_iter().map(Pair::Removed));
    pairs.extend(new_only.into_iter().map(Pair::Added));
    pairs
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fingerprint(
        opcodes: &[(u16, usize)],
        exact: Option<&[u8]>,
        units: &[u128],
    ) -> ScriptFingerprint {
        let mut f = ScriptFingerprint {
            opcodes: FxHashMap::from_iter(opcodes.iter().copied()),
            constants: Vec::new(),
            total_ops: 0,
            exact: exact.map(Vec::from),
            units: units.to_vec(),
            immediates: Vec::new(),
        };
        f.finalize();
        f
    }

    #[test]
    fn matches_by_score_then_lexicographic_key() {
        let fingerprint = || {
            let mut f = ScriptFingerprint {
                opcodes: FxHashMap::from_iter([(0x2c, 2), (0x47, 1)]),
                constants: vec![1],
                total_ops: 0,
                exact: None,
                units: Vec::new(),
                immediates: Vec::new(),
            };
            f.finalize();
            f
        };
        let old = BTreeMap::from([(&"old-a", fingerprint()), (&"old-b", fingerprint())]);
        let new = BTreeMap::from([(&"new-a", fingerprint()), (&"new-b", fingerprint())]);
        assert_eq!(
            pair_renames(&old, &new, 7500, &|_, _| true, false),
            [(&"old-a", &"new-a", 10_000), (&"old-b", &"new-b", 10_000)]
        );
        assert!(pair_renames(&old, &new, 0, &|_, _| true, false).is_empty());
    }

    #[test]
    fn exact_bytes_lock_unique_matches_before_similarity() {
        let old = BTreeMap::from([
            (&"A", fingerprint(&[(0x2c, 2)], Some(&[1]), &[])),
            (&"B", fingerprint(&[(0x47, 2)], Some(&[2]), &[])),
        ]);
        let new = BTreeMap::from([
            (&"C", fingerprint(&[(0x2c, 2)], Some(&[2]), &[])),
            (&"D", fingerprint(&[(0x47, 2)], Some(&[1]), &[])),
        ]);
        // Similarity alone would pair A->C and B->D; the exact bytes cross them.
        assert_eq!(
            pair_renames(&old, &new, 7500, &|_, _| true, false),
            [(&"A", &"D", 10_000), (&"B", &"C", 10_000)]
        );
        // The same run with the sides swapped mirrors the pairs.
        assert_eq!(
            pair_renames(&new, &old, 7500, &|_, _| true, false),
            [(&"D", &"A", 10_000), (&"C", &"B", 10_000)]
        );
        // Incompatible kinds keep the exact pair from locking.
        assert!(pair_renames(&old, &new, 7500, &|_, _| false, false).is_empty());
        // Threshold 0 disables exact locks too.
        assert!(pair_renames(&old, &new, 0, &|_, _| true, false).is_empty());
    }

    #[test]
    fn ambiguous_exact_bytes_fall_back_to_similarity() {
        // Two packs share canonical bytes, so the old side is not unique: no lock.
        let old = BTreeMap::from([
            (&"A", fingerprint(&[(0x2c, 2)], Some(&[9]), &[])),
            (&"B", fingerprint(&[(0x2c, 2)], Some(&[9]), &[])),
        ]);
        let new = BTreeMap::from([(&"C", fingerprint(&[(0x2c, 2)], Some(&[9]), &[]))]);
        assert_eq!(
            pair_renames(&old, &new, 7500, &|_, _| true, false),
            [(&"A", &"C", 10_000)]
        );
        assert_eq!(
            pair_renames(&new, &old, 7500, &|_, _| true, false),
            [(&"C", &"A", 10_000)]
        );

        // Empty markers never participate even though they compare equal.
        let old = BTreeMap::from([(&"A", fingerprint(&[(0x2c, 2)], Some(&[]), &[]))]);
        let new = BTreeMap::from([(&"C", fingerprint(&[(0x47, 2)], Some(&[]), &[]))]);
        assert!(pair_renames(&old, &new, 7500, &|_, _| true, false).is_empty());
        let old = BTreeMap::from([(&"A", fingerprint(&[(0x2c, 2)], None, &[]))]);
        let new = BTreeMap::from([(&"C", fingerprint(&[(0x47, 2)], None, &[]))]);
        assert!(pair_renames(&old, &new, 7500, &|_, _| true, false).is_empty());
    }

    #[test]
    fn equal_scores_tie_break_toward_shared_units() {
        let old = BTreeMap::from([
            (&"A", fingerprint(&[(0x2c, 2)], None, &[3, 4])),
            (&"B", fingerprint(&[(0x2c, 2)], None, &[1, 2])),
        ]);
        let new = BTreeMap::from([
            (&"C", fingerprint(&[(0x2c, 2)], None, &[1, 2])),
            (&"D", fingerprint(&[(0x2c, 2)], None, &[3, 4])),
        ]);
        // Every pair scores 10_000; the shared units redirect A->D and B->C
        // where the bare key order would have chosen A->C and B->D.
        assert_eq!(
            pair_renames(&old, &new, 7500, &|_, _| true, false),
            [(&"A", &"D", 10_000), (&"B", &"C", 10_000)]
        );
        // Swapping the sides mirrors the pairs and their order.
        assert_eq!(
            pair_renames(&new, &old, 7500, &|_, _| true, false),
            [(&"D", &"A", 10_000), (&"C", &"B", 10_000)]
        );
    }

    #[test]
    fn units_finalize_sorts_and_keeps_multiplicity() {
        let mut f = ScriptFingerprint {
            units: vec![7, 1, 7],
            ..Default::default()
        };
        f.finalize();
        assert_eq!(f.units, [1, 7, 7]);
        // Multiplicity is real: A shares one `1` and two `7`s with D, so A->D beats
        // A->C, whereas a deduplicated multiset would tie both and pick A->C by key.
        let old = BTreeMap::from([
            (&"A", fingerprint(&[(0x2c, 2)], None, &[7, 1, 7])),
            (&"B", fingerprint(&[(0x2c, 2)], None, &[1])),
        ]);
        let new = BTreeMap::from([
            (&"C", fingerprint(&[(0x2c, 2)], None, &[1])),
            (&"D", fingerprint(&[(0x2c, 2)], None, &[7, 7])),
        ]);
        assert_eq!(
            pair_renames(&old, &new, 7500, &|_, _| true, false),
            [(&"B", &"C", 10_000), (&"A", &"D", 10_000)]
        );
    }

    #[test]
    fn equal_scores_tie_break_toward_shared_immediates() {
        let fp = |immediate: u128| {
            let mut f = fingerprint(&[(0x2c, 2)], None, &[]);
            f.immediates = vec![immediate];
            f.finalize();
            f
        };
        let old = BTreeMap::from([(&"A", fp(7)), (&"B", fp(8))]);
        let new = BTreeMap::from([(&"C", fp(8)), (&"D", fp(7))]);
        // Every pair scores 10_000 and shares no units; the immediates redirect
        // A->D and B->C where the bare key order would have chosen A->C and B->D.
        assert_eq!(
            pair_renames(&old, &new, 7500, &|_, _| true, false),
            [(&"A", &"D", 10_000), (&"B", &"C", 10_000)]
        );
    }

    #[test]
    fn shared_units_only_break_equal_scores() {
        let old = BTreeMap::from([(&"A", fingerprint(&[(0x2c, 3), (0x47, 1)], None, &[9]))]);
        let new = BTreeMap::from([
            (&"C", fingerprint(&[(0x2c, 3), (0x47, 1)], None, &[])),
            (&"D", fingerprint(&[(0x2c, 3)], None, &[9])),
        ]);
        // A->C is 100.00% similar, A->D is 75.00% with a perfect unit overlap;
        // the score still wins.
        assert_eq!(
            pair_renames(&old, &new, 7500, &|_, _| true, false),
            [(&"A", &"C", 10_000)]
        );
    }

    #[test]
    fn equal_scores_and_units_mirror_by_key_order() {
        let fingerprint = || fingerprint(&[(0x2c, 2)], None, &[]);
        let old = BTreeMap::from([(&"A", fingerprint()), (&"B", fingerprint())]);
        let new = BTreeMap::from([(&"C", fingerprint()), (&"D", fingerprint())]);
        assert_eq!(
            pair_renames(&old, &new, 7500, &|_, _| true, false),
            [(&"A", &"C", 10_000), (&"B", &"D", 10_000)]
        );
        assert_eq!(
            pair_renames(&new, &old, 7500, &|_, _| true, false),
            [(&"C", &"A", 10_000), (&"D", &"B", 10_000)]
        );
    }

    #[test]
    fn maximum_matching_beats_a_greedy_high_score() {
        // A 2x2 crossing: greedy locks A->C and B->D; the other assignment A->D +
        // B->C strictly beats that greedy total.
        let old = BTreeMap::from([
            (&"A", op_fingerprint(&[(0x2c, 10), (0x30, 8), (0x34, 7)])),
            (&"B", op_fingerprint(&[(0x2c, 8), (0x30, 7), (0x34, 4)])),
        ]);
        let new = BTreeMap::from([
            (&"C", op_fingerprint(&[(0x2c, 11), (0x30, 8), (0x34, 3)])),
            (&"D", op_fingerprint(&[(0x2c, 11), (0x30, 10), (0x34, 4)])),
        ]);
        let ac = old[&"A"].similarity(&new[&"C"], 7500).expect("candidate");
        let ad = old[&"A"].similarity(&new[&"D"], 7500).expect("candidate");
        let bc = old[&"B"].similarity(&new[&"C"], 7500).expect("candidate");
        let bd = old[&"B"].similarity(&new[&"D"], 7500).expect("candidate");
        assert_eq!((ac, ad, bc, bd), (8_076, 7_857, 7_826, 7_600));
        let result = pair_renames(&old, &new, 7500, &|_, _| true, false);
        assert_eq!(result, [(&"A", &"D", ad), (&"B", &"C", bc)], "{result:?}");
        let chosen: u32 = result.iter().map(|&(_, _, score)| score as u32).sum();
        let greedy = ac as u32 + bd as u32;
        assert_eq!(greedy, 15_676, "{result:?}");
        assert!(chosen > greedy, "{chosen} must beat {greedy}: {result:?}");
        let mirror = pair_renames(&new, &old, 7500, &|_, _| true, false);
        assert_eq!(mirror, [(&"D", &"A", ad), (&"C", &"B", bc)], "{mirror:?}");
    }

    #[test]
    fn hungarian_pass_preserves_equal_weight_ties_and_output_order() {
        // Two identical candidates on each side: the matching is already optimal, so the
        // pairs and their order are exactly the greedy ones.
        let fingerprint = || fingerprint(&[(0x2c, 2)], None, &[]);
        let old = BTreeMap::from([(&"A", fingerprint()), (&"B", fingerprint())]);
        let new = BTreeMap::from([(&"C", fingerprint()), (&"D", fingerprint())]);
        assert_eq!(
            pair_renames(&old, &new, 7500, &|_, _| true, false),
            [(&"A", &"C", 10_000), (&"B", &"D", 10_000)]
        );
    }

    /// Constants-driven score matrix: every fingerprint shares the tiny opcode {z:1}
    /// (so the op Jaccard is 10_000 everywhere and the score is 6000 + 0.4 x const
    /// hit), and the constants bucket differentiates the edges. Scores computed with
    /// the production `similarity` math:
    /// crossing matrix: AC 9000, BC 8856, AD 8500, BD 8000;
    /// single-gain matrix: AC 9000, BC 8856, AD 7500, BD 7000 (below threshold).
    fn const_fingerprint(constants: &[u128]) -> ScriptFingerprint {
        let mut f = ScriptFingerprint {
            opcodes: FxHashMap::from_iter([(0x2c, 1)]),
            constants: constants.to_vec(),
            total_ops: 0,
            exact: None,
            units: Vec::new(),
            immediates: Vec::new(),
        };
        f.finalize();
        f
    }

    #[test]
    fn crossing_scores_swap_a_pair_for_the_global_optimum() {
        // Greedy: A->C 8076, then B->D 7600 = 15676. The global optimum A->D 7857 +
        // B->C 7826 = 15683 strictly beats it, so the component pass must swap:
        // the highest single score may not starve the strictly better total.
        // Scores are pure opcode-multiset union Jaccards (constants empty).
        let old = BTreeMap::from([
            (
                &"A",
                fingerprint(&[(0x2c, 10), (0x30, 8), (0x34, 7)], None, &[]),
            ),
            (
                &"B",
                fingerprint(&[(0x2c, 8), (0x30, 7), (0x34, 4)], None, &[]),
            ),
        ]);
        let new = BTreeMap::from([
            (
                &"C",
                fingerprint(&[(0x2c, 11), (0x30, 8), (0x34, 3)], None, &[]),
            ),
            (
                &"D",
                fingerprint(&[(0x2c, 11), (0x30, 10), (0x34, 4)], None, &[]),
            ),
        ]);
        let result = pair_renames(&old, &new, 7500, &|_, _| true, false);
        assert_eq!(
            result,
            [(&"A", &"D", 7_857), (&"B", &"C", 7_826)],
            "{result:?}"
        );
        // Mirror: swapping the sides pairs the same keys in reverse, emitted in the
        // swap-invariant candidate order (the (A,D) unordered pair sorts before (B,C)).
        let mirror = pair_renames(&new, &old, 7500, &|_, _| true, false);
        assert_eq!(
            mirror,
            [(&"D", &"A", 7_857), (&"C", &"B", 7_826)],
            "{mirror:?}"
        );
    }

    #[test]
    fn strong_edge_cannot_starve_a_weaker_but_completing_edge() {
        // Disjoint strong/weak edges share no keys, so both are already greedy picks:
        // the component pass must keep both and their real scores, in score order.
        let old = BTreeMap::from([
            (&"A", const_fingerprint(&(1u128..=8).collect::<Vec<_>>())),
            (&"B", const_fingerprint(&[1, 2, 3, 4, 5, 9, 10])),
        ]);
        let new = BTreeMap::from([
            (&"C", const_fingerprint(&(1u128..=6).collect::<Vec<_>>())),
            (&"D", const_fingerprint(&(20u128..=24).collect::<Vec<_>>())),
        ]);
        // A->C 9000 and B->D: const hit 0 over the {z:1} opcode -> 6000, filtered;
        // B stays unpaired. The strong edge survives alone with its real score.
        let result = pair_renames(&old, &new, 7500, &|_, _| true, false);
        assert_eq!(result, [(&"A", &"C", 9_000)], "{result:?}");
    }

    #[test]
    fn oversized_component_falls_back_to_greedy() {
        // One real connected component 65 old keys x 2 new keys: A/B cross every
        // new key, and 63 fillers only reach X. The old side exceeds the solver
        // budget, so the greedy result must survive. The same structure at 64 keys
        // fits the solver and must strictly improve.
        let a = op_fingerprint(&[(0x2c, 10), (0x30, 8), (0x34, 7)]);
        let b = op_fingerprint(&[(0x2c, 8), (0x30, 7), (0x34, 4)]);
        let x = op_fingerprint(&[(0x2c, 11), (0x30, 8), (0x34, 3)]);
        let y = op_fingerprint(&[(0x2c, 11), (0x30, 10), (0x34, 4)]);
        let ax = a.similarity(&x, 7500).expect("candidate");
        let ay = a.similarity(&y, 7500).expect("candidate");
        let bx = b.similarity(&x, 7500).expect("candidate");
        let by = b.similarity(&y, 7500).expect("candidate");
        assert_eq!((ax, ay, bx, by), (8_076, 7_857, 7_826, 7_600));

        let oversized = crossing_filler_pairs(63, false, false);
        assert_eq!(oversized, [("A", "X", ax), ("B", "Y", by)], "{oversized:?}");
        let oversized_total: u32 = oversized.iter().map(|&(_, _, score)| score as u32).sum();
        assert_eq!(oversized_total, ax as u32 + by as u32);

        let fitting = crossing_filler_pairs(62, false, false);
        assert_eq!(fitting, [("A", "Y", ay), ("B", "X", bx)], "{fitting:?}");
        let fitting_total: u32 = fitting.iter().map(|&(_, _, score)| score as u32).sum();
        assert!(
            fitting_total > ax as u32 + by as u32,
            "{fitting_total} must beat greedy {}: {fitting:?}",
            ax as u32 + by as u32
        );

        // Swapping the sides transposes the matrix; the guard still fires at 65 keys
        // and the 64-key solve must produce the same mapped pairs.
        let oversized_mirror = crossing_filler_pairs(63, true, false);
        assert_eq!(
            oversized_mirror,
            [("X", "A", ax), ("Y", "B", by)],
            "{oversized_mirror:?}"
        );
        let fitting_mirror = crossing_filler_pairs(62, true, false);
        assert_eq!(
            fitting_mirror,
            [("Y", "A", ay), ("X", "B", bx)],
            "{fitting_mirror:?}"
        );
        assert_eq!(
            oversized_total,
            oversized_mirror
                .iter()
                .map(|&(_, _, score)| score as u32)
                .sum::<u32>()
        );
    }

    #[test]
    fn single_greedy_pair_component_can_gain_a_partner() {
        // Greedy: A->C 9000 locks both keys; B->C 8500 is blocked, A->D 8400 is
        // blocked, B->D 7000 is below threshold: 1 pair. The optimum A->D 8400 +
        // B->C 8500 = 16900 strictly beats 9000, so the component pass must grow the
        // single greedy pair into two (the old `greedy.len() < 2` early return and
        // greedy-only component edges both hid this gain).
        let old = BTreeMap::from([
            (&"A", const_fingerprint(&(1u128..=8).collect::<Vec<_>>())),
            (&"B", const_fingerprint(&[1, 2, 3, 4, 5, 9, 10])),
        ]);
        let new = BTreeMap::from([
            (&"C", const_fingerprint(&(1u128..=6).collect::<Vec<_>>())),
            (&"D", const_fingerprint(&[3, 4, 5, 6, 7, 8, 20, 21])),
        ]);
        let result = pair_renames(&old, &new, 7500, &|_, _| true, false);
        // Emission order is the candidate order: B->C 8500 outranks A->D 8400.
        assert_eq!(
            result,
            [(&"B", &"C", 8_500), (&"A", &"D", 8_400)],
            "{result:?}"
        );
        let mirror = pair_renames(&new, &old, 7500, &|_, _| true, false);
        assert_eq!(
            mirror,
            [(&"C", &"B", 8_500), (&"D", &"A", 8_400)],
            "{mirror:?}"
        );
    }

    #[test]
    fn tied_component_total_keeps_greedy_and_scores_stay_real() {
        // Every edge in the 2x2 component scores 10_000: any permutation ties the
        // greedy total, and ties must keep the greedy assignment (strict improvement
        // is required to rewrite). Pairs and order stay exactly the greedy ones.
        let fp = || const_fingerprint(&[1]);
        let old = BTreeMap::from([(&"A", fp()), (&"B", fp())]);
        let new = BTreeMap::from([(&"C", fp()), (&"D", fp())]);
        assert_eq!(
            pair_renames(&old, &new, 7500, &|_, _| true, false),
            [(&"A", &"C", 10_000), (&"B", &"D", 10_000)]
        );
        let mirror = pair_renames(&new, &old, 7500, &|_, _| true, false);
        assert_eq!(mirror, [(&"C", &"A", 10_000), (&"D", &"B", 10_000)]);
    }

    /// A pure-opcode fingerprint so scores are plain union Jaccards of the op multiset.
    fn op_fingerprint(ops: &[(u16, usize)]) -> ScriptFingerprint {
        let mut f = ScriptFingerprint {
            opcodes: FxHashMap::from_iter(ops.iter().copied()),
            constants: Vec::new(),
            total_ops: 0,
            exact: None,
            units: Vec::new(),
            immediates: Vec::new(),
        };
        f.finalize();
        f
    }

    #[test]
    fn disjoint_components_stay_disjoint_without_duplicate_emission() {
        // Two independent 2-key clusters sharing nothing: cluster 1 = {A,B}x{C,D},
        // cluster 2 = {E}x{F}. Every score is a real opcode Jaccard; the components
        // must never exchange keys and the total emission must be exactly 3 pairs.
        let old = BTreeMap::from([
            (&"A", op_fingerprint(&[(0x2c, 10), (0x30, 2)])),
            (&"B", op_fingerprint(&[(0x2c, 8), (0x30, 1)])),
            (&"E", op_fingerprint(&[(0x47, 5)])),
        ]);
        let new = BTreeMap::from([
            (&"C", op_fingerprint(&[(0x2c, 9), (0x30, 2)])),
            (&"D", op_fingerprint(&[(0x2c, 7), (0x30, 3)])),
            (&"F", op_fingerprint(&[(0x47, 5)])),
        ]);
        let result = pair_renames(&old, &new, 7500, &|_, _| true, false);
        // E and F are identical: an exact 10_000 pair; A/B against C/D keep A->C 9166
        // (the only assignment above threshold — B's best is 8181 for the same C, so the
        // component keeps the greedy pick). No key may appear twice and the two clusters
        // must not exchange keys.
        let mut olds: Vec<&&str> = result.iter().map(|(a, _, _)| *a).collect();
        let mut news: Vec<&&str> = result.iter().map(|(_, b, _)| *b).collect();
        olds.sort_unstable();
        news.sort_unstable();
        olds.dedup();
        news.dedup();
        assert_eq!(olds.len(), result.len(), "duplicate old key: {result:?}");
        assert_eq!(news.len(), result.len(), "duplicate new key: {result:?}");
        assert_eq!(result.len(), 2, "{result:?}");
        // Mirror.
        let mirror = pair_renames(&new, &old, 7500, &|_, _| true, false);
        let mirrored: BTreeSet<_> = mirror.iter().map(|(a, b, _)| (*b, *a)).collect();
        let forward: BTreeSet<_> = result.iter().map(|(a, b, _)| (*a, *b)).collect();
        assert_eq!(forward, mirrored, "{result:?} vs {mirror:?}");
    }

    #[test]
    fn counterexample_two_components_emit_each_pair_exactly_once() {
        // The audited bug: every component loop scanned the FULL candidate list, so
        // foreign keys leaked into each bipartite matrix and a pair inside one
        // component could be emitted again by another component's solve. Sparse
        // matrix: O1->N3 9000, O2->N3 8000 (component 1), O3->N1/N2 9000 (component
        // 2); every cross edge is below threshold. Expect exactly 2 pairs, one per
        // component, and a mirror.
        let old: BTreeMap<&&str, ScriptFingerprint> = BTreeMap::from([
            ((&"O1"), op_fingerprint(&[(0x2c, 9)])),
            ((&"O2"), op_fingerprint(&[(0x2c, 8)])),
            ((&"O3"), op_fingerprint(&[(0x47, 9)])),
        ]);
        let new: BTreeMap<&&str, ScriptFingerprint> = BTreeMap::from([
            ((&"N1"), op_fingerprint(&[(0x47, 10)])),
            ((&"N2"), op_fingerprint(&[(0x47, 10)])),
            ((&"N3"), op_fingerprint(&[(0x2c, 10)])),
        ]);
        let result = pair_renames(&old, &new, 7500, &|_, _| true, false);
        assert_eq!(result.len(), 2, "{result:?}");
        assert!(result.contains(&(&"O1", &"N3", 9_000)), "{result:?}");
        assert!(result.contains(&(&"O3", &"N1", 9_000)), "{result:?}");
        let mirror = pair_renames(&new, &old, 7500, &|_, _| true, false);
        assert_eq!(mirror.len(), 2, "{mirror:?}");
        let mirrored: BTreeSet<_> = mirror.iter().map(|(a, b, _)| (*b, *a)).collect();
        let forward: BTreeSet<_> = result.iter().map(|(a, b, _)| (*a, *b)).collect();
        assert_eq!(forward, mirrored, "{result:?} vs {mirror:?}");
    }

    #[test]
    fn one_component_improves_while_an_oversized_one_stays_greedy() {
        // Component 1 (A,B x C,D) has a strict-improvement crossing; component 2 is a
        // 70-key identical block exceeding HUNGARIAN_MAX_NODES and must keep its greedy
        // order untouched. The two must not contaminate each other's matrices.
        let mut old: BTreeMap<&&str, ScriptFingerprint> = BTreeMap::from([
            ((&"A"), op_fingerprint(&[(0x2c, 10), (0x30, 8), (0x34, 7)])),
            ((&"B"), op_fingerprint(&[(0x2c, 8), (0x30, 7), (0x34, 4)])),
        ]);
        let mut new: BTreeMap<&&str, ScriptFingerprint> = BTreeMap::from([
            ((&"C"), op_fingerprint(&[(0x2c, 11), (0x30, 8), (0x34, 3)])),
            ((&"D"), op_fingerprint(&[(0x2c, 11), (0x30, 10), (0x34, 4)])),
        ]);
        let mut big_keys: Vec<(String, String)> = Vec::new();
        for i in 0..70 {
            let o: &'static str = Box::leak(format!("old-{i:02}").into_boxed_str());
            let n: &'static str = Box::leak(format!("new-{i:02}").into_boxed_str());
            big_keys.push((o.to_string(), n.to_string()));
        }
        let key_refs: Vec<(&&str, &&str)> = big_keys
            .iter()
            .map(|(o, n)| {
                let o: &'static str = Box::leak(o.clone().into_boxed_str());
                let n: &'static str = Box::leak(n.clone().into_boxed_str());
                let or: &'static &str = Box::leak(Box::new(o));
                let nr: &'static &str = Box::leak(Box::new(n));
                (or, nr)
            })
            .collect();
        for (o, n) in &key_refs {
            old.insert(o, op_fingerprint(&[(0x99, 1)]));
            new.insert(n, op_fingerprint(&[(0x99, 1)]));
        }
        let result = pair_renames(&old, &new, 7500, &|_, _| true, false);
        // 70 identity pairs + the crossed component's 2 pairs = 72 total; the crossed
        // pairs must be {A->D, B->C} (strict improvement), the oversized ones identity.
        assert_eq!(result.len(), 72, "{result:?}");
        assert!(result.contains(&(&"A", &"D", 7_857)), "{result:?}");
        assert!(result.contains(&(&"B", &"C", 7_826)), "{result:?}");
        let big: Vec<_> = result
            .iter()
            .filter(|(a, _, _)| a.starts_with("old-"))
            .collect();
        assert_eq!(big.len(), 70, "{result:?}");
        for (i, (a, b, s)) in big.iter().enumerate() {
            let o = format!("old-{i:02}");
            let n = format!("new-{i:02}");
            assert_eq!(
                (&**a, &**b, *s),
                (&o.as_str(), &n.as_str(), 10_000),
                "{result:?}"
            );
        }
    }

    #[test]
    fn transposed_tied_optimum_still_mirrors() {
        // A 2 old x 3 new crossing where D and E are identical: the strict
        // improvement over greedy has TWO optimal assignments, A->D+B->C and
        // A->E+B->C, at the same total. The direction fix must make the reverse
        // diff solve the same matrix and return the complete ordered mirror.
        let old = BTreeMap::from([
            (&"A", op_fingerprint(&[(0x2c, 10), (0x30, 8), (0x34, 7)])),
            (&"B", op_fingerprint(&[(0x2c, 8), (0x30, 7), (0x34, 4)])),
        ]);
        let new = BTreeMap::from([
            (&"C", op_fingerprint(&[(0x2c, 11), (0x30, 8), (0x34, 3)])),
            (&"D", op_fingerprint(&[(0x2c, 11), (0x30, 10), (0x34, 4)])),
            (&"E", op_fingerprint(&[(0x2c, 11), (0x30, 10), (0x34, 4)])),
        ]);
        let ac = old[&"A"].similarity(&new[&"C"], 7500).expect("candidate");
        let ad = old[&"A"].similarity(&new[&"D"], 7500).expect("candidate");
        let ae = old[&"A"].similarity(&new[&"E"], 7500).expect("candidate");
        let bc = old[&"B"].similarity(&new[&"C"], 7500).expect("candidate");
        let bd = old[&"B"].similarity(&new[&"D"], 7500).expect("candidate");
        assert_eq!((ac, ad, ae, bc, bd), (8_076, 7_857, 7_857, 7_826, 7_600));
        let optima: [[(&'static str, &'static str, u16); 2]; 2] = [
            [("A", "D", ad), ("B", "C", bc)],
            [("A", "E", ae), ("B", "C", bc)],
        ];
        let forward = pair_renames(&old, &new, 7500, &|_, _| true, false);
        let forward_rows: Vec<(&'static str, &'static str, u16)> = forward
            .iter()
            .map(|&(a, b, score)| (*a, *b, score))
            .collect();
        assert!(
            optima
                .iter()
                .any(|opt| opt.as_slice() == forward_rows.as_slice()),
            "{forward_rows:?} is not one of {optima:?}"
        );
        // Legal: both old and both new keys appear once with their real scores.
        let chosen: u32 = forward.iter().map(|&(_, _, score)| score as u32).sum();
        let greedy = ac as u32 + bd as u32;
        assert_eq!(greedy, 15_676, "{forward:?}");
        assert!(chosen > greedy, "{chosen} must beat {greedy}: {forward:?}");
        let reverse = pair_renames(&new, &old, 7500, &|_, _| true, false);
        let ordered: Vec<_> = forward.iter().map(|&(a, b, s)| (*a, *b, s)).collect();
        let mirrored: Vec<_> = reverse.iter().map(|&(a, b, s)| (*b, *a, s)).collect();
        assert_eq!(ordered, mirrored, "complete ordered mirror: {reverse:?}");
    }

    #[test]
    fn tied_optimum_keeps_greedy_per_component_independently() {
        // Two components. R1/R2 x S1/S2 has a strict reassignment; T1/T2 x U1/U2
        // has four distinct weights whose two assignments tie, so the tied
        // component must keep its greedy pairs while the other is rewritten.
        let old: BTreeMap<&&str, ScriptFingerprint> = BTreeMap::from([
            ((&"R1"), op_fingerprint(&[(0x2c, 10), (0x30, 8), (0x34, 7)])),
            ((&"R2"), op_fingerprint(&[(0x2c, 8), (0x30, 7), (0x34, 4)])),
            ((&"T1"), op_fingerprint(&[(0x47, 3)])),
            ((&"T2"), op_fingerprint(&[(0x47, 8)])),
        ]);
        let new: BTreeMap<&&str, ScriptFingerprint> = BTreeMap::from([
            ((&"S1"), op_fingerprint(&[(0x2c, 11), (0x30, 8), (0x34, 3)])),
            (
                (&"S2"),
                op_fingerprint(&[(0x2c, 11), (0x30, 10), (0x34, 4)]),
            ),
            ((&"U1"), op_fingerprint(&[(0x47, 6)])),
            ((&"U2"), op_fingerprint(&[(0x47, 20)])),
        ]);
        let r1s1 = old[&"R1"].similarity(&new[&"S1"], 1000).expect("candidate");
        let r1s2 = old[&"R1"].similarity(&new[&"S2"], 1000).expect("candidate");
        let r2s1 = old[&"R2"].similarity(&new[&"S1"], 1000).expect("candidate");
        let r2s2 = old[&"R2"].similarity(&new[&"S2"], 1000).expect("candidate");
        let t1u1 = old[&"T1"].similarity(&new[&"U1"], 1000).expect("candidate");
        let t1u2 = old[&"T1"].similarity(&new[&"U2"], 1000).expect("candidate");
        let t2u1 = old[&"T2"].similarity(&new[&"U1"], 1000).expect("candidate");
        let t2u2 = old[&"T2"].similarity(&new[&"U2"], 1000).expect("candidate");
        let forward = pair_renames(&old, &new, 1000, &|_, _| true, false);
        assert_eq!(
            forward,
            [
                (&"R1", &"S2", r1s2),
                (&"R2", &"S1", r2s1),
                (&"T2", &"U1", t2u1),
                (&"T1", &"U2", t1u2),
            ],
            "{forward:?}"
        );
        // The reassigned component strictly improves; the tied one is unchanged.
        assert!(
            r1s2 as u32 + r2s1 as u32 > r1s1 as u32 + r2s2 as u32,
            "crossing must improve"
        );
        assert_eq!(
            t1u1 as u32 + t2u2 as u32,
            t2u1 as u32 + t1u2 as u32,
            "the two assignments tie"
        );
        assert_eq!(t2u1 as u32 + t1u2 as u32, 9_000, "greedy total stays 9000");
        let reverse = pair_renames(&new, &old, 1000, &|_, _| true, false);
        assert_eq!(
            reverse,
            [
                (&"S2", &"R1", r1s2),
                (&"S1", &"R2", r2s1),
                (&"U1", &"T2", t2u1),
                (&"U2", &"T1", t1u2),
            ],
            "{reverse:?}"
        );
        let ordered: Vec<_> = forward.iter().map(|&(a, b, s)| (*a, *b, s)).collect();
        let mirrored: Vec<_> = reverse.iter().map(|&(a, b, s)| (*b, *a, s)).collect();
        assert_eq!(ordered, mirrored, "complete ordered mirror");
    }

    #[test]
    fn components_are_ordered_by_minimum_key_not_by_score() {
        // Two independent single-edge components. Candidate order starts with the
        // 9000 edge, but component output order starts with the component whose
        // smallest key is A, so the 7600 pair must be emitted first.
        let old = BTreeMap::from([
            (&"A", op_fingerprint(&[(0x2c, 19)])),
            (&"E", op_fingerprint(&[(0x47, 9)])),
        ]);
        let new = BTreeMap::from([
            (&"C", op_fingerprint(&[(0x2c, 25)])),
            (&"G", op_fingerprint(&[(0x47, 10)])),
        ]);
        let ac = old[&"A"].similarity(&new[&"C"], 7500).expect("candidate");
        let eg = old[&"E"].similarity(&new[&"G"], 7500).expect("candidate");
        assert_eq!((ac, eg), (7_600, 9_000));
        let forward = pair_renames(&old, &new, 7500, &|_, _| true, false);
        assert_eq!(forward, [(&"A", &"C", ac), (&"E", &"G", eg)], "{forward:?}");
        assert!(
            forward[0].2 < forward[1].2,
            "minimum-key order must reverse the score order: {forward:?}"
        );
        let reverse = pair_renames(&new, &old, 7500, &|_, _| true, false);
        assert_eq!(reverse, [(&"C", &"A", ac), (&"G", &"E", eg)], "{reverse:?}");
    }

    // ----------------------------------------------------------------------
    // Shared fixtures and independent oracles.
    // ----------------------------------------------------------------------

    /// A/B cross both new keys, while `fillers` identical keys only reach X. At more
    /// than the solver budget the greedy assignment must be kept; at 64 keys the
    /// exact solve finds the crossing.
    fn crossing_filler_pairs(
        fillers: usize,
        reverse: bool,
        parallel: bool,
    ) -> Vec<(&'static str, &'static str, u16)> {
        fn fp(key: &str) -> ScriptFingerprint {
            match key {
                "A" => op_fingerprint(&[(0x2c, 10), (0x30, 8), (0x34, 7)]),
                "B" => op_fingerprint(&[(0x2c, 8), (0x30, 7), (0x34, 4)]),
                "X" => op_fingerprint(&[(0x2c, 11), (0x30, 8), (0x34, 3)]),
                "Y" => op_fingerprint(&[(0x2c, 11), (0x30, 10), (0x34, 4)]),
                _ => op_fingerprint(&[(0x2c, 9), (0x30, 8)]),
            }
        }
        let fillers: Vec<&'static str> = (0..fillers)
            .map(|i| Box::leak(format!("F{i:02}").into_boxed_str()) as &'static str)
            .collect();
        let old_keys: Vec<&'static str> = ["A", "B"].into_iter().chain(fillers).collect();
        let new_keys: Vec<&'static str> = ["X", "Y"].into_iter().collect();
        let old: BTreeMap<&&'static str, ScriptFingerprint> =
            old_keys.iter().map(|key| (key, fp(key))).collect();
        let new: BTreeMap<&&'static str, ScriptFingerprint> =
            new_keys.iter().map(|key| (key, fp(key))).collect();
        let (old, new) = if reverse { (new, old) } else { (old, new) };
        pair_renames(&old, &new, 7500, &|_, _| true, parallel)
            .into_iter()
            .map(|(a, b, score)| (*a, *b, score))
            .collect()
    }

    const FIVE_EDGE_ALLOWED: [(&str, &str); 5] =
        [("A", "X"), ("A", "Y"), ("B", "Y"), ("B", "Z"), ("C", "X")];

    fn five_edge_compatible(a: &&str, b: &&str) -> bool {
        FIVE_EDGE_ALLOWED
            .iter()
            .any(|&(x, y)| (*a == x && *b == y) || (*a == y && *b == x))
    }

    fn opcode44(count: usize) -> ScriptFingerprint {
        op_fingerprint(&[(44, count)])
    }

    fn same_block(a: &&str, b: &&str) -> bool {
        fn kind(key: &str) -> u8 {
            match key {
                "A" | "B" | "W" | "X" => 1,
                _ => 2,
            }
        }
        kind(a) == kind(b)
    }

    fn top_fp(key: &&'static str, _: &u32) -> ScriptFingerprint {
        match *key {
            "same" => op_fingerprint(&[(0x10, 5)]),
            "old-ren" => op_fingerprint(&[(0x20, 5), (0x21, 1)]),
            "new-ren" => op_fingerprint(&[(0x20, 5)]),
            "gone" => op_fingerprint(&[(0x30, 5)]),
            _ => op_fingerprint(&[(0x40, 5)]),
        }
    }

    fn describe(pairs: &[Pair<'_, &'static str>]) -> Vec<String> {
        pairs
            .iter()
            .map(|pair| match pair {
                Pair::Same(key) => format!("same:{}", **key),
                Pair::Renamed(old, new, score) => format!("renamed:{}->{}@{score}", **old, **new),
                Pair::Added(key) => format!("added:{}", **key),
                Pair::Removed(key) => format!("removed:{}", **key),
            })
            .collect()
    }

    #[test]
    fn five_edge_augmenting_chain_reaches_the_optimum() {
        // A 3x3 graph with five allowed edges. Greedy takes A->X and B->Y; the
        // augmenting chain A->Y + C->X + B->Z strictly beats that total.
        let old = BTreeMap::from([
            (&"A", op_fingerprint(&[(0x2c, 3)])),
            (&"B", op_fingerprint(&[(0x2c, 3)])),
            (&"C", op_fingerprint(&[(0x2c, 3)])),
        ]);
        let new = BTreeMap::from([
            (&"X", op_fingerprint(&[(0x2c, 3)])),
            (&"Y", op_fingerprint(&[(0x2c, 3)])),
            (&"Z", op_fingerprint(&[(0x2c, 4)])),
        ]);
        let ax = old[&"A"].similarity(&new[&"X"], 7500).expect("candidate");
        let ay = old[&"A"].similarity(&new[&"Y"], 7500).expect("candidate");
        let by = old[&"B"].similarity(&new[&"Y"], 7500).expect("candidate");
        let bz = old[&"B"].similarity(&new[&"Z"], 7500).expect("candidate");
        let cx = old[&"C"].similarity(&new[&"X"], 7500).expect("candidate");
        let forward = pair_renames(&old, &new, 7500, &five_edge_compatible, false);
        assert_eq!(
            forward,
            [(&"A", &"Y", ay), (&"C", &"X", cx), (&"B", &"Z", bz)],
            "{forward:?}"
        );
        let chosen: u32 = forward.iter().map(|&(_, _, score)| score as u32).sum();
        let greedy = ax as u32 + by as u32;
        assert_eq!(greedy, 20_000, "{forward:?}");
        assert!(chosen > greedy, "{chosen} must beat {greedy}: {forward:?}");
        let reverse = pair_renames(&new, &old, 7500, &five_edge_compatible, false);
        assert_eq!(
            reverse,
            [(&"Y", &"A", ay), (&"X", &"C", cx), (&"Z", &"B", bz)],
            "{reverse:?}"
        );
        let ordered: Vec<_> = forward.iter().map(|&(a, b, s)| (*a, *b, s)).collect();
        let mirrored: Vec<_> = reverse.iter().map(|&(a, b, s)| (*b, *a, s)).collect();
        assert_eq!(ordered, mirrored, "complete ordered mirror");
    }

    #[test]
    fn four_distinct_weights_tie_and_keep_greedy() {
        // Threshold 1000: A->C + B->D and B->C + A->D both total 9000. The solver's
        // natural tie pick is the first assignment, so only the strict-improvement
        // rule can keep the greedy B->C + A->D decision.
        let old = BTreeMap::from([
            (&"A", op_fingerprint(&[(0x2c, 3)])),
            (&"B", op_fingerprint(&[(0x2c, 8)])),
        ]);
        let new = BTreeMap::from([
            (&"C", op_fingerprint(&[(0x2c, 6)])),
            (&"D", op_fingerprint(&[(0x2c, 20)])),
        ]);
        let ac = old[&"A"].similarity(&new[&"C"], 1000).expect("candidate");
        let ad = old[&"A"].similarity(&new[&"D"], 1000).expect("candidate");
        let bc = old[&"B"].similarity(&new[&"C"], 1000).expect("candidate");
        let bd = old[&"B"].similarity(&new[&"D"], 1000).expect("candidate");
        assert_eq!((ac, ad, bc, bd), (5_000, 1_500, 7_500, 4_000));
        assert_eq!(ac as u32 + bd as u32, bc as u32 + ad as u32, "total ties");
        let weights = vec![
            vec![ac as usize, ad as usize],
            vec![bc as usize, bd as usize],
        ];
        let solver = max_weight_matching(&weights, usize::MAX).expect("2x2 matching");
        assert_eq!(
            solver,
            vec![Some(0), Some(1)],
            "the solver's natural tie pick is A->C + B->D, not greedy"
        );
        let forward = pair_renames(&old, &new, 1000, &|_, _| true, false);
        assert_eq!(forward, [(&"B", &"C", bc), (&"A", &"D", ad)], "{forward:?}");
        let chosen: u32 = forward.iter().map(|&(_, _, score)| score as u32).sum();
        assert_eq!(chosen, bc as u32 + ad as u32);
        let reverse = pair_renames(&new, &old, 1000, &|_, _| true, false);
        assert_eq!(reverse, [(&"C", &"B", bc), (&"D", &"A", ad)], "{reverse:?}");
    }

    #[test]
    fn three_by_three_at_the_threshold_is_not_perfect() {
        // Opcode 44 counts old [9, 7, 7] vs new [8, 11, 12] at threshold 7500.
        // Greedy takes A->X; A->Z sits exactly at the threshold, and the optimum
        // A->Y plus one B/C->X = 16931 leaves one old key and Z unmatched.
        let old = BTreeMap::from([
            (&"A", opcode44(9)),
            (&"B", opcode44(7)),
            (&"C", opcode44(7)),
        ]);
        let new = BTreeMap::from([
            (&"X", opcode44(8)),
            (&"Y", opcode44(11)),
            (&"Z", opcode44(12)),
        ]);
        let ax = old[&"A"].similarity(&new[&"X"], 7500).expect("candidate");
        let ay = old[&"A"].similarity(&new[&"Y"], 7500).expect("candidate");
        let az = old[&"A"]
            .similarity(&new[&"Z"], 7500)
            .expect("threshold edge");
        let bx = old[&"B"].similarity(&new[&"X"], 7500).expect("candidate");
        let cx = old[&"C"].similarity(&new[&"X"], 7500).expect("candidate");
        assert_eq!((ax, ay, az, bx, cx), (8_888, 8_181, 7_500, 8_750, 8_750));
        let forward = pair_renames(&old, &new, 7500, &|_, _| true, false);
        assert_eq!(forward.len(), 2, "{forward:?}");
        let total: u32 = forward.iter().map(|&(_, _, score)| score as u32).sum();
        assert_eq!(total, ay as u32 + bx as u32, "{forward:?}");
        assert!(
            forward.contains(&(&"A", &"Y", ay))
                && (forward.contains(&(&"B", &"X", bx)) || forward.contains(&(&"C", &"X", cx))),
            "{forward:?}"
        );
        assert!(
            !forward.contains(&(&"A", &"X", ax)),
            "greedy edge must be replaced"
        );
        let used_old: BTreeSet<_> = forward.iter().map(|&(a, _, _)| *a).collect();
        let used_new: BTreeSet<_> = forward.iter().map(|&(_, b, _)| *b).collect();
        assert_eq!(used_old.len(), 2, "{forward:?}");
        assert_eq!(used_new.len(), 2, "{forward:?}");
        assert!(!used_new.contains(&"Z"), "{forward:?}");
        let reverse = pair_renames(&new, &old, 7500, &|_, _| true, false);
        let ordered: Vec<_> = forward.iter().map(|&(a, b, s)| (*a, *b, s)).collect();
        let mirrored: Vec<_> = reverse.iter().map(|&(a, b, s)| (*b, *a, s)).collect();
        assert_eq!(ordered, mirrored, "complete ordered mirror");
    }

    #[test]
    fn top_level_align_classifies_each_key_exactly_once() {
        // Same, one similarity rename, one removed, one added: the four buckets must
        // partition every key and the emission order is fixed by `align`.
        let old = BTreeMap::from([("same", 0u32), ("old-ren", 1), ("gone", 2)]);
        let new = BTreeMap::from([("same", 0u32), ("new-ren", 1), ("fresh", 3)]);
        let pairs = align(&old, &new, 7500, false, top_fp, top_fp, |_, _| true);
        assert_eq!(
            describe(&pairs),
            [
                "same:same",
                "renamed:old-ren->new-ren@8333",
                "removed:gone",
                "added:fresh",
            ]
        );
        // Threshold 0 disables rename search: only Same plus Removed/Added remain.
        let pairs = align(&old, &new, 0, false, top_fp, top_fp, |_, _| true);
        assert_eq!(
            describe(&pairs),
            [
                "same:same",
                "removed:gone",
                "removed:old-ren",
                "added:fresh",
                "added:new-ren",
            ]
        );
    }

    #[test]
    fn symmetric_compatible_blocks_lock_exact_then_link_pass2() {
        // Two symmetric kind blocks: {A,B,W,X} and {C,D,Y,Z}. Pass 1 locks the only
        // unique exact-byte pair A<->X; Pass 2 links the remaining keys inside each
        // block. Cross-block edges never become candidates.
        let old = BTreeMap::from([
            (&"A", fingerprint(&[(0x11, 1)], Some(&[7]), &[])),
            (&"B", fingerprint(&[(0x11, 1)], None, &[])),
            (&"C", fingerprint(&[(0x22, 1)], None, &[])),
            (&"D", fingerprint(&[(0x22, 1)], None, &[])),
        ]);
        let new = BTreeMap::from([
            (&"W", fingerprint(&[(0x11, 1)], None, &[])),
            (&"X", fingerprint(&[(0x11, 1)], Some(&[7]), &[])),
            (&"Y", fingerprint(&[(0x22, 1)], None, &[])),
            (&"Z", fingerprint(&[(0x22, 1)], None, &[])),
        ]);
        let forward = pair_renames(&old, &new, 7500, &same_block, false);
        assert_eq!(
            forward,
            [
                (&"A", &"X", 10_000),
                (&"B", &"W", 10_000),
                (&"C", &"Y", 10_000),
                (&"D", &"Z", 10_000),
            ],
            "{forward:?}"
        );
        let reverse = pair_renames(&new, &old, 7500, &same_block, false);
        assert_eq!(
            reverse,
            [
                (&"X", &"A", 10_000),
                (&"W", &"B", 10_000),
                (&"Y", &"C", 10_000),
                (&"Z", &"D", 10_000),
            ],
            "{reverse:?}"
        );
        let ordered: Vec<_> = forward.iter().map(|&(a, b, s)| (*a, *b, s)).collect();
        let mirrored: Vec<_> = reverse.iter().map(|&(a, b, s)| (*b, *a, s)).collect();
        assert_eq!(ordered, mirrored, "complete ordered mirror");
    }

    #[test]
    fn interleaved_key_names_solve_in_the_same_order() {
        // The smallest key overall belongs to the new side, so the component must
        // transpose the matrix; the crossing still yields b->c and d->a, not the
        // greedy b->a and d->c.
        let old = BTreeMap::from([
            (&"b", op_fingerprint(&[(0x2c, 10), (0x30, 8), (0x34, 7)])),
            (&"d", op_fingerprint(&[(0x2c, 8), (0x30, 7), (0x34, 4)])),
        ]);
        let new = BTreeMap::from([
            (&"a", op_fingerprint(&[(0x2c, 11), (0x30, 8), (0x34, 3)])),
            (&"c", op_fingerprint(&[(0x2c, 11), (0x30, 10), (0x34, 4)])),
        ]);
        let forward = pair_renames(&old, &new, 7500, &|_, _| true, false);
        assert_eq!(
            forward,
            [(&"b", &"c", 7_857), (&"d", &"a", 7_826)],
            "{forward:?}"
        );
        let reverse = pair_renames(&new, &old, 7500, &|_, _| true, false);
        assert_eq!(
            reverse,
            [(&"c", &"b", 7_857), (&"a", &"d", 7_826)],
            "{reverse:?}"
        );
    }

    #[test]
    fn units_outrank_immediates_and_finalize_normalizes_buckets() {
        // A->C shares the immediate perfectly but no units; A->D shares the units and
        // no immediate. Units are the first tie-breaker, so A->D must win.
        let tuned = |units: &[u128], immediates: &[u128]| {
            let mut fingerprint = fingerprint(&[(0x2c, 2)], None, units);
            fingerprint.immediates = immediates.to_vec();
            fingerprint.finalize();
            fingerprint
        };
        let old = BTreeMap::from([(&"A", tuned(&[1, 2], &[9])), (&"B", tuned(&[], &[8]))]);
        let new = BTreeMap::from([(&"C", tuned(&[], &[9])), (&"D", tuned(&[1, 2], &[8]))]);
        let forward = pair_renames(&old, &new, 7500, &|_, _| true, false);
        assert_eq!(
            forward,
            [(&"A", &"D", 10_000), (&"B", &"C", 10_000)],
            "{forward:?}"
        );
        let reverse = pair_renames(&new, &old, 7500, &|_, _| true, false);
        assert_eq!(
            reverse,
            [(&"D", &"A", 10_000), (&"C", &"B", 10_000)],
            "{reverse:?}"
        );
        // Constants and immediates are deduplicated; units keep multiplicity.
        let mut f = ScriptFingerprint {
            constants: vec![3, 1, 3, 2],
            immediates: vec![5, 2, 5],
            units: vec![7, 1, 7],
            ..Default::default()
        };
        f.finalize();
        assert_eq!(f.constants, [1, 2, 3]);
        assert_eq!(f.immediates, [2, 5]);
        assert_eq!(f.units, [1, 7, 7]);
        // Deduplicated constants still score as a perfect constant match.
        let old = BTreeMap::from([(&"A", const_fingerprint(&[1, 1, 2]))]);
        let new = BTreeMap::from([(&"C", const_fingerprint(&[1, 2, 2]))]);
        assert_eq!(
            pair_renames(&old, &new, 7500, &|_, _| true, false),
            [(&"A", &"C", 10_000)]
        );
    }

    #[test]
    fn serial_and_parallel_agree_at_and_across_the_cartesian_limit() {
        // 8 x 8 = 64 products exactly trigger the rayon row path.
        let old_keys: Vec<&'static str> = (0..8)
            .map(|i| Box::leak(format!("o{i}").into_boxed_str()) as &'static str)
            .collect();
        let new_keys: Vec<&'static str> = (0..8)
            .map(|i| Box::leak(format!("n{i}").into_boxed_str()) as &'static str)
            .collect();
        let old: BTreeMap<&&'static str, ScriptFingerprint> = old_keys
            .iter()
            .map(|key| (key, op_fingerprint(&[(0x2c, 2)])))
            .collect();
        let new: BTreeMap<&&'static str, ScriptFingerprint> = new_keys
            .iter()
            .map(|key| (key, op_fingerprint(&[(0x2c, 2)])))
            .collect();
        let serial = pair_renames(&old, &new, 7500, &|_, _| true, false);
        let parallel = pair_renames(&old, &new, 7500, &|_, _| true, true);
        assert_eq!(serial, parallel, "cartesian 64");
        // A 65-key oversized component also crosses the parallel threshold.
        assert_eq!(
            crossing_filler_pairs(63, false, false),
            crossing_filler_pairs(63, false, true)
        );
        assert_eq!(
            crossing_filler_pairs(63, true, false),
            crossing_filler_pairs(63, true, true)
        );
        // The top-level driver parallelizes fingerprint building and pair_renames.
        let old_map: BTreeMap<&'static str, ()> = old_keys.iter().map(|&key| (key, ())).collect();
        let new_map: BTreeMap<&'static str, ()> = new_keys.iter().map(|&key| (key, ())).collect();
        let serial = align(
            &old_map,
            &new_map,
            7500,
            false,
            |_, _| op_fingerprint(&[(0x2c, 2)]),
            |_, _| op_fingerprint(&[(0x2c, 2)]),
            |_, _| true,
        );
        let parallel = align(
            &old_map,
            &new_map,
            7500,
            true,
            |_, _| op_fingerprint(&[(0x2c, 2)]),
            |_, _| op_fingerprint(&[(0x2c, 2)]),
            |_, _| true,
        );
        assert_eq!(describe(&serial), describe(&parallel));
    }

    #[test]
    fn pruned_and_unpruned_similarity_agree_bit_for_bit() {
        let mut rng = TestRng(0x0BAD_F00D_1234_5678);
        for case in 0..600 {
            let a = random_fingerprint(&mut rng);
            let b = random_fingerprint(&mut rng);
            for threshold in [0u16, 1, 2_500, 5_000, 7_500, 9_000, 10_000] {
                assert_eq!(
                    a.similarity(&b, threshold),
                    unpruned_similarity(&a, &b, threshold),
                    "case {case} threshold {threshold}"
                );
            }
        }
    }

    /// Fixed-seed splitmix64; no external dependency.
    struct TestRng(u64);

    impl TestRng {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        }

        fn below(&mut self, bound: usize) -> usize {
            debug_assert!(bound > 0);
            (self.next() % bound as u64) as usize
        }
    }

    fn random_fingerprint(rng: &mut TestRng) -> ScriptFingerprint {
        let mut opcodes: FxHashMap<u16, usize> = FxHashMap::default();
        for index in 0..rng.below(5) {
            opcodes.insert(0x2c + index as u16, 1 + rng.below(4));
        }
        let mut constants = Vec::new();
        for _ in 0..rng.below(6) {
            constants.push(rng.below(6) as u128);
        }
        let mut f = ScriptFingerprint {
            opcodes,
            constants,
            total_ops: 0,
            exact: None,
            units: Vec::new(),
            immediates: vec![rng.below(4) as u128],
        };
        f.finalize();
        f
    }

    /// Independent reference for `similarity`: same arithmetic, no upper-bound prune.
    fn unpruned_similarity(
        a: &ScriptFingerprint,
        b: &ScriptFingerprint,
        threshold: u16,
    ) -> Option<u16> {
        fn jaccard(overlap: usize, total: usize) -> u64 {
            (overlap as u64 * 10_000)
                .checked_div(total as u64)
                .unwrap_or(0)
        }
        fn intersection(a: &[u128], b: &[u128]) -> usize {
            let (mut i, mut j, mut count) = (0, 0, 0);
            while i < a.len() && j < b.len() {
                match a[i].cmp(&b[j]) {
                    std::cmp::Ordering::Less => i += 1,
                    std::cmp::Ordering::Greater => j += 1,
                    std::cmp::Ordering::Equal => {
                        count += 1;
                        i += 1;
                        j += 1;
                    }
                }
            }
            count
        }
        let op_overlap: usize = a
            .opcodes
            .iter()
            .map(|(op, &count)| count.min(*b.opcodes.get(op).unwrap_or(&0)))
            .sum();
        if op_overlap == 0 {
            return None;
        }
        let op_total = a.total_ops + b.total_ops - op_overlap;
        let op_score = jaccard(op_overlap, op_total);
        let constant_overlap = intersection(&a.constants, &b.constants);
        let constant_total = a.constants.len() + b.constants.len() - constant_overlap;
        let score = if constant_total == 0 {
            op_score
        } else {
            (op_score * 6 + jaccard(constant_overlap, constant_total) * 4) / 10
        } as u16;
        (score >= threshold).then_some(score)
    }

    const GRAPH_OLD_KEYS: [&str; 6] = ["o0", "o1", "o2", "o3", "o4", "o5"];
    const GRAPH_NEW_KEYS: [&str; 6] = ["n0", "n1", "n2", "n3", "n4", "n5"];

    fn sort_candidates(
        old_keys: &[&&'static str],
        new_keys: &[&&'static str],
        candidates: &mut [Candidate],
    ) {
        candidates.sort_unstable_by(|x, y| {
            y.score
                .cmp(&x.score)
                .then_with(|| y.units.cmp(&x.units))
                .then_with(|| y.immediates.cmp(&x.immediates))
                .then_with(|| {
                    mirrored_pair(old_keys[x.old], new_keys[x.new])
                        .cmp(&mirrored_pair(old_keys[y.old], new_keys[y.new]))
                })
                .then_with(|| x.old.cmp(&y.old))
        });
    }

    fn greedy_marks(candidates: &[Candidate], old_len: usize, new_len: usize) -> Vec<bool> {
        let mut used_old = vec![false; old_len];
        let mut used_new = vec![false; new_len];
        let mut greedy = vec![false; candidates.len()];
        for (index, candidate) in candidates.iter().enumerate() {
            if used_old[candidate.old] || used_new[candidate.new] {
                continue;
            }
            used_old[candidate.old] = true;
            used_new[candidate.new] = true;
            greedy[index] = true;
        }
        greedy
    }

    /// Independent bitmask DP over rows, allowing each row to stay unmatched.
    fn dp_total(n_old: usize, n_new: usize, edges: &[(usize, usize, u16)]) -> u64 {
        let mut dp = vec![0u64; 1usize << n_new];
        for row in 0..n_old {
            let mut next = dp.clone();
            for (mask, &value) in dp.iter().enumerate() {
                for &(old, new, score) in edges {
                    let bit = 1usize << new;
                    if old == row && mask & bit == 0 {
                        let slot = &mut next[mask | bit];
                        *slot = (*slot).max(value + score as u64);
                    }
                }
            }
            dp = next;
        }
        *dp.iter().max().unwrap_or(&0)
    }

    fn component_groups(
        candidates: &[Candidate],
        old_len: usize,
        new_len: usize,
    ) -> BTreeMap<usize, Vec<usize>> {
        let vertices = old_len + new_len;
        let mut parent: Vec<usize> = (0..vertices).collect();
        fn find(parent: &mut [usize], mut index: usize) -> usize {
            let mut root = index;
            while parent[root] != root {
                root = parent[root];
            }
            while parent[index] != root {
                let next = parent[index];
                parent[index] = root;
                index = next;
            }
            root
        }
        fn union(parent: &mut [usize], left: usize, right: usize) {
            let left = find(parent, left);
            let right = find(parent, right);
            if left != right {
                parent[right] = left;
            }
        }
        for candidate in candidates {
            union(&mut parent, candidate.old, old_len + candidate.new);
        }
        let mut groups: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (index, candidate) in candidates.iter().enumerate() {
            let root = find(&mut parent, candidate.old);
            groups.entry(root).or_default().push(index);
        }
        groups
    }

    /// Greedy-only output order: components by their smallest key, candidate order
    /// within each component.
    fn expected_greedy_order(
        candidates: &[Candidate],
        greedy: &[bool],
        old_keys: &[&&'static str],
        new_keys: &[&&'static str],
        old_len: usize,
        new_len: usize,
    ) -> Vec<(&'static str, &'static str, u16)> {
        let groups = component_groups(candidates, old_len, new_len);
        let mut ordered: Vec<(&'static str, Vec<usize>)> = groups
            .into_values()
            .map(|edges| {
                let min = edges
                    .iter()
                    .map(|&index| {
                        let candidate = &candidates[index];
                        (*old_keys[candidate.old]).min(*new_keys[candidate.new])
                    })
                    .min()
                    .expect("component edges");
                (min, edges)
            })
            .collect();
        ordered.sort_unstable_by(|a, b| a.0.cmp(b.0));
        let mut out = Vec::new();
        for (_, edges) in ordered {
            for index in edges {
                if greedy[index] {
                    let candidate = &candidates[index];
                    out.push((
                        *old_keys[candidate.old],
                        *new_keys[candidate.new],
                        candidate.score,
                    ));
                }
            }
        }
        out
    }

    #[test]
    fn seeded_small_graphs_match_independent_bitmask_dp() {
        let mut rng = TestRng(0x5EED_1234_5678_9ABC);
        for case in 0..700 {
            let n_old = 1 + rng.below(6);
            let n_new = 1 + rng.below(6);
            let old_values: Vec<&'static str> = GRAPH_OLD_KEYS[..n_old].to_vec();
            let new_values: Vec<&'static str> = GRAPH_NEW_KEYS[..n_new].to_vec();
            let mut candidates = Vec::new();
            for old in 0..n_old {
                for new in 0..n_new {
                    if rng.below(100) >= 55 {
                        continue;
                    }
                    let score = if rng.below(4) == 0 {
                        [1_000u16, 5_000, 7_500, 10_000][rng.below(4)]
                    } else {
                        (1 + rng.below(10_000)) as u16
                    };
                    let units = [0u16, 5_000, 10_000][rng.below(3)];
                    let immediates = [0u16, 5_000, 10_000][rng.below(3)];
                    candidates.push(Candidate {
                        old,
                        new,
                        score,
                        units,
                        immediates,
                    });
                }
            }
            let old_keys: Vec<&&'static str> = old_values.iter().collect();
            let new_keys: Vec<&&'static str> = new_values.iter().collect();
            sort_candidates(&old_keys, &new_keys, &mut candidates);
            let greedy = greedy_marks(&candidates, n_old, n_new);
            let edges: Vec<(usize, usize, u16)> =
                candidates.iter().map(|c| (c.old, c.new, c.score)).collect();
            let optimum = dp_total(n_old, n_new, &edges);
            let greedy_total: u64 = candidates
                .iter()
                .enumerate()
                .filter(|(index, _)| greedy[*index])
                .map(|(_, candidate)| candidate.score as u64)
                .sum();
            assert!(optimum >= greedy_total, "case {case}");
            let forward = hungarian_improvements(&candidates, &greedy, &old_keys, &new_keys);
            let forward: Vec<(&'static str, &'static str, u16)> = forward
                .into_iter()
                .map(|(a, b, score)| (*a, *b, score))
                .collect();
            let chosen_total: u64 = forward.iter().map(|&(_, _, score)| score as u64).sum();
            assert_eq!(chosen_total, optimum, "case {case}");
            // Validity: every emitted pair is a real candidate edge and no key repeats.
            let edge_score: BTreeMap<(&'static str, &'static str), u16> = candidates
                .iter()
                .map(|candidate| {
                    (
                        (*old_keys[candidate.old], *new_keys[candidate.new]),
                        candidate.score,
                    )
                })
                .collect();
            let mut old_seen = BTreeSet::new();
            let mut new_seen = BTreeSet::new();
            for &(a, b, score) in &forward {
                assert_eq!(edge_score.get(&(a, b)), Some(&score), "case {case}");
                assert!(old_seen.insert(a), "duplicate old key in case {case}");
                assert!(new_seen.insert(b), "duplicate new key in case {case}");
            }
            // Per component: a tie keeps exactly the greedy pairs; otherwise the
            // component reaches its independent optimum.
            let groups = component_groups(&candidates, n_old, n_new);
            let out_edges: Vec<usize> = forward
                .iter()
                .map(|&(a, b, _)| {
                    candidates
                        .iter()
                        .position(|candidate| {
                            *old_keys[candidate.old] == a && *new_keys[candidate.new] == b
                        })
                        .expect("emitted pair is a candidate")
                })
                .collect();
            for group in groups.values() {
                let comp_edges: Vec<(usize, usize, u16)> =
                    group.iter().map(|&index| edges[index]).collect();
                let comp_optimum = dp_total(n_old, n_new, &comp_edges);
                let comp_greedy: u64 = group
                    .iter()
                    .filter(|&&index| greedy[index])
                    .map(|&index| candidates[index].score as u64)
                    .sum();
                let comp_out: Vec<usize> = out_edges
                    .iter()
                    .copied()
                    .filter(|index| group.contains(index))
                    .collect();
                let comp_chosen: u64 = comp_out
                    .iter()
                    .map(|&index| candidates[index].score as u64)
                    .sum();
                assert_eq!(comp_chosen, comp_optimum, "case {case}");
                if comp_optimum == comp_greedy {
                    let expected: Vec<usize> = group
                        .iter()
                        .copied()
                        .filter(|&index| greedy[index])
                        .collect();
                    assert_eq!(comp_out, expected, "tied component changed case {case}");
                }
            }
            if optimum == greedy_total {
                assert_eq!(
                    forward,
                    expected_greedy_order(&candidates, &greedy, &old_keys, &new_keys, n_old, n_new),
                    "global tie must keep greedy order in case {case}"
                );
            }
            // Complete ordered mirror: swap the sides and every emitted pair.
            let rev_old_keys: Vec<&&'static str> = new_values.iter().collect();
            let rev_new_keys: Vec<&&'static str> = old_values.iter().collect();
            let mut rev_candidates: Vec<Candidate> = candidates
                .iter()
                .map(|candidate| Candidate {
                    old: candidate.new,
                    new: candidate.old,
                    score: candidate.score,
                    units: candidate.units,
                    immediates: candidate.immediates,
                })
                .collect();
            sort_candidates(&rev_old_keys, &rev_new_keys, &mut rev_candidates);
            let rev_greedy = greedy_marks(&rev_candidates, n_new, n_old);
            let reverse =
                hungarian_improvements(&rev_candidates, &rev_greedy, &rev_old_keys, &rev_new_keys);
            let reverse: Vec<(&'static str, &'static str, u16)> = reverse
                .into_iter()
                .map(|(a, b, score)| (*b, *a, score))
                .collect();
            assert_eq!(forward, reverse, "ordered mirror in case {case}");
        }
    }
}
