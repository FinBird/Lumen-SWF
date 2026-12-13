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

    fn fingerprint(counts: &[usize], exact: &[u8]) -> ScriptFingerprint {
        let mut fp = ScriptFingerprint {
            opcodes: (0u16..)
                .zip(counts.iter().copied())
                .filter(|&(_, n)| n != 0)
                .collect(),
            exact: Some(exact.to_vec()),
            ..Default::default()
        };
        fp.finalize();
        fp
    }

    #[test]
    fn exact_locks() {
        let mut old = BTreeMap::from([(&1, fingerprint(&[4], b"x"))]);
        let new = BTreeMap::from([(&3, fingerprint(&[0, 3], b"x"))]);
        assert_eq!(
            pair_renames(&old, &new, 7500, &|_, _| true, false),
            [(&1, &3, 10000)]
        );
        assert!(pair_renames(&old, &new, 0, &|_, _| true, false).is_empty());
        assert!(pair_renames(&old, &new, 7500, &|_, _| false, false).is_empty());

        // Duplicate bytes unlock the exact pair. Only key 2 reaches the threshold.
        old.insert(&2, fingerprint(&[0, 4], b"x"));
        assert_eq!(
            pair_renames(&old, &new, 7500, &|_, _| true, false),
            [(&2, &3, 7500)]
        );
        assert!(pair_renames(&old, &new, 7501, &|_, _| true, false).is_empty());
    }

    #[test]
    fn equal_totals_keep_greedy() {
        // Both assignments score 9000. The best single edge must keep priority.
        let old = BTreeMap::from([(&1, fingerprint(&[3], &[])), (&2, fingerprint(&[8], &[]))]);
        let new = BTreeMap::from([(&3, fingerprint(&[6], &[])), (&4, fingerprint(&[20], &[]))]);
        assert_eq!(
            pair_renames(&old, &new, 1000, &|_, _| true, false),
            [(&2, &3, 7500), (&1, &4, 1500)]
        );
    }

    #[test]
    fn component_limit_is_local() {
        // Both components benefit from crossing the pairs. Only the first can exceed the limit.
        let keys: Vec<_> = (0..=HUNGARIAN_MAX_NODES + 6).collect();
        let [a, b, x, y, c, d, u, v, fillers @ ..] = keys.as_slice() else {
            unreachable!()
        };
        let mut old = BTreeMap::from([
            (a, fingerprint(&[10, 8, 7], &[])),
            (b, fingerprint(&[8, 7, 4], &[])),
            (c, fingerprint(&[0, 0, 0, 10, 8, 7], &[])),
            (d, fingerprint(&[0, 0, 0, 8, 7, 4], &[])),
        ]);
        let new = BTreeMap::from([
            (x, fingerprint(&[11, 8, 3], &[])),
            (y, fingerprint(&[11, 10, 4], &[])),
            (u, fingerprint(&[0, 0, 0, 11, 8, 3], &[])),
            (v, fingerprint(&[0, 0, 0, 11, 10, 4], &[])),
        ]);
        let (last, rest) = fillers.split_last().unwrap();
        old.extend(rest.iter().map(|k| (k, fingerprint(&[9, 8], &[]))));
        assert_eq!(
            pair_renames(&old, &new, 7500, &|_, _| true, false),
            [(a, y, 7857), (b, x, 7826), (c, v, 7857), (d, u, 7826)]
        );
        old.insert(last, fingerprint(&[9, 8], &[]));
        assert_eq!(
            pair_renames(&old, &new, 7500, &|_, _| true, false),
            [(a, x, 8076), (b, y, 7600), (c, v, 7857), (d, u, 7826)]
        );
        assert_eq!(
            pair_renames(&new, &old, 7500, &|_, _| true, false),
            [(x, a, 8076), (y, b, 7600), (v, c, 7857), (u, d, 7826)]
        );
    }
}
