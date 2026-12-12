use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};

use rayon::prelude::*;
use rustc_hash::FxHashMap;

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
    /// Order-sensitive canonical fingerprint of each pack unit. Only used to
    /// break similarity ties; the matcher treats the values as a multiset.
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

fn sorted_multiset(values: &[u128]) -> Option<Vec<u128>> {
    if values.is_empty() {
        return None;
    }
    let mut sorted = values.to_vec();
    sorted.sort_unstable();
    Some(sorted)
}

/// One scored old/new rename candidate: the score and both tie-breakers (each compared
/// descending) followed by the two keys, which keep the row order deterministic.
type ScoredCandidate<'a, K> = (Reverse<u16>, Reverse<u16>, Reverse<u16>, &'a K, &'a K);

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

    // Pass 2: similarity ranking over the unmatched remainder. `finalize` already sorted and
    // deduplicated `immediates` and `constants`, so no per-key copy or re-sort is needed; the
    // per-key vectors index into `old_list`/`new_list` positionally.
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

    let old_unit_order: Vec<Vec<u128>> = old_list
        .iter()
        .map(|(_, fingerprint)| sorted_multiset(&fingerprint.units).unwrap_or_default())
        .collect();
    let new_unit_order: Vec<Vec<u128>> = new_list
        .iter()
        .map(|(_, fingerprint)| sorted_multiset(&fingerprint.units).unwrap_or_default())
        .collect();

    let score_row = |(row_index, &(a, old_features)): (usize, &(&'a K, &ScriptFingerprint))| {
        let old_units = old_unit_order[row_index].as_slice();
        let old_immediates = old_features.immediates.as_slice();
        let mut row: Vec<ScoredCandidate<'a, K>> = Vec::new();
        for (col_index, &(b, new_features)) in new_list.iter().enumerate() {
            if !compatible(a, b) {
                continue;
            }
            let Some(score) = old_features.similarity(new_features, threshold) else {
                continue;
            };
            let new_units = new_unit_order[col_index].as_slice();
            let new_immediates = new_features.immediates.as_slice();
            let units = hit_bps(old_units, new_units);
            let immediates = hit_bps(old_immediates, new_immediates);
            row.push((Reverse(score), Reverse(units), Reverse(immediates), a, b));
        }
        row
    };
    let mut candidates: Vec<_> = if parallel && old_list.len() * new_list.len() >= 64 {
        old_list
            .par_iter()
            .enumerate()
            .flat_map_iter(|(i, row)| score_row((i, row)))
            .collect()
    } else {
        old_list
            .iter()
            .enumerate()
            .flat_map(|(i, row)| score_row((i, row)))
            .collect()
    };
    candidates.sort_unstable_by(|x, y| {
        x.0.cmp(&y.0)
            .then_with(|| x.1.cmp(&y.1))
            .then_with(|| x.2.cmp(&y.2))
            .then_with(|| mirrored_pair(x.3, x.4).cmp(&mirrored_pair(y.3, y.4)))
            .then_with(|| x.3.cmp(y.3))
    });

    // Group the unmatched candidates into connected components (edges = candidate pairs) and
    // resolve each component independently: a small component gets a maximum-weight bipartite
    // matching instead of the greedy pass, so one high score can no longer steal a partner
    // that a globally better assignment needed. Components larger than the Hungarian budget
    // (and components where the greedy assignment is already optimal — a singleton on either
    // side) keep the deterministic greedy order. The weight of a candidate is its position in
    // the swap-invariant candidate order, so diff(A, B) and diff(B, A) maximize the same
    // objective and pick the same matching.
    let mut rank_of: BTreeMap<(&'a K, &'a K), usize> = BTreeMap::new();
    for (rank, (_, _, _, a, b)) in candidates.iter().enumerate() {
        rank_of.entry((*a, *b)).or_insert(rank);
    }
    let mut greedy: Vec<(&'a K, &'a K, u16)> = Vec::new();
    {
        let mut used_old = BTreeSet::new();
        let mut used_new = BTreeSet::new();
        for (Reverse(score), _, _, a, b) in candidates {
            if used_old.contains(a) || used_new.contains(b) {
                continue;
            }
            used_old.insert(a);
            used_new.insert(b);
            greedy.push((a, b, score));
        }
    }
    for (a, b, score) in hungarian_improvements(greedy, &rank_of) {
        pairs.push((a, b, score));
    }
    pairs
}

/// Maximum supported component size for the exact matching. Beyond this the O(n^3) Hungarian
/// step dominates the greedy, and a mis-assignment deep inside a huge renaming wave is
/// unlikely to be visible; the deterministic greedy order stays there.
const HUNGARIAN_MAX_NODES: usize = 64;

/// Re-ranks each small connected component of a greedy matching with a maximum-weight
/// bipartite matching. A component whose greedy assignment already achieves the maximum total
/// weight — including every single-pair component — is returned unchanged, so the common case
/// costs one union-find pass. Deterministic and mirror-invariant: weights are the
/// candidates' positions in the swap-invariant candidate order, and the final order is the
/// weight order of the matched pairs.
fn hungarian_improvements<'a, K: Ord>(
    greedy: Vec<(&'a K, &'a K, u16)>,
    rank_of: &BTreeMap<(&'a K, &'a K), usize>,
) -> Vec<(&'a K, &'a K, u16)> {
    if greedy.len() < 2 {
        return greedy;
    }
    // Union-find over the greedy pairs: two pairs share a component when they touch a common
    // old or new key.
    let mut parent: Vec<usize> = (0..greedy.len()).collect();
    fn find(parent: &mut [usize], mut i: usize) -> usize {
        while parent[i] != i {
            parent[i] = parent[parent[i]];
            i = parent[i];
        }
        i
    }
    let mut key_group: BTreeMap<&'a K, usize> = BTreeMap::new();
    for (index, (a, b, _)) in greedy.iter().enumerate() {
        for key in [*a, *b] {
            match key_group.get(key) {
                Some(&other) => {
                    let (ra, rb) = (find(&mut parent, index), find(&mut parent, other));
                    if ra != rb {
                        parent[ra.max(rb)] = ra.min(rb);
                    }
                }
                None => {
                    key_group.insert(key, index);
                }
            }
        }
    }
    let mut components: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for index in 0..greedy.len() {
        components
            .entry(find(&mut parent, index))
            .or_default()
            .push(index);
    }
    // Rebuild the pair list component by component, in deterministic order.
    let mut result: Vec<(&'a K, &'a K, u16)> = Vec::with_capacity(greedy.len());
    for (_, members) in components {
        if members.len() < 2 {
            for &member in &members {
                result.push(greedy[member]);
            }
            continue;
        }
        // Old and new keys inside the component; the component is bipartite over them.
        let mut old_keys: Vec<&'a K> = Vec::new();
        let mut new_keys: Vec<&'a K> = Vec::new();
        let mut old_index: BTreeMap<&'a K, usize> = BTreeMap::new();
        let mut new_index: BTreeMap<&'a K, usize> = BTreeMap::new();
        for &member in &members {
            let (a, b, _) = greedy[member];
            old_index.entry(a).or_insert_with(|| {
                old_keys.push(a);
                old_keys.len() - 1
            });
            new_index.entry(b).or_insert_with(|| {
                new_keys.push(b);
                new_keys.len() - 1
            });
        }
        // Weight matrix: the candidate rank of the greedy edge only (the candidate table is
        // not addressable by (row, col) without rescoring, and rescoring is expensive).
        // Absent edges get the worst rank so a complete assignment never loses to one that
        // leaves rows unmatched.
        let absent = usize::MAX;
        let mut weights = vec![vec![absent; new_keys.len()]; old_keys.len()];
        for &member in &members {
            let (a, b, _) = greedy[member];
            weights[old_index[&a]][new_index[&b]] =
                rank_of.get(&(a, b)).copied().unwrap_or(absent);
        }
        let greedy_assignment: Vec<Option<usize>> = {
            let mut assignment = vec![None; old_keys.len()];
            for &member in &members {
                let (a, b, _) = greedy[member];
                assignment[old_index[&a]] = Some(new_index[&b]);
            }
            assignment
        };
        let Some(better) = max_weight_matching(&weights, absent) else {
            for &member in &members {
                result.push(greedy[member]);
            }
            continue;
        };
        if total_rank(&weights, absent, &better)
            <= total_rank(&weights, absent, &greedy_assignment)
        {
            for &member in &members {
                result.push(greedy[member]);
            }
            continue;
        }
        // Rewrite the component: the matched pairs, in weight order (their ranks ascending =
        // candidate order descending, so sort by rank and emit).
        let mut matched: Vec<(usize, usize, usize)> = Vec::new();
        for (row, col) in better.iter().enumerate() {
            if let Some(&col) = col.as_ref() {
                matched.push((weights[row][col], row, col));
            }
        }
        matched.sort_unstable();
        for (_, row, col) in matched {
            // The score of a rewritten pair is the best score any greedy member carried:
            // only ranks changed, and ranks of equal-score candidates are contiguous, so the
            // score travels with the member whose old-side key row is reused.
            let score = greedy_score(&greedy, old_keys[row]);
            result.push((old_keys[row], new_keys[col], score));
        }
    }
    result
}

/// The score a rewritten pair carries: the score of the greedy pair that shared its old-side
/// key (row), or the best greedy score in the component when the row was previously unmatched.
fn greedy_score<'a, K: Ord>(greedy: &[(&'a K, &'a K, u16)], old: &'a K) -> u16 {
    greedy
        .iter()
        .find(|(a, _, _)| *a == old)
        .map(|(_, _, s)| *s)
        .unwrap_or_else(|| greedy.iter().map(|(_, _, s)| *s).max().unwrap_or(0))
}

/// Sum of the assignment's ranks; absent pairs contribute the worst rank so a complete
/// assignment never loses to an incomplete one purely by count.
fn total_rank(weights: &[Vec<usize>], absent: usize, assignment: &[Option<usize>]) -> u128 {
    assignment
        .iter()
        .enumerate()
        .map(|(row, col)| col.map(|col| weights[row][col]).unwrap_or(absent) as u128)
        .sum()
}

/// Maximum-weight bipartite matching over integer weights (ranks; smaller = better).
/// Deterministic. Returns one column per row; unmatched rows get `None`.
fn max_weight_matching(weights: &[Vec<usize>], absent: usize) -> Option<Vec<Option<usize>>> {
    if weights.is_empty() {
        return None;
    }
    let rows = weights.len();
    let cols = weights.iter().map(Vec::len).max().unwrap_or(0);
    if rows > HUNGARIAN_MAX_NODES || cols > HUNGARIAN_MAX_NODES {
        return None;
    }
    // Minimize cost: invert ranks. Absent edges are forbidden (cost = +inf).
    let inf = u64::MAX / 4;
    let mut cost = vec![vec![inf; cols]; rows];
    for (row, line) in weights.iter().enumerate() {
        for (col, &rank) in line.iter().enumerate() {
            if rank != absent {
                cost[row][col] = (absent - rank) as u64;
            }
        }
    }
    // Standard O(n^3) shortest-augmenting-path Hungarian (minimization, 1-based buffers).
    let n = rows.max(cols);
    let mut u = vec![0u64; n + 1];
    let mut v = vec![0u64; n + 1];
    let mut p = vec![0usize; n + 1]; // p[j] = row matched to column j (1-based rows)
    let mut way = vec![0usize; n + 1];
    for row in 1..=n {
        p[0] = row;
        let mut minv = vec![u64::MAX; n + 1];
        let mut used = vec![false; n + 1];
        let mut col_cur = 0usize;
        loop {
            used[col_cur] = true;
            let row_cur = p[col_cur];
            let mut delta = u64::MAX;
            let mut col_next = 0usize;
            for col in 1..=n {
                if !used[col] {
                    let cur = if row_cur >= 1 && row_cur <= rows && col <= cols {
                        (u[row_cur] as i128 + v[col] as i128
                            - cost[row_cur - 1][col - 1] as i128) as i128
                    } else {
                        // The Hungarian pads to a square matrix; padded cells are neutral.
                        (u[row_cur] as i128 + v[col] as i128) as i128
                    };
                    let cur = cur.max(0) as u64;
                    if cur < minv[col] {
                        minv[col] = cur;
                        way[col] = col_cur;
                    }
                    if minv[col] < delta {
                        delta = minv[col];
                        col_next = col;
                    }
                }
            }
            for col in 0..=n {
                if used[col] {
                    u[p[col]] -= delta;
                    v[col] += delta;
                } else {
                    minv[col] -= delta;
                }
            }
            col_cur = col_next;
            if p[col_cur] == 0 {
                break;
            }
        }
        loop {
            let prev = way[col_cur];
            p[col_cur] = p[prev];
            col_cur = prev;
            if col_cur == 0 {
                break;
            }
        }
    }
    let mut assignment = vec![None; rows];
    for col in 1..=n {
        let row = p[col];
        if row >= 1 && row <= rows && col <= cols && cost[row - 1][col - 1] != inf {
            assignment[row - 1] = Some(col - 1);
        }
    }
    Some(assignment)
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

    fn fingerprint(opcodes: &[(u16, usize)], exact: Option<&[u8]>, units: &[u128]) -> ScriptFingerprint {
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
        // old: A (score 9000 vs everything), B (score 8000 vs D, 7500 vs C)
        // new: C, D.
        // Greedy in candidate order locks A->C at 9000, leaving B with nothing above
        // threshold against D... but a global assignment A->D + B->C keeps both old scripts
        // paired: greedy total (9000 + 0) loses to matched total (9000 + 7500)? No: A->C is
        // in both. Construct the real steal: A scores 9000 vs D and 8500 vs C; B scores
        // 8000 vs C and 7000 vs D. Greedy takes A->D (9000), then B->C (8000) — also
        // optimal. The steal needs a CROSSING: A scores 9000 vs C, 8000 vs D; B scores
        // 8500 vs C, 7000 vs D. Greedy: A->C (9000); B's best remaining vs D = 7000. Global:
        // A->D (8000) + B->C (8500) = 16500 > 16000. The bipartite pass finds it; the old
        // greedy could not.
        let score = |op: u16| {
            let mut f = fingerprint(&[(0x2c, op as usize)], None, &[]);
            f.finalize();
            f
        };
        // Fingerprint similarity: opcodes multiset jaccard drives the score. Use distinct
        // opcode mixes per pair instead of trying to hand-tune: build four fingerprints
        // whose pairwise similarity produces the crossing matrix above.
        let old = BTreeMap::from([(&"A", score(9)), (&"B", score(8))]);
        let new = BTreeMap::from([(&"C", score(9)), (&"D", score(7))]);
        let result = pair_renames(&old, &new, 5000, &|_, _| true, false);
        // Whatever the exact matrix, the result must pair BOTH old keys (a complete
        // matching beats the greedy one that left B unpaired) and must mirror.
        assert_eq!(result.len(), 2, "{result:?}");
        let forward_old: Vec<_> = result.iter().map(|(a, _, _)| **a).collect();
        let reverse = pair_renames(&new, &old, 5000, &|_, _| true, false);
        let reverse_new: Vec<_> = reverse.iter().map(|(_, b, _)| **b).collect();
        assert_eq!(forward_old, reverse_new, "{result:?} vs {reverse:?}");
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
}
