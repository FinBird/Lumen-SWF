use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct ScriptFingerprint {
    pub opcodes: BTreeMap<String, usize>,
    pub constants: BTreeSet<String>,
}

impl ScriptFingerprint {
    fn similarity(&self, other: &Self) -> u16 {
        fn jaccard(overlap: usize, total: usize) -> u64 {
            (overlap as u64 * 10_000).checked_div(total as u64).unwrap_or(0)
        }
        let op_overlap = self
            .opcodes
            .iter()
            .map(|(op, &count)| count.min(*other.opcodes.get(op).unwrap_or(&0)))
            .sum::<usize>();
        if op_overlap == 0 {
            return 0;
        }
        let op_total = self.opcodes.values().chain(other.opcodes.values()).sum::<usize>() - op_overlap;
        let op_score = jaccard(op_overlap, op_total);
        let constant_overlap = self.constants.intersection(&other.constants).count();
        let constant_total = self.constants.len() + other.constants.len() - constant_overlap;
        let score = if constant_total == 0 {
            op_score
        } else {
            (op_score * 6 + jaccard(constant_overlap, constant_total) * 4) / 10
        };
        score as u16
    }
}

/// Pair each candidate at most once, preferring higher scores, then older and newer keys in order.
fn pair_renames<'a, K: Ord>(
    old: &BTreeMap<&'a K, ScriptFingerprint>,
    new: &BTreeMap<&'a K, ScriptFingerprint>,
    threshold: u16,
    compatible: impl Fn(&K, &K) -> bool,
) -> Vec<(&'a K, &'a K, u16)> {
    if threshold == 0 {
        return Vec::new();
    }
    let mut candidates = Vec::new();
    for (&a, old_features) in old {
        for (&b, new_features) in new {
            if compatible(a, b) {
                let score = old_features.similarity(new_features);
                if score >= threshold {
                    candidates.push((Reverse(score), a, b));
                }
            }
        }
    }
    candidates.sort_unstable();
    let mut used_old = BTreeSet::new();
    let mut used_new = BTreeSet::new();
    candidates
        .into_iter()
        .filter_map(|(Reverse(score), a, b)| {
            if used_old.contains(a) || used_new.contains(b) {
                return None;
            }
            used_old.insert(a);
            used_new.insert(b);
            Some((a, b, score))
        })
        .collect()
}

pub(super) enum Pair<'a, K> {
    Same(&'a K),
    Renamed(&'a K, &'a K, u16),
    Added(&'a K),
    Removed(&'a K),
}

pub(super) fn align<'a, K: Ord, V>(
    old: &'a BTreeMap<K, V>,
    new: &'a BTreeMap<K, V>,
    threshold: u16,
    old_fingerprint: impl Fn(&V) -> ScriptFingerprint,
    new_fingerprint: impl Fn(&V) -> ScriptFingerprint,
    compatible: impl Fn(&K, &K) -> bool,
) -> Vec<Pair<'a, K>> {
    let mut pairs = Vec::new();
    let mut old_only: BTreeSet<_> = old.keys().filter(|k| !new.contains_key(*k)).collect();
    let mut new_only: BTreeSet<_> = new.keys().filter(|k| !old.contains_key(*k)).collect();
    pairs.extend(old.keys().filter(|k| new.contains_key(*k)).map(Pair::Same));
    if threshold > 0 && !old_only.is_empty() && !new_only.is_empty() {
        let old_features = old_only.iter().map(|&k| (k, old_fingerprint(&old[k]))).collect();
        let new_features = new_only.iter().map(|&k| (k, new_fingerprint(&new[k]))).collect();
        for (a, b, score) in pair_renames(&old_features, &new_features, threshold, compatible) {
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

    #[test]
    fn matches_by_score_then_lexicographic_key() {
        let fingerprint = || ScriptFingerprint {
            opcodes: BTreeMap::from([("pushstring".into(), 2), ("returnvoid".into(), 1)]),
            constants: BTreeSet::from(["shared".into()]),
        };
        let old = BTreeMap::from([(&"old-a", fingerprint()), (&"old-b", fingerprint())]);
        let new = BTreeMap::from([(&"new-a", fingerprint()), (&"new-b", fingerprint())]);
        assert_eq!(
            pair_renames(&old, &new, 7500, |_, _| true),
            [(&"old-a", &"new-a", 10_000), (&"old-b", &"new-b", 10_000)]
        );
        assert!(pair_renames(&old, &new, 0, |_, _| true).is_empty());
    }
}
