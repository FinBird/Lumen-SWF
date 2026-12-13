//! Small pure helpers shared by the diff modules.
//!
//! Everything here is a formatting or set-comparison utility: no diff state, no I/O. The
//! hashing entry points all funnel into [`crate::digest`], so the diff never picks its own
//! algorithm — `blake3` is the one content digest the whole module tree uses.

use std::collections::BTreeMap;

use blake3::Hasher;

use super::{DiffOptions, FieldChange};
use crate::digest;

/// Lowercase hex of arbitrary bytes, two characters per byte.
pub(super) fn hex_bytes(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &byte in bytes {
        out.push(HEX[(byte >> 4) as usize] as char);
        out.push(HEX[(byte & 0x0f) as usize] as char);
    }
    out
}

/// Lowercase hex of a finished 256-bit digest.
pub(super) fn digest_hex(digest: [u8; 32]) -> String {
    hex_bytes(&digest)
}

/// The content digest of `bytes` as lowercase hex.
pub(super) fn hash_hex(bytes: &[u8]) -> String {
    digest_hex(digest::content(bytes))
}

/// The lowercase hex of a finished hasher.
pub(super) fn finalize_hex(hasher: Hasher) -> String {
    digest_hex(*hasher.finalize().as_bytes())
}

/// Feeds one framed record into `hasher`: a label, the payload length, then the payload.
///
/// The length prefix is what makes the framing injective — without it `("ab", "c")` and
/// `("a", "bc")` would hash the same bytes, so two different tag sequences could read as
/// identical.
pub(super) fn update_framed(hasher: &mut Hasher, label: u16, data: &[u8]) {
    hasher.update(&label.to_le_bytes());
    hasher.update(&(data.len() as u64).to_le_bytes());
    hasher.update(data);
}

/// Every field of two string maps whose value differs, in key order.
///
/// A key present on one side only compares against the empty value, which is how an added or
/// removed field becomes a single `FieldChange` rather than a pair of insertions.
pub(super) fn diff_field_maps<K>(old: &BTreeMap<K, String>, new: &BTreeMap<K, String>) -> Vec<FieldChange>
where
    K: Ord + ToString,
{
    old.keys()
        .chain(new.keys())
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .filter_map(|key| {
            let old_value = old.get(key).cloned().unwrap_or_default();
            let new_value = new.get(key).cloned().unwrap_or_default();
            (old_value != new_value).then(|| FieldChange {
                field: key.to_string(),
                old: old_value,
                new: new_value,
            })
        })
        .collect()
}

/// Prefix/glob filter on a script FQN or asset key: `None` matches everything, a plain
/// pattern is a prefix, and `*`/`?` switch to glob matching.
pub(super) fn matches_filter(opts: &DiffOptions, key: &str) -> bool {
    let Some(pattern) = opts.filter.as_deref() else {
        return true;
    };
    if !pattern.contains(['*', '?']) {
        return key.starts_with(pattern);
    }
    let pattern: Vec<_> = pattern.chars().collect();
    let key: Vec<_> = key.chars().collect();
    let (mut p, mut k) = (0, 0);
    let mut star = None;
    while k < key.len() {
        match pattern.get(p) {
            Some('*') => {
                star = Some((p, k));
                p += 1;
            }
            Some(&ch) if ch == '?' || ch == key[k] => {
                p += 1;
                k += 1;
            }
            _ => {
                let Some((after, start)) = star else {
                    return false;
                };
                k = start + 1;
                p = after + 1;
                star = Some((after, k));
            }
        }
    }
    pattern[p..].iter().all(|&ch| ch == '*')
}
