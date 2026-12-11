//! Pairing for ABC containers that could not be indexed.
//!
//! A container whose ABC failed to parse (or whose pack enumeration was blocked) still has
//! exact bytes, so it can be paired and reported as incomplete instead of reading as
//! unchanged. Pairing prefers an exact `(hash, location)` match, then an exact hash, then the
//! DoABC2 name, and finally the container's ordinal, so identical corrupt entries stay
//! aligned and only genuinely unmatched ones are reported on their own side.

use super::*;
use crate::export::inspection::{AbcView, InputView};
use crate::diff::ScriptIncomplete;
use super::scripts::As3PairIndex;

pub(in crate::diff) struct IncompleteAbc {
    location: String,
    doabc2_name: Option<String>,
    raw_hash: [u8; 32],
    reason: String,
}

pub(in crate::diff) fn incomplete_abc_list(inventory: &InputView<'_>) -> Vec<IncompleteAbc> {
    let mut out = Vec::new();
    for view in inventory.abcs() {
        if let Some(reason) = parse_or_block_reason(&view) {
            let raw_hash = Sha256::digest(view.raw_abc().unwrap_or_else(|| view.raw_tag())).into();
            let location = format!(
                "[{}]",
                view.tag_path()
                    .iter()
                    .map(usize::to_string)
                    .collect::<Vec<_>>()
                    .join("/")
            );
            let doabc2_name = view.name().filter(|n| !n.is_empty()).map(str::to_owned);
            out.push(IncompleteAbc {
                location,
                doabc2_name,
                raw_hash,
                reason,
            });
        }
    }
    out
}

/// Why this ABC's scripts cannot be compared, or `None` when its packs indexed normally.
pub(in crate::diff) fn parse_or_block_reason(view: &AbcView<'_>) -> Option<String> {
    if let Some(e) = view.parse_error() {
        return Some(format!("ABC failed to parse: {e}"));
    }
    if view.enumeration_blocked() {
        return Some("pack enumeration blocked: a class trait points outside its pool".into());
    }
    if view.abc().is_none() || !view.absence_trustworthy() {
        return Some("ABC coverage is incomplete because the tag or its references are damaged".into());
    }
    None
}

pub(in crate::diff) fn pair_incomplete_list(
    old_side: &[IncompleteAbc],
    new_side: &[IncompleteAbc],
    report: &mut super::DiffReport,
) {
    let mut used_old = vec![false; old_side.len()];
    let mut used_new = vec![false; new_side.len()];
    let mut pairs: Vec<(Option<usize>, Option<usize>)> = Vec::new();

    // Pass 0: exact (raw_hash, location) matches first so identical corrupt entries align symmetrically.
    for (oi, a) in old_side.iter().enumerate() {
        if used_old[oi] {
            continue;
        }
        if let Some(ni) = new_side
            .iter()
            .enumerate()
            .find(|&(ni, b)| !used_new[ni] && b.raw_hash == a.raw_hash && b.location == a.location)
            .map(|(ni, _)| ni)
        {
            used_old[oi] = true;
            used_new[ni] = true;
            pairs.push((Some(oi), Some(ni)));
        }
    }

    // Pass 1: remaining exact raw_hash matches (ordered symmetrically by location).
    for (oi, a) in old_side.iter().enumerate() {
        if used_old[oi] {
            continue;
        }
        let hit = new_side
            .iter()
            .enumerate()
            .filter(|&(ni, b)| !used_new[ni] && b.raw_hash == a.raw_hash)
            .min_by(|&(_, b1), &(_, b2)| b1.location.cmp(&b2.location))
            .map(|(ni, _)| ni);
        if let Some(ni) = hit {
            used_old[oi] = true;
            used_new[ni] = true;
            pairs.push((Some(oi), Some(ni)));
        }
    }

    // Pass 2a: exact (non-empty DoABC2 name, location) match.
    for (oi, a) in old_side.iter().enumerate() {
        if used_old[oi] {
            continue;
        }
        let Some(name) = a.doabc2_name.as_deref() else {
            continue;
        };
        if let Some(ni) = new_side
            .iter()
            .enumerate()
            .find(|&(ni, b)| !used_new[ni] && b.doabc2_name.as_deref() == Some(name) && b.location == a.location)
            .map(|(ni, _)| ni)
        {
            used_old[oi] = true;
            used_new[ni] = true;
            pairs.push((Some(oi), Some(ni)));
        }
    }

    // Pass 2b: remaining non-empty DoABC2 name match.
    for (oi, a) in old_side.iter().enumerate() {
        if used_old[oi] {
            continue;
        }
        let Some(name) = a.doabc2_name.as_deref() else {
            continue;
        };
        let hit = new_side
            .iter()
            .enumerate()
            .filter(|&(ni, b)| !used_new[ni] && b.doabc2_name.as_deref() == Some(name))
            .min_by(|&(_, b1), &(_, b2)| b1.location.cmp(&b2.location))
            .map(|(ni, _)| ni);
        if let Some(ni) = hit {
            used_old[oi] = true;
            used_new[ni] = true;
            pairs.push((Some(oi), Some(ni)));
        }
    }

    // Pass 3: exact tag_path location match.
    for (oi, a) in old_side.iter().enumerate() {
        if used_old[oi] {
            continue;
        }
        if let Some(ni) = new_side
            .iter()
            .enumerate()
            .find(|&(ni, b)| !used_new[ni] && b.location == a.location)
            .map(|(ni, _)| ni)
        {
            used_old[oi] = true;
            used_new[ni] = true;
            pairs.push((Some(oi), Some(ni)));
        }
    }

    // Remaining unpaired entries.
    for (oi, &used) in used_old.iter().enumerate() {
        if !used {
            pairs.push((Some(oi), None));
        }
    }
    for (ni, &used) in used_new.iter().enumerate() {
        if !used {
            pairs.push((None, Some(ni)));
        }
    }

    for (oi, ni) in pairs {
        match (oi, ni) {
            (Some(oi), Some(ni)) => {
                let (a, b) = (&old_side[oi], &new_side[ni]);
                let location = if a.location == b.location {
                    a.location.clone()
                } else if a.location <= b.location {
                    format!("{}<->{}", a.location, b.location)
                } else {
                    format!("{}<->{}", b.location, a.location)
                };
                let reason = if a.reason == b.reason {
                    a.reason.clone()
                } else if a.reason <= b.reason {
                    format!("{} / {}", a.reason, b.reason)
                } else {
                    format!("{} / {}", b.reason, a.reason)
                };
                report.incomplete.push(ScriptIncomplete {
                    side: "both".into(),
                    location,
                    reason,
                    raw_bytes_differ: Some(a.raw_hash != b.raw_hash),
                });
            }
            (Some(oi), None) => {
                let a = &old_side[oi];
                report.incomplete.push(ScriptIncomplete {
                    side: "old".into(),
                    location: a.location.clone(),
                    reason: a.reason.clone(),
                    raw_bytes_differ: None,
                });
            }
            (None, Some(ni)) => {
                let b = &new_side[ni];
                report.incomplete.push(ScriptIncomplete {
                    side: "new".into(),
                    location: b.location.clone(),
                    reason: b.reason.clone(),
                    raw_bytes_differ: None,
                });
            }
            (None, None) => {}
        }
    }
}

/// Fills `report.incomplete` with uncomparable ABC scripts and untraversable deep sprites.
pub(in crate::diff) fn record_incomplete_scripts(
    index: &As3PairIndex<'_>,
    report: &mut super::DiffReport,
) {
    let old_abcs = incomplete_abc_list(&index.old_inventory);
    let new_abcs = incomplete_abc_list(&index.new_inventory);
    pair_incomplete_list(&old_abcs, &new_abcs, report);

    let to_sprite_incomplete = |inv: &InputView<'_>| -> Vec<IncompleteAbc> {
        inv.untraversable_sprites()
            .iter()
            .map(|(path, hash)| IncompleteAbc {
                location: format!(
                    "[{}]",
                    path.iter().map(usize::to_string).collect::<Vec<_>>().join("/")
                ),
                doabc2_name: None,
                raw_hash: *hash,
                reason: "DefineSprite could not be traversed (nesting depth limit or truncated header)".into(),
            })
            .collect()
    };
    let old_sprites = to_sprite_incomplete(&index.old_inventory);
    let new_sprites = to_sprite_incomplete(&index.new_inventory);
    if !old_sprites.is_empty() || !new_sprites.is_empty() {
        pair_incomplete_list(&old_sprites, &new_sprites, report);
    }

    report
        .incomplete
        .sort_by(|a, b| (&a.location, &a.side, &a.reason).cmp(&(&b.location, &b.side, &b.reason)));
}
