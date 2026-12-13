//! Asset report emission: turns pairing outcomes into `AssetDiff` records.
//!
//! Filtering, final normalization, text/image decoding and summary accounting all happen
//! here; pairing itself lives in [`super::pair`].

use std::cell::OnceCell;

use crate::diff::line_diff::diff_lines;
use crate::diff::util::{diff_field_maps, matches_filter};
use crate::export::Kind;
use crate::render::Renderer;
use crate::tags::{code, Tag};
use crate::Swf;

use super::pair::{base_key, normalize_entry, Outcome, Paired};
use super::{
    includes, AssetChange, AssetDiff, AssetEntry, DiffKind, DiffOptions, DiffReport, IdMap, Side,
};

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

fn text_lines(tag: &Tag, renderer: &Renderer<'_>) -> crate::Result<Vec<String>> {
    let records = crate::export::text::records(tag, renderer.fonts())?;
    Ok(records
        .into_iter()
        .flat_map(|record| record.lines().map(str::to_owned).collect::<Vec<_>>())
        .collect())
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
    let old_meta = super::metadata_fields(old.tag, &old.companions);
    let new_meta = super::metadata_fields(new.tag, &new.companions);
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
        match crate::diff::image::compare_images(old.tag, old.jpeg_tables, new.tag, new.jpeg_tables)
        {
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

fn record_id_shifted(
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
fn record_renamed(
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

fn record_removed(entry: &AssetEntry<'_>, key: String, report: &mut DiffReport) {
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

fn record_added(entry: &AssetEntry<'_>, key: String, report: &mut DiffReport) {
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
