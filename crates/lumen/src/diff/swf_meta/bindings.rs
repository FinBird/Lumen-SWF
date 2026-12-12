//! Diffing of the symbol bindings the SymbolClass and ExportAssets tags attach to characters.
//!
//! The `id: name` entries are read through [`crate::info::meta`]; everything here is pairing
//! policy: which id moved with which asset, and what counts as a semantic edit.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::info::meta;
use crate::io::Reader;
use crate::tags::code;
use crate::Swf;

use super::super::index::{CanonicalId, IdMap, Side};
use super::super::util::matches_filter;
use super::super::{BindingChange, BindingDiff, BindingKind, DiffOptions, DiffReport};

/// One binding target as a side stores it, plus the asset identity the pairing resolved it to.
#[derive(Clone, Copy)]
struct BindingTarget {
    raw: u16,
    canonical: Option<CanonicalId>,
}

impl BindingTarget {
    fn side(ids: Vec<u16>, side: Side, id_map: &IdMap) -> Vec<Self> {
        ids.into_iter()
            .map(|raw| Self { raw, canonical: id_map.get(side, raw) })
            .collect()
    }

    fn label(self) -> String {
        format!("id:{}", self.raw)
    }
}

/// Records one binding change and keeps the summary counter in step with it, so no branch can
/// push a diff without counting it.
fn record_binding(report: &mut DiffReport, kind: BindingKind, name: &str, change: BindingChange) {
    match change {
        BindingChange::Added { .. } => report.summary.added += 1,
        BindingChange::Removed { .. } => report.summary.removed += 1,
        BindingChange::Modified { .. } => report.summary.modified += 1,
    }
    report.bindings.push(BindingDiff { kind, name: name.to_string(), change });
}

/// The document class is a single root binding: it is either present or absent, and an empty
/// id list on both sides is not a change.
fn diff_document_class(
    report: &mut DiffReport,
    kind: BindingKind,
    name: &str,
    old_empty: bool,
    new_empty: bool,
) {
    match (old_empty, new_empty) {
        (false, false) | (true, true) => {}
        (true, false) => record_binding(report, kind, name, BindingChange::Added { target: "root".into() }),
        (false, true) => record_binding(report, kind, name, BindingChange::Removed { target: "root".into() }),
    }
}

pub(super) fn diff(
    old: &Swf,
    new: &Swf,
    id_map: &IdMap,
    opts: &DiffOptions,
    report: &mut DiffReport,
) {
    let mut old_map = collect_bindings(old);
    let mut new_map = collect_bindings(new);
    let keys: BTreeSet<(BindingKind, String)> =
        old_map.keys().chain(new_map.keys()).cloned().collect();
    for key in keys {
        if !matches_filter(opts, &key.1) {
            continue;
        }
        let old_ids = old_map.remove(&key).unwrap_or_default();
        let new_ids = new_map.remove(&key).unwrap_or_default();
        let (kind, name) = key;
        if kind == BindingKind::DocumentClass {
            diff_document_class(report, kind, &name, old_ids.is_empty(), new_ids.is_empty());
        } else {
            diff_binding_targets(report, kind, &name, old_ids, new_ids, id_map, opts);
        }
    }
}

/// Pairs the targets of one symbol/export binding.
///
/// A target is matched first by exact raw id and then by the canonical asset identity the
/// pairing resolved: an id that moved with a renumbered asset must not read as a binding
/// edit, and the raw-id-only change is reported solely under ``show_non_semantic``. Whatever is
/// left pairs by position before one-sided additions and removals are reported.
fn diff_binding_targets(
    report: &mut DiffReport,
    kind: BindingKind,
    name: &str,
    old_ids: Vec<u16>,
    new_ids: Vec<u16>,
    id_map: &IdMap,
    opts: &DiffOptions,
) {
    let mut new_targets = VecDeque::from(BindingTarget::side(new_ids, Side::New, id_map));
    let mut old_left = Vec::new();
    for old_target in BindingTarget::side(old_ids, Side::Old, id_map) {
        let matched = new_targets
            .iter()
            .position(|new_target| {
                new_target.raw == old_target.raw && new_target.canonical == old_target.canonical
            })
            .or_else(|| {
                old_target.canonical.and_then(|canonical| {
                    new_targets.iter().position(|new_target| new_target.canonical == Some(canonical))
                })
            });
        match matched {
            Some(position) => {
                let new_target = new_targets.remove(position).expect("matched target");
                if old_target.raw != new_target.raw && opts.show_non_semantic {
                    record_binding(
                        report,
                        kind,
                        name,
                        BindingChange::Modified {
                            old_target: old_target.label(),
                            new_target: new_target.label(),
                        },
                    );
                }
            }
            None => old_left.push(old_target),
        }
    }

    let mut old_left = VecDeque::from(old_left);
    while !old_left.is_empty() && !new_targets.is_empty() {
        let old_target = old_left.pop_front().expect("checked non-empty");
        let new_target = new_targets.pop_front().expect("checked non-empty");
        record_binding(
            report,
            kind,
            name,
            BindingChange::Modified {
                old_target: old_target.label(),
                new_target: new_target.label(),
            },
        );
    }
    for old_target in old_left {
        record_binding(report, kind, name, BindingChange::Removed { target: old_target.label() });
    }
    for new_target in new_targets {
        record_binding(report, kind, name, BindingChange::Added { target: new_target.label() });
    }
}

fn collect_bindings(swf: &Swf) -> BTreeMap<(BindingKind, String), Vec<u16>> {
    let mut map: BTreeMap<(BindingKind, String), Vec<u16>> = BTreeMap::new();
    swf.walk(|_, tag| {
        if tag.code != code::SYMBOL_CLASS && tag.code != code::EXPORT_ASSETS {
            return;
        }
        let Ok(entries) = meta::id_name_list(&mut Reader::new(&tag.body)) else {
            return;
        };
        for entry in entries {
            let kind = if tag.code == code::EXPORT_ASSETS {
                BindingKind::ExportAsset
            } else if entry.id == 0 {
                BindingKind::DocumentClass
            } else {
                BindingKind::SymbolClass
            };
            let ids = map.entry((kind, entry.name)).or_default();
            if !ids.contains(&entry.id) {
                ids.push(entry.id);
            }
        }
    });
    for ids in map.values_mut() {
        ids.sort_unstable();
    }
    map
}
