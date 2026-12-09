use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use rayon::prelude::*;
use rustc_hash::FxHashMap;

use crate::abc::decomp::inspection::{BodyState, Owner};
use crate::action::decomp::{self, uninit::Uninitialized};
use crate::export::inspection::{InputView, PackId};
use crate::export::Exporter;
use crate::names::Names;
use crate::Swf;

use super::ast::{self, AstBody};
use super::index::scripts::{
    self as script_index, AlignedAs3, As2Entry, As3PairIndex, MethodEntry, PackEntry, PackKey, UnitKey,
};
use super::index::{IdMap, Side};
use super::line_diff::diff_lines;
use super::match_::{self, Pair, ScriptFingerprint};
use super::pcode_norm::{as2_fingerprint, format_as2_pcode, pcode_similarity_bps, CanonEncoder};
use super::{
    matches_filter, CodeViewDiff, CodeViewKind, DiffOptions, DiffReport, FallbackReason, FieldChange,
    ScriptChange, ScriptDiff, ScriptLanguage, ScriptMode, SemanticVerdict, TextHunk, UnitDiff,
};

pub(super) fn diff_scripts(
    old: &Swf,
    new: &Swf,
    id_map: &IdMap,
    opts: &DiffOptions,
    parallel: bool,
    report: &mut DiffReport,
) {
    diff_as3(old, new, opts, parallel, report);
    diff_as2(old, new, id_map, opts, parallel, report);
}

fn join<A: Send, B: Send>(
    parallel: bool,
    a: impl FnOnce() -> A + Send,
    b: impl FnOnce() -> B + Send,
) -> (A, B) {
    if parallel {
        rayon::join(a, b)
    } else {
        (a(), b())
    }
}

impl<'a, K> Pair<'a, K> {
    fn keys(&self) -> (Option<&'a K>, Option<&'a K>) {
        match *self {
            Self::Same(key) => (Some(key), Some(key)),
            Self::Renamed(old, new, _) => (Some(old), Some(new)),
            Self::Removed(old) => (Some(old), None),
            Self::Added(new) => (None, Some(new)),
        }
    }
}

impl AlignedAs3 {
    fn keys(&self) -> (Option<&PackKey>, Option<&PackKey>) {
        match self {
            Self::SamePair(k) => (Some(k), Some(k)),
            Self::Renamed(a, b, _) => (Some(a), Some(b)),
            Self::Added(b) => (None, Some(b)),
            Self::Removed(a) => (Some(a), None),
        }
    }
}

fn diff_as3(old: &Swf, new: &Swf, opts: &DiffOptions, parallel: bool, report: &mut DiffReport) {
    let (index, pairs) = As3PairIndex::build_and_align(old, new, opts, parallel);
    script_index::record_incomplete_scripts(&index, report);

    let mut old_requests: BTreeMap<PackKey, BTreeSet<UnitKey>> = BTreeMap::new();
    let mut new_requests: BTreeMap<PackKey, BTreeSet<UnitKey>> = BTreeMap::new();
    let mut cosmetic_count = 0;
    let mut scratch = BodyBuffers::default();
    let prepare = |buffers: &mut BodyBuffers, pair: &AlignedAs3| {
        let (a_key, b_key) = pair.keys();
        let a = a_key.map(|key| &index.old_packs[key]);
        let b = b_key.map(|key| &index.new_packs[key]);
        compare_bodies(&index, a, b, buffers, opts)
    };
    let plans: Vec<_> = if parallel && pairs.len() > 1 {
        pairs.par_iter().map_init(BodyBuffers::default, prepare).collect()
    } else {
        pairs.iter().map(|pair| prepare(&mut scratch, pair)).collect()
    };
    for (pair, plan) in pairs.iter().zip(&plans) {
        let (a, b) = pair.keys();
        cosmetic_count += plan.cosmetic;
        for unit in &plan.units {
            if let Some(ak) = a.filter(|key| index.old_packs[*key].units.contains_key(&unit.key)) {
                old_requests.entry(ak.clone()).or_default().insert(unit.key.clone());
            }
            if let Some(bk) = b.filter(|key| index.new_packs[*key].units.contains_key(&unit.key)) {
                new_requests.entry(bk.clone()).or_default().insert(unit.key.clone());
            }
        }
    }
    report.summary.cosmetic_suppressed += cosmetic_count;

    let (mut old_code, mut new_code) = join(
        parallel,
        || as3_code(&index, &index.old_packs, &old_requests, opts, parallel),
        || as3_code(&index, &index.new_packs, &new_requests, opts, parallel),
    );
    let (mut old_ast, mut new_ast) = join(
        parallel,
        || inspect(&index.old_inventory, &index.old_packs, &old_requests, opts, parallel, "old"),
        || inspect(&index.new_inventory, &index.new_packs, &new_requests, opts, parallel, "new"),
    );
    report.warnings.append(&mut old_ast.warnings);
    report.warnings.append(&mut new_ast.warnings);

    // Move out per-pair owned data so final unit comparison and Myers diff can run in parallel.
    struct PairOutcome {
        diff: Option<ScriptDiff>,
        cosmetic_suppressed: usize,
        fallback_to_pcode: usize,
    }

    struct PairTask {
        pair: AlignedAs3,
        structure: Vec<FieldChange>,
        units: Vec<(Option<UnitOwned>, Option<UnitOwned>, BodyChange)>,
    }

    let mut tasks: Vec<PairTask> = Vec::with_capacity(pairs.len());
    for (pair, plan) in pairs.into_iter().zip(plans) {
        let (a_pack, b_pack) = match &pair {
            AlignedAs3::SamePair(k) => (Some(&index.old_packs[k]), Some(&index.new_packs[k])),
            AlignedAs3::Renamed(ak, bk, _) => (Some(&index.old_packs[ak]), Some(&index.new_packs[bk])),
            AlignedAs3::Added(bk) => (None, Some(&index.new_packs[bk])),
            AlignedAs3::Removed(ak) => (Some(&index.old_packs[ak]), None),
        };
        let (old_key, new_key) = pair.keys();
        let mut units = Vec::new();
        for PlannedUnit { key: uk, body } in plan.units {
            let a = a_pack
                .zip(old_key)
                .and_then(|(pack, pk)| take_unit(pack, pk, &uk, &mut old_code, &mut old_ast.bodies));
            let b = b_pack
                .zip(new_key)
                .and_then(|(pack, pk)| take_unit(pack, pk, &uk, &mut new_code, &mut new_ast.bodies));
            if a.is_some() || b.is_some() {
                units.push((a, b, body));
            }
        }
        let structure = structure_changes(a_pack.map(|p| &p.structure), b_pack.map(|p| &p.structure));
        tasks.push(PairTask { pair, structure, units });
    }

    let run_pair = |task: PairTask| -> PairOutcome {
        let mut cosmetic_suppressed = 0usize;
        let mut fallback_to_pcode = 0usize;
        let mut units = Vec::new();
        for (a, b, body) in task.units {
            let a_ref = a.as_ref().map(UnitOwned::as_unit);
            let b_ref = b.as_ref().map(UnitOwned::as_unit);
            if let Some(u) = compare_unit(a_ref.as_ref(), b_ref.as_ref(), body, opts, &mut cosmetic_suppressed, &mut fallback_to_pcode) {
                units.push(u);
            }
        }
        units.sort_by(|a, b| a.name.cmp(&b.name));
        let (old_key, new_key) = task.pair.keys();
        let key = new_key.or(old_key).expect("aligned script key").display();
        let structure = task.structure;
        let change = match task.pair {
            AlignedAs3::SamePair(_) if structure.is_empty() && units.is_empty() => {
                return PairOutcome {
                    diff: None,
                    cosmetic_suppressed,
                    fallback_to_pcode,
                };
            }
            AlignedAs3::SamePair(_) => ScriptChange::Modified { structure, units },
            AlignedAs3::Renamed(old_key, _, similarity_bps) => ScriptChange::Renamed {
                old_key: old_key.display(),
                new_key: key.clone(),
                similarity_bps,
                structure,
                units,
            },
            AlignedAs3::Added(_) => ScriptChange::Added {
                hunks: pack_hunks(structure, units, true, opts),
            },
            AlignedAs3::Removed(_) => ScriptChange::Removed {
                hunks: pack_hunks(structure, units, false, opts),
            },
        };
        PairOutcome {
            diff: Some(ScriptDiff {
                key,
                language: ScriptLanguage::As3,
                change,
            }),
            cosmetic_suppressed,
            fallback_to_pcode,
        }
    };

    let outcomes: Vec<PairOutcome> = if parallel && tasks.len() > 1 {
        tasks.into_par_iter().map(run_pair).collect()
    } else {
        tasks.into_iter().map(run_pair).collect()
    };

    for out in outcomes {
        report.summary.cosmetic_suppressed += out.cosmetic_suppressed;
        report.summary.fallback_to_pcode += out.fallback_to_pcode;
        if let Some(sd) = out.diff {
            record(sd.key, sd.language, sd.change, report);
        }
    }
}

#[derive(Default)]
struct BodyBuffers {
    old: Vec<u8>,
    new: Vec<u8>,
}

#[derive(Default)]
struct BodyChange {
    raw: bool,
    normalized: Option<bool>,
}

struct PlannedUnit {
    key: UnitKey,
    body: BodyChange,
}

struct UnitPlan {
    units: Vec<PlannedUnit>,
    cosmetic: usize,
}

fn compare_bodies(index: &As3PairIndex<'_>, old: Option<&PackEntry>, new: Option<&PackEntry>, buffers: &mut BodyBuffers, opts: &DiffOptions) -> UnitPlan {
    let keys: BTreeSet<_> = old.into_iter().chain(new).flat_map(|p| p.units.keys()).collect();
    let mut plan = UnitPlan { units: Vec::new(), cosmetic: 0 };
    let sides = old.zip(new).map(|(a, b)| {
        ((index.abc_of_pack(a), index.pools_of_pack(a)), (index.abc_of_pack(b), index.pools_of_pack(b)))
    });
    for key in keys {
        let a = old.and_then(|p| p.units.get(key));
        let b = new.and_then(|p| p.units.get(key));
        let mut body = BodyChange::default();
        if let Some((a, b)) = a.zip(b) {
            let declaration_changed = a.signature != b.signature || a.metadata != b.metadata || a.has_body != b.has_body;
            if a.has_body && b.has_body {
                let ((old_abc, old_pools), (new_abc, new_pools)) = sides.expect("paired packs");
                let old_graph = script_index::method_graph(old_abc, old_pools, a.index);
                let new_graph = script_index::method_graph(new_abc, new_pools, b.index);
                let mut changed = |strict| {
                    buffers.old.clear();
                    buffers.new.clear();
                    script_index::encode_graph(old_abc, old_pools, &old_graph, strict, &mut buffers.old);
                    script_index::encode_graph(new_abc, new_pools, &new_graph, strict, &mut buffers.new);
                    buffers.old != buffers.new
                };
                body.raw = changed(true);
                if body.raw && !opts.strict && !opts.show_cosmetic {
                    body.normalized = Some(changed(false));
                }
            }
            if !declaration_changed && (!body.raw || body.normalized == Some(false)) {
                plan.cosmetic += usize::from(body.raw);
                continue;
            }
        }
        plan.units.push(PlannedUnit { key: key.clone(), body });
    }
    plan
}

fn structure_changes(
    a: Option<&BTreeMap<String, String>>,
    b: Option<&BTreeMap<String, String>>,
) -> Vec<FieldChange> {
    let keys: BTreeSet<_> = a.into_iter().chain(b).flat_map(BTreeMap::keys).collect();
    keys.into_iter()
        .filter_map(|key| {
            let old = a.and_then(|a| a.get(key));
            let new = b.and_then(|b| b.get(key));
            (old != new).then(|| FieldChange {
                field: key.clone(),
                old: old.cloned().unwrap_or_default(),
                new: new.cloned().unwrap_or_default(),
            })
        })
        .collect()
}

type PackCode = BTreeMap<PackKey, (PackId, BTreeMap<UnitKey, Code>)>;

fn as3_code(
    index: &As3PairIndex<'_>,
    packs: &BTreeMap<PackKey, PackEntry>,
    requests: &BTreeMap<PackKey, BTreeSet<UnitKey>>,
    opts: &DiffOptions,
    parallel: bool,
) -> PackCode {
    let need_raw = opts.strict || opts.show_cosmetic;
    let need_norm = !opts.strict;
    let jobs: Vec<_> = requests.iter().collect();
    let compute = |(name, keys): (&PackKey, &BTreeSet<UnitKey>)| -> (PackKey, (PackId, BTreeMap<UnitKey, Code>)) {
        let pack = &packs[name];
        let abc = index.abc_of_pack(pack);
        let pools = index.pools_of_pack(pack);
        let units = keys
            .iter()
            .map(|key| {
                let unit = &pack.units[key];
                let (raw, normalized) =
                    script_index::as3_pcode_both(abc, pools, unit.index, need_raw, need_norm);
                (key.clone(), Code { raw, normalized })
            })
            .collect();
        (name.clone(), (pack.id, units))
    };
    if parallel && jobs.len() > 1 {
        jobs.into_par_iter().map(compute).collect()
    } else {
        jobs.into_iter().map(compute).collect()
    }
}

type PackBodies = BTreeMap<PackId, Vec<(Owner, AstBody)>>;

struct Inspection {
    bodies: PackBodies,
    warnings: Vec<String>,
}

fn inspect(
    inventory: &InputView<'_>,
    packs: &BTreeMap<PackKey, PackEntry>,
    requests: &BTreeMap<PackKey, BTreeSet<UnitKey>>,
    opts: &DiffOptions,
    parallel: bool,
    side: &str,
) -> Inspection {
    let warnings = |diagnostics: &[crate::export::inspection::Diagnostic]| {
        diagnostics
            .iter()
            .map(|d| format!("{side} {:?}: {}", d.location, d.message))
            .collect()
    };
    if requests.is_empty() || (opts.strict && opts.script_mode == ScriptMode::Pcode) {
        return Inspection {
            bodies: BTreeMap::new(),
            warnings: warnings(inventory.diagnostics()),
        };
    }
    let mut requested = BTreeSet::new();
    let mut targets_by_pack: FxHashMap<PackId, Vec<Owner>> = FxHashMap::default();
    for (pk, unit_keys) in requests {
        let pack = &packs[pk];
        requested.insert(pack.id);
        let entry = targets_by_pack.entry(pack.id).or_default();
        for uk in unit_keys {
            if let Some(u) = pack.units.get(uk) {
                if !entry.contains(&u.owner) {
                    entry.push(u.owner.clone());
                }
            }
        }
    }
    let swf = inventory.swf();
    let (pack_results, diags) = Exporter::with_deobfuscate(swf, opts.deobfuscate).inspect_as3_diff(
        inventory,
        &requested,
        parallel,
        |pv, ast| {
            ast::as3_bodies(
                ast,
                opts.strict,
                targets_by_pack.get(&pv.id()).map(Vec::as_slice),
            )
        },
    );
    Inspection {
        bodies: pack_results.into_iter().collect(),
        warnings: warnings(&diags),
    }
}

struct UnitOwned {
    name: String,
    signature: String,
    metadata: String,
    has_body: bool,
    code: Code,
    ast: Option<AstBody>,
}

impl UnitOwned {
    fn as_unit(&self) -> Unit<'_> {
        Unit {
            name: &self.name,
            signature: &self.signature,
            metadata: &self.metadata,
            has_body: self.has_body,
            code: &self.code,
            ast: self.ast.as_ref(),
        }
    }
}

fn take_unit(
    pack: &PackEntry,
    pack_key: &PackKey,
    key: &UnitKey,
    code: &mut PackCode,
    ast: &mut PackBodies,
) -> Option<UnitOwned> {
    let MethodEntry {
        owner,
        name,
        signature,
        metadata,
        has_body,
        ..
    } = pack.units.get(key)?;
    let code = code.get_mut(pack_key)?.1.remove(key)?;
    let ast = ast.get_mut(&pack.id).and_then(|bodies| {
        let i = bodies.iter().position(|(candidate, _)| candidate == owner)?;
        Some(bodies.swap_remove(i).1)
    });
    Some(UnitOwned {
        name: name.clone(),
        signature: signature.clone(),
        metadata: metadata.clone(),
        has_body: *has_body,
        code,
        ast,
    })
}

struct Code {
    raw: Vec<String>,
    normalized: Vec<String>,
}

struct Unit<'a> {
    name: &'a str,
    signature: &'a str,
    metadata: &'a str,
    has_body: bool,
    code: &'a Code,
    ast: Option<&'a AstBody>,
}

impl Unit<'_> {
    fn state(&self) -> BodyState {
        self.ast
            .as_ref()
            .map_or(if self.has_body { BodyState::InFlight } else { BodyState::Ok }, |ast| ast.state)
    }

    fn source(&self, raw: bool) -> &[String] {
        self.ast
            .as_ref()
            .map_or(&[], |ast| if raw { &ast.lines } else { &ast.normalized })
    }

    fn lines(&self, kind: CodeViewKind, raw_source: bool) -> Vec<String> {
        let mut lines = Vec::new();
        if !self.signature.is_empty() {
            lines.push(format!("signature {}", self.signature));
        }
        if !self.metadata.is_empty() {
            lines.push(format!("metadata {}", self.metadata));
        }
        match kind {
            CodeViewKind::As if self.ast.is_none() && self.has_body => lines.push("// ActionScript unavailable".into()),
            CodeViewKind::As => lines.extend_from_slice(self.source(raw_source)),
            CodeViewKind::RawPcode => lines.extend_from_slice(&self.code.raw),
            CodeViewKind::NormalizedPcode => lines.extend_from_slice(&self.code.normalized),
        }
        lines
    }
}

fn fallback(old: Option<&Unit<'_>>, new: Option<&Unit<'_>>) -> Option<FallbackReason> {
    let old = old.map_or(BodyState::Ok, Unit::state);
    let new = new.map_or(BodyState::Ok, Unit::state);
    if old == BodyState::PrintPanic || new == BodyState::PrintPanic {
        return Some(FallbackReason::PrintPanic);
    }
    match (old == BodyState::Ok, new == BodyState::Ok) {
        (true, true) => None,
        (false, true) => Some(FallbackReason::OldDegraded),
        (true, false) => Some(FallbackReason::NewDegraded),
        (false, false) => Some(FallbackReason::BothDegraded),
    }
}

fn compare_unit(
    old: Option<&Unit<'_>>,
    new: Option<&Unit<'_>>,
    change: BodyChange,
    opts: &DiffOptions,
    cosmetic_suppressed: &mut usize,
    fallback_to_pcode: &mut usize,
) -> Option<UnitDiff> {
    let name = new.or(old)?.name.to_owned();
    let degradation = fallback(old, new);
    let verdict = match (old, new) {
        (Some(a), Some(b)) => {
            let signature = a.signature != b.signature;
            let metadata = a.metadata != b.metadata;
            let code_changed = if opts.strict {
                a.code.raw != b.code.raw
            } else if opts.semantic_strict {
                change.normalized.unwrap_or_else(|| a.code.normalized != b.code.normalized)
            } else {
                !equivalent(a, b, degradation.is_none(), change.normalized)
            };
            let body = a.has_body != b.has_body || (change.raw && code_changed);
            if signature || metadata || body {
                SemanticVerdict::Changed { signature, metadata, body }
            } else if change.raw && (!opts.strict || a.code.raw != b.code.raw) {
                if !opts.show_cosmetic {
                    *cosmetic_suppressed += 1;
                    return None;
                }
                SemanticVerdict::CosmeticOnly
            } else {
                return None;
            }
        }
        (None, Some(_)) => SemanticVerdict::Added,
        (Some(_), None) => SemanticVerdict::Removed,
        (None, None) => return None,
    };
    let cosmetic = verdict == SemanticVerdict::CosmeticOnly;
    let body_changed = matches!(verdict, SemanticVerdict::Changed { body: true, .. });
    let degraded_auto = opts.script_mode == ScriptMode::Auto && degradation.is_some();
    let pcode = if opts.strict || (cosmetic && !degraded_auto) {
        CodeViewKind::RawPcode
    } else {
        CodeViewKind::NormalizedPcode
    };
    let needs_raw_view = (opts.strict || cosmetic)
        && old
            .zip(new)
            .is_some_and(|(a, b)| a.source(true) == b.source(true) && change.raw);
    let semantic_pcode_only = !opts.strict
        && body_changed
        && old
            .zip(new)
            .is_some_and(|(a, b)| a.source(false) == b.source(false));
    let (kinds, fallback) = match opts.script_mode {
        ScriptMode::As => (vec![CodeViewKind::As], None),
        ScriptMode::Pcode => (vec![pcode], None),
        ScriptMode::Both => (vec![CodeViewKind::As, pcode], None),
        ScriptMode::Auto if degradation.is_some() || needs_raw_view => (vec![pcode], degradation),
        ScriptMode::Auto if semantic_pcode_only => (vec![CodeViewKind::NormalizedPcode], None),
        ScriptMode::Auto => (vec![CodeViewKind::As], None),
    };
    *fallback_to_pcode += usize::from(fallback.is_some());
    let views = kinds
        .into_iter()
        .map(|kind| {
            let raw_source = opts.strict || cosmetic;
            let a = old.map_or_else(Vec::new, |unit| unit.lines(kind, raw_source));
            let b = new.map_or_else(Vec::new, |unit| unit.lines(kind, raw_source));
            let pcode_similarity_bps = if kind == CodeViewKind::As && a != b && !a.is_empty() && !b.is_empty() {
                let prefix = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
                let suffix = a[prefix..]
                    .iter()
                    .rev()
                    .zip(b[prefix..].iter().rev())
                    .take_while(|(x, y)| x == y)
                    .count();
                let trivial_overlap = prefix + suffix;
                let max_len = a.len().max(b.len());
                let guaranteed_ok = (trivial_overlap as u64 * 10_000) / (max_len as u64) >= 7500;
                if guaranteed_ok {
                    None
                } else {
                    let min_len = a.len().min(b.len());
                    let max_possible = (min_len as u64 * 10_000) / (max_len as u64);
                    let as_low = max_possible < 7500 || pcode_similarity_bps(&a, &b) < 7500;
                    if as_low {
                        old.zip(new).and_then(|(a, b)| {
                            let (a, b) = if opts.strict {
                                (&a.code.raw, &b.code.raw)
                            } else {
                                (&a.code.normalized, &b.code.normalized)
                            };
                            let score = pcode_similarity_bps(a, b);
                            (score >= 9000 && !a.is_empty() && !b.is_empty()).then_some(score)
                        })
                    } else {
                        None
                    }
                }
            } else {
                None
            };
            CodeViewDiff {
                kind,
                fallback,
                pcode_similarity_bps,
                hunks: diff_lines(&a, &b, opts.context_lines, None),
            }
        })
        .collect();
    Some(UnitDiff { name, verdict, views })
}

fn pack_hunks(structure: Vec<FieldChange>, units: Vec<UnitDiff>, added: bool, opts: &DiffOptions) -> Vec<TextHunk> {
    let lines: Vec<_> = structure
        .into_iter()
        .map(|field| format!("{}: {}", field.field, if added { field.new } else { field.old }))
        .collect();
    let (a, b) = if added { (&[][..], &lines[..]) } else { (&lines[..], &[][..]) };
    let mut hunks = diff_lines(a, b, opts.context_lines, Some("structure".into()));
    hunks.extend(unit_hunks(units));
    hunks
}

fn unit_hunks(units: Vec<UnitDiff>) -> impl Iterator<Item = TextHunk> {
    units.into_iter().flat_map(|unit| {
        unit.views.into_iter().flat_map(move |view| {
            let name = unit.name.clone();
            view.hunks.into_iter().map(move |mut hunk| {
                let kind = match view.kind {
                    CodeViewKind::As => "as",
                    CodeViewKind::NormalizedPcode => "normalized p-code",
                    CodeViewKind::RawPcode => "raw p-code",
                };
                let mut note = format!("{name} [{kind}]");
                if let Some(fallback) = view.fallback {
                    note.push_str(&format!(" (fallback: {fallback:?})"));
                }
                if let Some(extra) = hunk.header_note.take() {
                    note.push_str(&format!(" ({extra})"));
                }
                hunk.header_note = Some(note);
                hunk
            })
        })
    })
}

fn record(key: String, language: ScriptLanguage, change: ScriptChange, report: &mut DiffReport) {
    match &change {
        ScriptChange::Added { .. } => report.summary.added += 1,
        ScriptChange::Removed { .. } => report.summary.removed += 1,
        ScriptChange::Modified { .. } => report.summary.modified += 1,
        ScriptChange::Renamed { .. } => report.summary.renamed += 1,
    }
    report.scripts.push(ScriptDiff { key, language, change });
}

fn diff_as2(
    old: &Swf,
    new: &Swf,
    id_map: &IdMap,
    opts: &DiffOptions,
    parallel: bool,
    report: &mut DiffReport,
) {
    let (a, b) = join(
        parallel,
        || script_index::as2_index(old, Side::Old, id_map, opts.deobfuscate, opts.show_cosmetic),
        || script_index::as2_index(new, Side::New, id_map, opts.deobfuscate, opts.show_cosmetic),
    );
    let fingerprint = |entry: &As2Entry, swf: &Swf| {
        let actions = entry.source.actions_with(swf, opts.deobfuscate);
        let mut f = ScriptFingerprint::default();
        as2_fingerprint(&actions, &mut f.opcodes, &mut f.constants);
        let lines = format_as2_pcode(&actions, false, as2_record(swf, entry));
        if !lines.is_empty() {
            let mut bytes = Vec::new();
            let mut out = CanonEncoder::new(&mut bytes, 7);
            if let Some(header) = &entry.source.header {
                out.byte(1);
                out.text(header);
            } else {
                out.byte(0);
            }
            out.u64(lines.len() as u64);
            for line in lines {
                out.text(&line);
            }
            f.exact = Some(bytes);
        }
        f
    };
    let pairs = match_::align(
        &a,
        &b,
        opts.rename_threshold_bps,
        parallel,
        |_, entry| fingerprint(entry, old),
        |_, entry| fingerprint(entry, new),
        |a, b| a.kind == b.kind,
    );
    let old_names: OnceLock<Names> = OnceLock::new();
    let new_names: OnceLock<Names> = OnceLock::new();
    let old_fields: OnceLock<Uninitialized> = OnceLock::new();
    let new_fields: OnceLock<Uninitialized> = OnceLock::new();

    let active: Vec<_> = pairs
        .into_iter()
        .filter(|pair| {
            let (old_key, new_key) = pair.keys();
            if !old_key.into_iter().chain(new_key).any(|key| matches_filter(opts, &key.display())) {
                return false;
            }
            let (ae, be) = (old_key.map(|key| &a[key]), new_key.map(|key| &b[key]));
            !(matches!(pair, Pair::Same(_)) && ae.zip(be).is_some_and(|(x, y)| x.digest == y.digest))
        })
        .collect();

    struct As2Outcome {
        diff: Option<ScriptDiff>,
        cosmetic_suppressed: usize,
        fallback_to_pcode: usize,
    }

    let process = |pair: Pair<'_, script_index::As2Key>| -> As2Outcome {
        let (old_key, new_key) = pair.keys();
        let (ae, be) = (old_key.map(|key| &a[key]), new_key.map(|key| &b[key]));
        let a_unit = ae.map(|entry| as2_unit(old, entry, &old_names, &old_fields, opts));
        let b_unit = be.map(|entry| as2_unit(new, entry, &new_names, &new_fields, opts));
        let a_ref = a_unit.as_ref().map(UnitOwned::as_unit);
        let b_ref = b_unit.as_ref().map(UnitOwned::as_unit);
        let mut cosmetic_suppressed = 0usize;
        let mut fallback_to_pcode = 0usize;
        let body = BodyChange { raw: ae.zip(be).is_some_and(|(a, b)| a.digest != b.digest), normalized: None };
        let units: Vec<_> =
            compare_unit(a_ref.as_ref(), b_ref.as_ref(), body, opts, &mut cosmetic_suppressed, &mut fallback_to_pcode)
                .into_iter()
                .collect();
        let key = new_key.or(old_key).expect("aligned script key").display();
        let change = match pair {
            Pair::Same(_) if units.is_empty() => {
                return As2Outcome {
                    diff: None,
                    cosmetic_suppressed,
                    fallback_to_pcode,
                };
            }
            Pair::Same(_) => ScriptChange::Modified {
                structure: Vec::new(),
                units,
            },
            Pair::Renamed(ak, _, similarity_bps) => ScriptChange::Renamed {
                old_key: ak.display(),
                new_key: key.clone(),
                similarity_bps,
                structure: Vec::new(),
                units,
            },
            Pair::Added(_) => ScriptChange::Added {
                hunks: unit_hunks(units).collect(),
            },
            Pair::Removed(_) => ScriptChange::Removed {
                hunks: unit_hunks(units).collect(),
            },
        };
        As2Outcome {
            diff: Some(ScriptDiff {
                key,
                language: ScriptLanguage::As2,
                change,
            }),
            cosmetic_suppressed,
            fallback_to_pcode,
        }
    };

    let outcomes: Vec<As2Outcome> = if parallel && active.len() > 1 {
        active.into_par_iter().map(process).collect()
    } else {
        active.into_iter().map(process).collect()
    };

    for out in outcomes {
        report.summary.cosmetic_suppressed += out.cosmetic_suppressed;
        report.summary.fallback_to_pcode += out.fallback_to_pcode;
        if let Some(sd) = out.diff {
            record(sd.key, sd.language, sd.change, report);
        }
    }
}

fn as2_record<'a>(swf: &'a Swf, entry: &As2Entry) -> Option<(usize, &'a [u8])> {
    let source = &entry.source;
    let tag = swf.tag(&source.tag)?;
    let bytes = tag.body.get(source.start..source.end.min(tag.body.len()))?;
    Some((source.start, bytes))
}

fn as2_unit(
    swf: &Swf,
    entry: &As2Entry,
    names_cell: &OnceLock<Names>,
    fields: &OnceLock<Uninitialized>,
    opts: &DiffOptions,
) -> UnitOwned {
    let source = &entry.source;
    let actions = source.actions_with(swf, opts.deobfuscate);
    let record = as2_record(swf, entry);
    let ast = if opts.strict && opts.script_mode == ScriptMode::Pcode {
        None
    } else {
        let empty = Uninitialized::default();
        let names = names_cell.get_or_init(|| Names::new(swf));
        let uninit = if decomp::is_class_source(swf, names, source) {
            fields.get_or_init(|| decomp::swf_uninitialized_with(swf, opts.deobfuscate))
        } else {
            &empty
        };
        Some(ast::as2_body(&actions, source, uninit, opts))
    };
    let code = Code {
        raw: if opts.strict || opts.show_cosmetic {
            format_as2_pcode(&actions, true, record)
        } else {
            Vec::new()
        },
        normalized: if opts.strict {
            Vec::new()
        } else {
            format_as2_pcode(&actions, false, record)
        },
    };
    UnitOwned {
        name: source.header.as_deref().unwrap_or(&source.export_name).to_owned(),
        signature: source.header.as_deref().unwrap_or_default().to_owned(),
        metadata: String::new(),
        has_body: true,
        code,
        ast,
    }
}

fn equivalent(a: &Unit<'_>, b: &Unit<'_>, ast_healthy: bool, normalized: Option<bool>) -> bool {
    if normalized == Some(false) || (normalized.is_none() && a.code.normalized == b.code.normalized) {
        return true;
    }
    if !ast_healthy || a.source(false) != b.source(false) {
        return false;
    }
    structural_eq(&a.code.normalized, &b.code.normalized)
}

fn structural_eq(a_lines: &[String], b_lines: &[String]) -> bool {
    fn is_non_catch_structural(line: &str) -> bool {
        line.starts_with("scope ")
            || line.starts_with("activation ")
            || line.starts_with("referenced method ")
            || line.starts_with("callstatic ")
            || line.starts_with("getslot ")
            || line.starts_with("setslot ")
            || line.starts_with("getglobalslot ")
            || line.starts_with("setglobalslot ")
            || line.starts_with("callmethod ")
            || line.starts_with("ConstantPool ")
            || line.starts_with("Unknown(")
            || line.starts_with("; undecoded bytecode")
            || line.contains("UnknownString(")
            || line.starts_with("Jump invalid-")
            || line.starts_with("If invalid-")
    }

    if !a_lines
        .iter()
        .filter(|l| is_non_catch_structural(l))
        .eq(b_lines.iter().filter(|l| is_non_catch_structural(l)))
    {
        return false;
    }

    // Gap 3.8: canonicalize `L<id>` tokens across `catch` lines so pure label renumbering
    // (`L0 -> L1`) does not break AST equivalence, while semantic changes to catch count,
    // type, var, or relative label topology are still caught.
    fn canonical_catches(lines: &[String]) -> Vec<String> {
        let mut label_map: std::collections::HashMap<&str, usize> = std::collections::HashMap::new();
        let mut out = Vec::new();
        for line in lines {
            if !line.starts_with("catch ") {
                continue;
            }
            let mut canon = String::with_capacity(line.len());
            for (i, tok) in line.split(' ').enumerate() {
                if i > 0 {
                    canon.push(' ');
                }
                if let Some(rest) = tok.strip_prefix('L') {
                    if !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()) {
                        let next = label_map.len();
                        let id = *label_map.entry(tok).or_insert(next);
                        canon.push('C');
                        canon.push_str(&id.to_string());
                        continue;
                    }
                }
                canon.push_str(tok);
            }
            out.push(canon);
        }
        out
    }

    canonical_catches(a_lines) == canonical_catches(b_lines)
}
