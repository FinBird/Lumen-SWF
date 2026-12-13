use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, OnceLock};

use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::abc::decomp::inspection::{BodyState, Owner};
use crate::action::decomp::{self, uninit::Uninitialized};
use crate::export::inspection::{InputView, PackId};
use crate::export::Exporter;
use crate::names::Names;
use crate::Swf;

use super::ast::{self, AstBody};
use super::index::scripts::{
    self as script_index, AlignedAs3, As2Entry, As3PairIndex, MethodEntry, MethodGraph, PackEntry,
    PackKey, UnitKey,
};
use super::index::{IdMap, Side};
use super::line_diff::{diff_lines_by_key, diff_lines_realigning, MaskStrategy};
mod as2;
mod frame_shift;
mod mask;
pub(in crate::diff) mod normalize;
use self::{as2::*, frame_shift::*, mask::local_register_mask, normalize::*};
use super::align::{self, Pair, ScriptFingerprint};
use super::pcode_norm::{as2_fingerprint, format_as2_pcode, pcode_similarity_bps, CanonEncoder};
use super::util::matches_filter;
use super::{
    CodeViewDiff, CodeViewKind, DiffOptions, DiffReport, FallbackReason, FieldChange, ScriptChange,
    ScriptDiff, ScriptLanguage, ScriptMode, SemanticVerdict, TextHunk, UnitDiff,
    NON_SEMANTIC_FIELD_SUFFIX,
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
    let mut old_graphs: BTreeMap<(PackKey, UnitKey), Arc<MethodGraph>> = BTreeMap::new();
    let mut new_graphs: BTreeMap<(PackKey, UnitKey), Arc<MethodGraph>> = BTreeMap::new();
    let mut non_semantic_count = 0;
    let mut scratch = BodyBuffers::default();
    let prepare = |buffers: &mut BodyBuffers, pair: &AlignedAs3| {
        let (a_key, b_key) = pair.keys();
        let a = a_key.map(|key| &index.old_packs[key]);
        let b = b_key.map(|key| &index.new_packs[key]);
        compare_bodies(&index, a, b, buffers, opts)
    };
    let plans: Vec<_> = if parallel && pairs.len() > 1 {
        pairs
            .par_iter()
            .map_init(BodyBuffers::default, prepare)
            .collect()
    } else {
        pairs
            .iter()
            .map(|pair| prepare(&mut scratch, pair))
            .collect()
    };
    for (pair, plan) in pairs.iter().zip(&plans) {
        let (a, b) = pair.keys();
        non_semantic_count += plan.non_semantic;
        // An added or removed script is reported as one `ScriptChange::Added`/`Removed` entry
        // whose body is only ever rendered into that entry's hunks. Without hunks the request
        // buys nothing, so the pack is not decompiled or disassembled at all.
        if !opts.include_hunks && matches!(pair, AlignedAs3::Added(_) | AlignedAs3::Removed(_)) {
            continue;
        }
        for unit in &plan.units {
            if let Some(ak) = a.filter(|key| index.old_packs[*key].units.contains_key(&unit.key)) {
                old_requests
                    .entry(ak.clone())
                    .or_default()
                    .insert(unit.key.clone());
                if let Some(graphs) = &unit.graphs {
                    old_graphs.insert((ak.clone(), unit.key.clone()), Arc::clone(&graphs.old));
                }
            }
            if let Some(bk) = b.filter(|key| index.new_packs[*key].units.contains_key(&unit.key)) {
                new_requests
                    .entry(bk.clone())
                    .or_default()
                    .insert(unit.key.clone());
                if let Some(graphs) = &unit.graphs {
                    new_graphs.insert((bk.clone(), unit.key.clone()), Arc::clone(&graphs.new));
                }
            }
        }
    }
    report.summary.non_semantic_suppressed += non_semantic_count;

    let (mut old_code, mut new_code) = join(
        parallel,
        || {
            as3_code(
                &index,
                &index.old_packs,
                &old_requests,
                &old_graphs,
                opts,
                parallel,
            )
        },
        || {
            as3_code(
                &index,
                &index.new_packs,
                &new_requests,
                &new_graphs,
                opts,
                parallel,
            )
        },
    );
    let (mut old_ast, mut new_ast) = join(
        parallel,
        || {
            inspect(
                &index.old_inventory,
                &index.old_packs,
                &old_requests,
                opts,
                parallel,
                "old",
            )
        },
        || {
            inspect(
                &index.new_inventory,
                &index.new_packs,
                &new_requests,
                opts,
                parallel,
                "new",
            )
        },
    );
    report.warnings.append(&mut old_ast.warnings);
    report.warnings.append(&mut new_ast.warnings);

    // Move out per-pair owned data so final unit comparison and Myers diff can run in parallel.
    struct PairOutcome {
        diff: Option<ScriptDiff>,
        non_semantic_suppressed: usize,
        fallback_to_pcode: usize,
    }

    struct PairTask {
        pair: AlignedAs3,
        structure: Vec<FieldChange>,
        structure_non_semantic: usize,
        units: Vec<(Option<UnitOwned>, Option<UnitOwned>, BodyChange)>,
        frame_shifts: Vec<super::FrameEventShift>,
    }

    let mut tasks: Vec<PairTask> = Vec::with_capacity(pairs.len());
    for (pair, plan) in pairs.into_iter().zip(plans) {
        let (a_pack, b_pack) = match &pair {
            AlignedAs3::SamePair(k) => (Some(&index.old_packs[k]), Some(&index.new_packs[k])),
            AlignedAs3::Renamed(ak, bk, _) => {
                (Some(&index.old_packs[ak]), Some(&index.new_packs[bk]))
            }
            AlignedAs3::Added(bk) => (None, Some(&index.new_packs[bk])),
            AlignedAs3::Removed(ak) => (Some(&index.old_packs[ak]), None),
        };
        let (old_key, new_key) = pair.keys();
        let mut units = Vec::new();
        for PlannedUnit {
            key: uk,
            body,
            graphs: _,
        } in plan.units
        {
            let a = a_pack.zip(old_key).and_then(|(pack, pk)| {
                take_unit(pack, pk, &uk, &mut old_code, &mut old_ast.bodies)
            });
            let b = b_pack.zip(new_key).and_then(|(pack, pk)| {
                take_unit(pack, pk, &uk, &mut new_code, &mut new_ast.bodies)
            });
            if a.is_some() || b.is_some() {
                units.push((a, b, body));
            }
        }
        let (structure, structure_non_semantic) = structure_changes(a_pack, b_pack, opts);
        // A renamed pack participates: the pairing keys on class and handler local names,
        // which a rebuild keeps stable across a rename of the script key itself. Only a
        // fully readable pair of frame-event maps asserts shifts; the root frame rates
        // (8.8 fixed point) decide whether the shift lines carry the approximate-seconds
        // note.
        let shifts = frame_event_shifts(
            a_pack
                .map(|p| &p.frame_events)
                .and_then(|e| e.registrations()),
            b_pack
                .map(|p| &p.frame_events)
                .and_then(|e| e.registrations()),
            old.frame_rate_8_8(),
            new.frame_rate_8_8(),
        );
        tasks.push(PairTask {
            pair,
            structure,
            structure_non_semantic,
            units,
            frame_shifts: shifts,
        });
    }

    let run_pair = |task: PairTask| -> PairOutcome {
        let mut non_semantic_suppressed = 0usize;
        let mut fallback_to_pcode = 0usize;
        let mut units = Vec::new();
        for (a, b, body) in task.units {
            let a_ref = a.as_ref().map(UnitOwned::as_unit);
            let b_ref = b.as_ref().map(UnitOwned::as_unit);
            if let Some(u) = compare_unit(
                a_ref.as_ref(),
                b_ref.as_ref(),
                body,
                opts,
                &mut non_semantic_suppressed,
                &mut fallback_to_pcode,
            ) {
                units.push(u);
            }
        }
        units.sort_by(|a, b| a.name.cmp(&b.name));
        let (old_key, new_key) = task.pair.keys();
        let key = new_key.or(old_key).expect("aligned script key").display();
        let structure = task.structure;
        let structure_non_semantic = task.structure_non_semantic;
        let frame_shifts = task.frame_shifts;
        let change = match task.pair {
            AlignedAs3::SamePair(_)
                if structure.is_empty()
                    && units.is_empty()
                    && frame_shifts.is_empty()
                    && (structure_non_semantic == 0 || !opts.show_non_semantic) =>
            {
                return PairOutcome {
                    diff: None,
                    non_semantic_suppressed: non_semantic_suppressed + structure_non_semantic,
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
                frame_event_shifts: frame_shifts,
            }),
            non_semantic_suppressed: non_semantic_suppressed + structure_non_semantic,
            fallback_to_pcode,
        }
    };

    let outcomes: Vec<PairOutcome> = if parallel && tasks.len() > 1 {
        tasks.into_par_iter().map(run_pair).collect()
    } else {
        tasks.into_iter().map(run_pair).collect()
    };

    for out in outcomes {
        report.summary.non_semantic_suppressed += out.non_semantic_suppressed;
        report.summary.fallback_to_pcode += out.fallback_to_pcode;
        if let Some(sd) = out.diff {
            record(
                sd.key,
                sd.language,
                sd.change,
                sd.frame_event_shifts,
                report,
            );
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
    /// The declaring trait's metadata differs only by compiler position noise
    /// (`is_compiler_position_metadata_drift`); folded in the semantic modes, verbatim in
    /// raw p-code.
    metadata_drift: bool,
}

struct PlannedUnit {
    key: UnitKey,
    body: BodyChange,
    /// The method graphs `compare_bodies` already decoded for a paired unit, shared with the
    /// rendering stage so changed bodies are never decoded twice. `None` keeps changed units
    /// with no paired body (added/removed ones) on their single `as3_pcode_both` decode, and
    /// lets suppressed units drop their graphs as soon as the plan moves on.
    graphs: Option<SideGraphs>,
}

struct SideGraphs {
    old: Arc<MethodGraph>,
    new: Arc<MethodGraph>,
}

struct UnitPlan {
    units: Vec<PlannedUnit>,
    non_semantic: usize,
}

fn compare_bodies(
    index: &As3PairIndex<'_>,
    old: Option<&PackEntry>,
    new: Option<&PackEntry>,
    buffers: &mut BodyBuffers,
    opts: &DiffOptions,
) -> UnitPlan {
    let keys: BTreeSet<_> = old
        .into_iter()
        .chain(new)
        .flat_map(|p| p.units.keys())
        .collect();
    let mut plan = UnitPlan {
        units: Vec::new(),
        non_semantic: 0,
    };
    let sides = old.zip(new).map(|(a, b)| {
        (
            (index.abc_of_pack(a), index.pools_of_pack(a)),
            (index.abc_of_pack(b), index.pools_of_pack(b)),
        )
    });
    let pcode = opts.script_mode == ScriptMode::Pcode;
    for key in keys {
        let a = old.and_then(|p| p.units.get(key));
        let b = new.and_then(|p| p.units.get(key));
        let mut body = BodyChange::default();
        let mut graphs: Option<SideGraphs> = None;
        if let Some((a, b)) = a.zip(b) {
            body.metadata_drift = !pcode && a.metadata != b.metadata && a.drift_key == b.drift_key;
            let declaration_changed = a.signature != b.signature
                || (a.metadata != b.metadata && !body.metadata_drift)
                || a.has_body != b.has_body;
            if a.has_body && b.has_body {
                let ((old_abc, old_pools), (new_abc, new_pools)) = sides.expect("paired packs");
                let old_graph = Arc::new(script_index::method_graph(old_abc, old_pools, a.index));
                let new_graph = Arc::new(script_index::method_graph(new_abc, new_pools, b.index));
                let mut changed = |strict| {
                    buffers.old.clear();
                    buffers.new.clear();
                    script_index::encode_graph(
                        old_abc,
                        old_pools,
                        &old_graph,
                        strict,
                        &mut buffers.old,
                    );
                    script_index::encode_graph(
                        new_abc,
                        new_pools,
                        &new_graph,
                        strict,
                        &mut buffers.new,
                    );
                    buffers.old != buffers.new
                };
                body.raw = changed(true);
                if body.raw && !pcode && !opts.show_non_semantic {
                    body.normalized = Some(changed(false));
                }
                graphs = Some(SideGraphs {
                    old: old_graph,
                    new: new_graph,
                });
            }
            if !declaration_changed
                && (!body.raw || body.normalized == Some(false))
                && !body.metadata_drift
            {
                plan.non_semantic += usize::from(body.raw);
                continue;
            }
        }
        plan.units.push(PlannedUnit {
            key: key.clone(),
            body,
            graphs,
        });
    }
    plan
}

fn structure_changes(
    a: Option<&PackEntry>,
    b: Option<&PackEntry>,
    opts: &DiffOptions,
) -> (Vec<FieldChange>, usize) {
    let a_map = a.map(|pack| &pack.structure);
    let b_map = b.map(|pack| &pack.structure);
    let keys: BTreeSet<_> = a_map
        .into_iter()
        .chain(b_map)
        .flat_map(BTreeMap::keys)
        .collect();
    let mut fields = Vec::new();
    let mut non_semantic = 0usize;
    for key in keys {
        let old = a_map.and_then(|map| map.get(key));
        let new = b_map.and_then(|map| map.get(key));
        if old == new {
            continue;
        }
        let field = |name: &str| FieldChange {
            field: name.to_owned(),
            old: old.cloned().unwrap_or_default(),
            new: new.cloned().unwrap_or_default(),
        };
        // Non-semantic structure drift is folded per mode: dropped (counted non-semantic) in
        // the semantic modes by default, kept annotated under `show_non_semantic`, verbatim
        // under raw p-code. One-sided entries (added/removed metadata or a field appearing on
        // one side only) never match.
        let is_non_semantic = old
            .zip(new)
            .is_some_and(|(o, n)| is_non_semantic_structure_change(key, o, n, a, b));
        if is_non_semantic {
            if opts.script_mode == ScriptMode::Pcode {
                fields.push(field(key));
            } else if opts.show_non_semantic {
                fields.push(field(&format!("{key}{NON_SEMANTIC_FIELD_SUFFIX}")));
            } else {
                non_semantic += 1;
            }
        } else {
            fields.push(field(key));
        }
    }
    (fields, non_semantic)
}

type PackCode = BTreeMap<PackKey, (PackId, BTreeMap<UnitKey, Code>)>;

fn as3_code(
    index: &As3PairIndex<'_>,
    packs: &BTreeMap<PackKey, PackEntry>,
    requests: &BTreeMap<PackKey, BTreeSet<UnitKey>>,
    graphs: &BTreeMap<(PackKey, UnitKey), Arc<MethodGraph>>,
    opts: &DiffOptions,
    parallel: bool,
) -> PackCode {
    let pcode = opts.script_mode == ScriptMode::Pcode;
    let need_raw = pcode || opts.show_non_semantic;
    let need_norm = !pcode;
    let jobs: Vec<_> = requests.iter().collect();
    let compute = |(name, keys): (&PackKey, &BTreeSet<UnitKey>)| -> (PackKey, (PackId, BTreeMap<UnitKey, Code>)) {
        let pack = &packs[name];
        let abc = index.abc_of_pack(pack);
        let pools = index.pools_of_pack(pack);
        let units = keys
            .iter()
            .map(|key| {
                let unit = &pack.units[key];
                // Changed paired bodies arrive with the graph `compare_bodies` already
                // decoded; only added/removed units still pay their own decode here.
                let (raw, normalized) = match graphs.get(&(name.clone(), key.clone())) {
                    Some(graph) => script_index::render_graph(abc, pools, graph, need_raw, need_norm),
                    None => script_index::as3_pcode_both(abc, pools, unit.index, need_raw, need_norm),
                };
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

type PackBodies = BTreeMap<PackId, rustc_hash::FxHashMap<Owner, AstBody>>;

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
    if requests.is_empty() || opts.script_mode == ScriptMode::Pcode {
        return Inspection {
            bodies: BTreeMap::new(),
            warnings: warnings(inventory.diagnostics()),
        };
    }
    let mut requested = BTreeSet::new();
    let mut targets_by_pack: FxHashMap<PackId, FxHashSet<Owner>> = FxHashMap::default();
    for (pk, unit_keys) in requests {
        let pack = &packs[pk];
        requested.insert(pack.id);
        let entry = targets_by_pack.entry(pack.id).or_default();
        for uk in unit_keys {
            if let Some(u) = pack.units.get(uk) {
                entry.insert(u.owner.clone());
            }
        }
    }
    let swf = inventory.swf();
    let (pack_results, diags) = Exporter::with_deobfuscate(swf, opts.deobfuscate).inspect_as3_diff(
        inventory,
        &requested,
        parallel,
        |pv, ast| {
            // The per-pack owner set is consumed as a sorted snapshot: `as3_bodies` matches
            // owners structurally, and a deterministic order keeps its own ordering stable.
            let targets = targets_by_pack
                .get(&pv.id())
                .map(|owners| owners.iter().cloned().collect::<Vec<_>>());
            ast::as3_bodies(ast, targets.as_deref())
        },
    );
    Inspection {
        bodies: pack_results
            .into_iter()
            .map(|(id, bodies)| (id, bodies.into_iter().collect()))
            .collect(),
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
    // Owners arrive one unit at a time and never repeat within a pack, so a hash lookup
    // replaces the linear scan; the entry is removed to keep the "consume once" property the
    // linear `swap_remove` version had.
    let ast = ast
        .get_mut(&pack.id)
        .and_then(|bodies| bodies.remove(owner));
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
        self.ast.as_ref().map_or(
            if self.has_body {
                BodyState::InFlight
            } else {
                BodyState::Ok
            },
            |ast| ast.state,
        )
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
            CodeViewKind::As if self.ast.is_none() && self.has_body => {
                lines.push("// ActionScript unavailable".into())
            }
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

/// The verdict of one paired unit, decided before any rendering: what changed, or whether the
/// unit survived at all. Pure, so the rendering stage can be reasoned about separately.
fn judge_unit(
    old: Option<&Unit<'_>>,
    new: Option<&Unit<'_>>,
    change: &BodyChange,
    opts: &DiffOptions,
    degradation: Option<FallbackReason>,
    non_semantic_suppressed: &mut usize,
) -> Option<SemanticVerdict> {
    match (old, new) {
        (Some(a), Some(b)) => {
            let pcode = opts.script_mode == ScriptMode::Pcode;
            let signature = a.signature != b.signature;
            let metadata = a.metadata != b.metadata && !change.metadata_drift;
            // Raw p-code compares bytes verbatim; the semantic modes gate on the AST (or on
            // the normalized p-code when the AST could not decide).
            let code_changed = if pcode {
                a.code.raw != b.code.raw
            } else {
                !equivalent(a, b, degradation.is_none(), change.normalized)
            };
            let body = a.has_body != b.has_body || (change.raw && code_changed);
            if signature || metadata || body {
                Some(SemanticVerdict::Changed {
                    signature,
                    metadata,
                    body,
                })
            } else if !opts.show_non_semantic {
                *non_semantic_suppressed += 1;
                None
            } else {
                Some(SemanticVerdict::NonSemantic)
            }
        }
        (None, Some(_)) => Some(SemanticVerdict::Added),
        (Some(_), None) => Some(SemanticVerdict::Removed),
        (None, None) => None,
    }
}

/// The shadowed-identifier set for one unit pair's fold: both signatures and both rendered
/// bodies when both sides exist, else just the present side's.
fn unit_signature<'u>(unit: Option<&'u Unit<'_>>) -> &'u str {
    unit.map_or("", |u| u.signature)
}
/// view carries when the run degraded to p-code. Position-metadata drift shows in the
/// declaration line itself, so it keeps the `.as` view even when the body is unchanged.
fn select_code_views(
    old: Option<&Unit<'_>>,
    new: Option<&Unit<'_>>,
    change: &BodyChange,
    opts: &DiffOptions,
    degradation: Option<FallbackReason>,
    verdict: SemanticVerdict,
) -> (Vec<CodeViewKind>, Option<FallbackReason>) {
    let non_semantic = verdict == SemanticVerdict::NonSemantic;
    let body_changed = matches!(verdict, SemanticVerdict::Changed { body: true, .. });
    let pcode_view = if opts.script_mode == ScriptMode::Pcode || non_semantic {
        CodeViewKind::RawPcode
    } else {
        CodeViewKind::NormalizedPcode
    };
    let needs_raw_view = (opts.script_mode == ScriptMode::Pcode || non_semantic)
        && old.zip(new).is_some_and(|(a, b)| {
            a.source(true) == b.source(true) && change.raw && !change.metadata_drift
        });
    let semantic_pcode_only = opts.script_mode != ScriptMode::Pcode
        && body_changed
        && old
            .zip(new)
            .is_some_and(|(a, b)| a.source(false) == b.source(false));
    match opts.script_mode {
        ScriptMode::As => (vec![CodeViewKind::As], None),
        ScriptMode::Pcode => (vec![pcode_view], None),
        ScriptMode::Auto if non_semantic && degradation.is_none() && change.metadata_drift => {
            (vec![CodeViewKind::As], None)
        }
        ScriptMode::Auto if degradation.is_some() || needs_raw_view => {
            (vec![pcode_view], degradation)
        }
        ScriptMode::Auto if semantic_pcode_only => (vec![CodeViewKind::NormalizedPcode], None),
        ScriptMode::Auto => (vec![CodeViewKind::As], None),
    }
}

/// One view's hunks: align the rendered lines, folding the implicit receiver and the update
/// spellings in the semantic modes so a hunk shows only the real change, and score the
/// p-code similarity when the `.as` text diverged further than the bytecode did.
fn build_view_hunks(
    old: Option<&Unit<'_>>,
    new: Option<&Unit<'_>>,
    kind: CodeViewKind,
    opts: &DiffOptions,
    non_semantic: bool,
    fallback: Option<FallbackReason>,
) -> CodeViewDiff {
    let pcode_run = opts.script_mode == ScriptMode::Pcode;
    let raw_source = pcode_run || non_semantic;
    let a = old.map_or_else(Vec::new, |unit| unit.lines(kind, raw_source));
    let b = new.map_or_else(Vec::new, |unit| unit.lines(kind, raw_source));
    // The semantic `.as` view folds the same `this.` receiver and standalone update spellings
    // the verdict already ignores; raw p-code, non-semantic retention, and p-code views keep
    // the raw lines.
    let fold = (kind == CodeViewKind::As
        && !pcode_run
        && !opts.show_non_semantic
        && !a.is_empty()
        && !b.is_empty())
    .then(|| {
        let shadowed = old.map_or_else(
            || shared_shadowed("", &[], unit_signature(new), &b),
            |unit| shared_shadowed(unit.signature, &a, unit_signature(new), &b),
        );
        (
            canonical_lines(&a, &shadowed),
            canonical_lines(&b, &shadowed),
        )
    });
    let (sim_a, sim_b): (&Vec<String>, &Vec<String>) = match fold.as_ref() {
        Some((old_keys, new_keys)) => (old_keys, new_keys),
        None => (&a, &b),
    };
    let pcode_similarity_bps =
        if kind == CodeViewKind::As && sim_a != sim_b && !sim_a.is_empty() && !sim_b.is_empty() {
            let prefix = sim_a.iter().zip(sim_b).take_while(|(x, y)| x == y).count();
            let suffix = sim_a[prefix..]
                .iter()
                .rev()
                .zip(sim_b[prefix..].iter().rev())
                .take_while(|(x, y)| x == y)
                .count();
            let trivial_overlap = prefix + suffix;
            let max_len = sim_a.len().max(sim_b.len());
            let guaranteed_ok = (trivial_overlap as u64 * 10_000) / (max_len as u64) >= 7500;
            if guaranteed_ok {
                None
            } else {
                let min_len = sim_a.len().min(sim_b.len());
                let max_possible = (min_len as u64 * 10_000) / (max_len as u64);
                let as_low = max_possible < 7500 || pcode_similarity_bps(sim_a, sim_b) < 7500;
                if as_low {
                    old.zip(new).and_then(|(a, b)| {
                        let (a, b) = if pcode_run {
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
    let mut hunks = match fold.as_ref() {
        Some((old_keys, new_keys)) => diff_lines_by_key(
            &a,
            &b,
            old_keys,
            new_keys,
            opts.context_lines,
            None,
            Some(MaskStrategy::always(local_register_mask)),
        ),
        None => diff_lines_realigning(
            &a,
            &b,
            opts.context_lines,
            None,
            MaskStrategy::on_wide_changes(local_register_mask),
        ),
    };
    if fold.is_some() && hunks.is_empty() && a != b {
        // The keys folded every line while the text still differs (for example two spellings
        // of one update): never hide that, fall back to the raw alignment.
        hunks = diff_lines_realigning(
            &a,
            &b,
            opts.context_lines,
            None,
            MaskStrategy::on_wide_changes(local_register_mask),
        );
    }
    CodeViewDiff {
        kind,
        fallback,
        pcode_similarity_bps,
        hunks,
    }
}

fn compare_unit(
    old: Option<&Unit<'_>>,
    new: Option<&Unit<'_>>,
    change: BodyChange,
    opts: &DiffOptions,
    non_semantic_suppressed: &mut usize,
    fallback_to_pcode: &mut usize,
) -> Option<UnitDiff> {
    let name = new.or(old)?.name.to_owned();
    let degradation = fallback(old, new);
    let verdict = judge_unit(
        old,
        new,
        &change,
        opts,
        degradation,
        non_semantic_suppressed,
    )?;
    let (kinds, fallback) = select_code_views(old, new, &change, opts, degradation, verdict);
    *fallback_to_pcode += usize::from(fallback.is_some());
    if !opts.include_hunks {
        // Verdict-only run (`--format stat` / `json-stat`): the counts and the flow above are
        // untouched, but no source text is rendered or diffed.
        return Some(UnitDiff {
            name,
            verdict,
            views: Vec::new(),
        });
    }
    let non_semantic = verdict == SemanticVerdict::NonSemantic;
    let views = kinds
        .into_iter()
        .map(|kind| build_view_hunks(old, new, kind, opts, non_semantic, fallback))
        .collect();
    Some(UnitDiff {
        name,
        verdict,
        views,
    })
}

fn pack_hunks(
    structure: Vec<FieldChange>,
    units: Vec<UnitDiff>,
    added: bool,
    opts: &DiffOptions,
) -> Vec<TextHunk> {
    if !opts.include_hunks {
        return Vec::new();
    }
    let lines: Vec<_> = structure
        .into_iter()
        .map(|field| {
            format!(
                "{}: {}",
                field.field,
                if added { field.new } else { field.old }
            )
        })
        .collect();
    let (a, b) = if added {
        (&[][..], &lines[..])
    } else {
        (&lines[..], &[][..])
    };
    let mut hunks = diff_lines_realigning(
        a,
        b,
        opts.context_lines,
        Some("structure".into()),
        MaskStrategy::on_wide_changes(local_register_mask),
    );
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

fn record(
    key: String,
    language: ScriptLanguage,
    change: ScriptChange,
    frame_event_shifts: Vec<super::FrameEventShift>,
    report: &mut DiffReport,
) {
    match &change {
        ScriptChange::Added { .. } => report.summary.added += 1,
        ScriptChange::Removed { .. } => report.summary.removed += 1,
        ScriptChange::Modified { .. } => report.summary.modified += 1,
        ScriptChange::Renamed { .. } => report.summary.renamed += 1,
    }
    report.scripts.push(ScriptDiff {
        key,
        language,
        change,
        frame_event_shifts,
    });
}

#[cfg(test)]
mod tests {
    use super::super::{diff_swfs, CodeViewKind, DiffKind, ScriptMode, Swf};
    use crate::abc::{
        ns_kind, pool, Abc, Class, Instance, MethodBody, MethodInfo, Script, Trait, TraitData,
    };
    use crate::diff::{DiffLine, DiffOptions, ScriptChange, SemanticVerdict};
    use crate::tags::code;
    use crate::types::Rect;
    use crate::{Compression, SaveOptions, Tag};

    fn parsed(tags: Vec<Tag>) -> Swf {
        let mut tags = tags;
        tags.extend([
            Tag::new(code::SHOW_FRAME, vec![]),
            Tag::new(code::END, vec![]),
        ]);
        let bytes = Swf::new(
            10,
            Rect {
                x_min: 0,
                x_max: 800,
                y_min: 0,
                y_max: 600,
            },
            24.0,
            1,
            tags,
        )
        .save(&SaveOptions {
            compression: Compression::None,
            encrypt: false,
        })
        .unwrap();
        Swf::parse(&bytes).unwrap()
    }

    fn method(abc: &mut Abc, bytes: &[u8]) -> usize {
        let method = abc.methods.len();
        abc.methods.push(MethodInfo {
            param_types: vec![],
            return_type: 0,
            name: 0,
            flags: 0,
            optional: vec![],
            param_names: vec![],
        });
        abc.body_of.push(Some(abc.bodies.len()));
        abc.bodies.push(MethodBody {
            method,
            max_stack: 4,
            max_regs: 4,
            init_scope_depth: 0,
            max_scope_depth: 2,
            code: bytes.to_vec(),
            exceptions: vec![],
            traits: vec![],
        });
        method
    }

    /// One class exposing a single `run` method whose body is `run_code`; the remaining
    /// initializers are bare `returnvoid`, so the paired diff isolates the `run` body change.
    fn single_class_swf(run_code: &[u8]) -> Swf {
        let mut abc = Abc::empty();
        let package = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
        let cls = pool::qname(&mut abc, package, "Example");
        let run_name = pool::qname(&mut abc, package, "run");
        let script_init = method(&mut abc, &[0x47]);
        let cinit = method(&mut abc, &[0x47]);
        let iinit = method(&mut abc, &[0x47]);
        let run = method(&mut abc, run_code);
        abc.instances.push(Instance {
            name: cls,
            super_name: 0,
            flags: 0,
            protected_ns: 0,
            interfaces: vec![],
            iinit,
            traits: vec![],
        });
        abc.classes.push(Class {
            cinit,
            traits: vec![Trait {
                name: run_name,
                attrs: 0,
                data: TraitData::Method {
                    disp_id: 0,
                    method: run,
                },
                metadata: vec![],
            }],
        });
        abc.scripts.push(Script {
            init: script_init,
            traits: vec![Trait {
                name: cls,
                attrs: 0,
                data: TraitData::Class {
                    slot_id: 0,
                    class: 0,
                },
                metadata: vec![],
            }],
        });
        let mut bytes = vec![0; 5];
        bytes.extend(abc.to_bytes());
        parsed(vec![Tag::new(code::DO_ABC2, bytes)])
    }

    fn script_opts(mode: ScriptMode) -> DiffOptions {
        DiffOptions {
            kinds: [DiffKind::Export(crate::export::Kind::Scripts)].into(),
            script_mode: mode,
            ..Default::default()
        }
    }

    fn body_hunk_lines(report: &crate::diff::DiffReport) -> Vec<(u8, &str)> {
        report
            .scripts
            .iter()
            .flat_map(|s| match &s.change {
                ScriptChange::Modified { units, .. } => units.iter().collect::<Vec<_>>(),
                _ => Vec::new(),
            })
            .flat_map(|u| u.views.iter())
            .flat_map(|v| v.hunks.iter())
            .flat_map(|h| h.lines.iter())
            .map(|line| match line {
                DiffLine::Context(t) => (0, t.as_str()),
                DiffLine::Delete(t) => (1, t.as_str()),
                DiffLine::Insert(t) => (2, t.as_str()),
            })
            .collect()
    }

    /// The graphs `compare_bodies` decodes must be the ones rendered into the p-code views:
    /// the changed `run` body shows `pushbyte 7` removed and `pushbyte 8` inserted in raw
    /// p-code (re-decoded by `as3_code` from the reused graph), and the unchanged
    /// initializers stay quiet.
    #[test]
    fn changed_paired_bodies_render_from_the_graphs_compare_bodies_decoded() {
        let old = single_class_swf(&[0x24, 7, 0x48]);
        let new = single_class_swf(&[0x24, 8, 0x48]);

        let report = diff_swfs(&old, &new, &script_opts(ScriptMode::Pcode)).unwrap();
        assert_eq!(report.summary.modified, 1, "{report:#?}");
        let lines = body_hunk_lines(&report);
        assert!(
            lines
                .iter()
                .any(|(op, text)| *op == 1 && text.ends_with("pushbyte 7")),
            "{lines:?}"
        );
        assert!(
            lines
                .iter()
                .any(|(op, text)| *op == 2 && text.ends_with("pushbyte 8")),
            "{lines:?}"
        );
        // No line from either side's graph leaks into the other unit or side.
        assert!(
            lines.iter().all(|(op, text)| *op == 0
                || !text.contains("pushbyte 6") && !text.contains("pushbyte 9")),
            "{lines:?}"
        );

        // The same reused graphs also feed the normalized rendering in the semantic mode.
        let auto = diff_swfs(&old, &new, &script_opts(ScriptMode::Auto)).unwrap();
        assert_eq!(auto.summary.modified, 1, "{auto:#?}");
        let ScriptChange::Modified { units, .. } = &auto.scripts[0].change else {
            panic!("{auto:#?}");
        };
        let names: Vec<_> = units.iter().map(|u| u.name.clone()).collect();
        let unit = units
            .iter()
            .find(|u| u.name == "static run")
            .unwrap_or_else(|| panic!("run unit missing, names: {names:?}"));
        assert!(
            matches!(unit.verdict, SemanticVerdict::Changed { body: true, .. }),
            "{unit:#?}"
        );
        let as_view = unit
            .views
            .iter()
            .find(|v| v.kind == CodeViewKind::As)
            .expect("as view");
        let as_lines: Vec<(u8, &str)> = as_view
            .hunks
            .iter()
            .flat_map(|h| &h.lines)
            .map(|line| match line {
                DiffLine::Context(t) => (0, t.as_str()),
                DiffLine::Delete(t) => (1, t.as_str()),
                DiffLine::Insert(t) => (2, t.as_str()),
            })
            .collect();
        assert!(as_lines.iter().any(|(op, _)| *op == 1), "{as_lines:?}");
        assert!(as_lines.iter().any(|(op, _)| *op == 2), "{as_lines:?}");
    }
}
