//! The AS3 inspection driver: one raw [`InputView`] inventory and one [`Selection`] go in,
//! the selected packs' post-dry-run ASTs come out as one stable report per input.
//!
//! Two phases, shared by [`Exporter::inspect_as3`] and [`batch_inspect_as3`]:
//!
//! 1. **Plan (once).** The inventory's own parse enumerates the script packs. The driver
//!    attaches `.as` paths where the serial export's naming and deduplication rules give
//!    a provable result. If an ABC's paths are unproven or class references block its
//!    enumeration, subsequent packs have unknown paths at planning time. A per-ABC proof
//!    also determines which unselected packs can be skipped and which ABCs can be sharded.
//!    The caller's selector receives the inventory once. [`Selection::Only`] matches the
//!    current input and pass. A foreign or stale ID, an unknown ABC ordinal, or an invalid
//!    script or pack index yields [`DiagnosticKind::InvalidSelection`]. Duplicate matching
//!    IDs select the pack once. An empty match needs no conversion.
//!
//!    Unenumerable ABCs retain their raw and parsed evidence in the inventory.
//! 2. **Execute.** The inventory's own parse serves the decompiler unchanged: no file is
//!    read and no ABC is parsed again. Selected packs are visited with the opt-in AS3 AST
//!    hook ([`script::inspect_pack_with`]) in serial export order, each visit synchronous
//!    after that pack's conversion-and-null-print dry run. The callback runs when the pass
//!    yields usable AST evidence. The driver derives per-pack AST coverage from failed body
//!    records, degradation events and rendering failures. A
//!    visitor panic and a conversion panic are diagnosed separately; a visitor panic loses
//!    only its own pack, while a conversion panic in an ABC the proof does not clear also
//!    loses the ABC's shared identifier state — the remaining selected packs of that ABC are
//!    reported unknown instead of trusted.
//!
//! Skippable and shardable are different semantics: skipping means an unselected pack's
//! conversion may be left out, sharding means an ABC's packs may be split across micro-batch
//! workers. Both use the same conservative proof here. An ABC it does not clear takes the
//! serial fallback: its unselected packs are still walked in normal path order — converted
//! and null-printed, never written, never handed to the callback — so the shared naming,
//! collision and case state advances exactly as the full export's does.
//!
//! AS3 only: no AS1/2 script is visited and nothing is written to disk. The full export
//! paths are untouched; a run that never calls the driver performs no extra work.

pub(crate) mod inventory;
pub(crate) mod report;

pub use inventory::{AbcId, AbcView, InputId, InputIdentity, InputView, PackId, PackView, Selection};
pub use report::{AbcReport, AstCoords, BatchInspectionReport, Coverage, Diagnostic, DiagnosticKind, DiagnosticPhase, InputReport, InspectionStats, Location, OwnedInputIdentity, PackReport, PackStatus, Stage};

pub use super::batch::{Rounds, batch_inspect_as3};
pub use crate::abc::decomp::inspection::ConversionCounts;

use std::collections::{BTreeSet, HashMap, HashSet};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;

use rayon::prelude::*;

use super::batch::{abc_shard_safe, pack_weight};
use super::{AstVisit, Exporter};
use crate::abc::Abc;
use crate::abc::decomp::ctx::{Config, Ctx};
use crate::abc::decomp::script::{self, Pack, PackAst};
use crate::abc::decomp::{SwfContext, with_big_stack};

use report::Diagnostic as DiagnosticT;

/// Conversion evidence of one executed input: the decompiler's own opt-in counts, summed
/// over every pack the driver ran — selected packs and the serial fallback's
/// state-advancing packs alike.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ObservedCounts {
    /// Conversion entries the opt-in passes observed (roots and closures; failures included).
    pub counts: ConversionCounts,
    /// Packs whose conversion panicked before any evidence could be reported; their counts
    /// are missing from [`Self::counts`]. The totals of every pack that did report stay exact.
    pub unmeasured_packs: usize,
}

impl ObservedCounts {
    pub(crate) fn add(&mut self, counts: ConversionCounts) {
        self.counts.roots += counts.roots;
        self.counts.closures += counts.closures;
        self.counts.recursive_references += counts.recursive_references;
        self.counts.no_body += counts.no_body;
    }

    pub(crate) fn merge(&mut self, other: ObservedCounts) {
        self.add(other.counts);
        self.unmeasured_packs += other.unmeasured_packs;
    }
}

/// How a selected pack's execution ended.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PackExecKind {
    /// The dry run completed but the visitor panicked; the AST itself was fully converted.
    VisitorFailed,
    /// The conversion (or the null print of it) panicked; the AST state is incomplete.
    ConversionFailed,
}

/// One pack of the driver's serial plan: its opaque id, raw coordinates, work weight, and the
/// final deduped `.as` path. `abc` is the pack's ABC's index among the input's parsed ABCs
/// (the order `into_parsed_abc_tags` and every planned pack use — zero-pack ABCs included);
/// `group` is the pack's group's index among the plan's pack groups (zero-pack ABCs have no
/// group), which indexes `skippable`. `abc_ordinal` is the tag's ordinal among all ABC tags,
/// as [`PackId`] carries.
#[derive(Debug, Clone)]
pub(crate) struct SerialPack {
    pub id: PackId,
    pub order: usize,
    pub abc: usize,
    pub group: usize,
    pub abc_ordinal: u32,
    pub tag_path: Vec<usize>,
    pub script: usize,
    pub pack: usize,
    pub traits: Vec<usize>,
    pub is_simple: bool,
    /// The pack's final `.as` path, `None` when planning could not establish one (an
    /// unproven predecessor's unknown names could dedupe against it). Path provenance and
    /// convertibility are separate: a pack with `None` stays selectable and convertible,
    /// its report entry and callback view carry `path: None`.
    pub path: Option<String>,
    pub weight: u64,
}

/// The driver's serial plan for one SWF: every pack of the inventory's parse in export order
/// (each with its normal raw coordinates) and, per parsed ABC, whether the conservative proof
/// allows skipping unselected packs (and sharding the ABC). Carries owned data only — the type
/// index is the caller's, so batch artifacts never pin one per input.
#[derive(Clone)]
pub(crate) struct SerialPlan {
    /// Every pack of the input, in plan order; `path: None` where planning could not trust
    /// one. The plan's order equals the shell pack list's order.
    pub packs: Vec<SerialPack>,
    pub skippable: Vec<bool>,
    /// Paths after this ABC cannot be deduplicated against its unenumerated packs.
    pub(crate) first_blocked_abc: Option<u32>,
}

impl SerialPlan {
    /// The plan's paths in pack order, `None` where the path is unknown. The report
    /// assembly zips this against the shell's pack list.
    pub(crate) fn paths(&self) -> Vec<Option<String>> {
        self.packs.iter().map(|p| p.path.clone()).collect()
    }
}

/// The per-input plan an inspection load produces: the serial plan (owned data only — no type
/// index, so batch artifacts never pin one per input), the selection resolved to
/// (parsed-abc index, script, pack) coordinates, and the input's id. The decision is made
/// once; later phases only map it.
#[derive(Clone)]
pub(crate) struct InputPlan {
    pub input_id: InputId,
    pub serial: SerialPlan,
    pub matched: BTreeSet<(usize, usize, usize)>,
}

/// The per-input artifacts a batch inspection assembles its report from.
pub(crate) struct InputArtifacts {
    pub plan: InputPlan,
    /// The raw report built while the inventory was alive: identity, ABC manifest, the
    /// inventory's own diagnostics, manifest coverage.
    pub shell: InputReport<()>,
    /// This input's own read/parse rounds of the batch's scheduled phase.
    pub rounds: Rounds,
    /// Whether the plan phase panicked after the shell was stashed; the report stays partial.
    pub plan_panicked: bool,
    pub selection_incomplete: bool,
    /// Failed executions: (plan order, how).
    pub failed: Vec<(usize, PackExecKind)>,
    /// Synthesized AST coverage of failed packs, by plan order.
    pub failed_coverage: Vec<(usize, Coverage)>,
    /// Synthesized AST coverage of visited packs, by plan order.
    pub visit_coverage: Vec<(usize, Coverage)>,
    /// Selected packs reported unknown after a state loss: plan orders.
    pub unknown: Vec<usize>,
    /// The driver's typed diagnostics (unmatched ids, failures, unknowns).
    pub diags: Vec<DiagnosticT>,
    pub counts: ObservedCounts,
}

/// The driver's serial outcome for one SWF: everything the report assembly needs.
pub(crate) struct SerialOutcome<R> {
    /// Visited packs: (plan order, visit).
    pub visits: Vec<(usize, AstVisit<R>)>,
    /// The synthesized AST coverage of each visited pack, by plan order.
    pub visit_coverage: Vec<(usize, Coverage)>,
    /// Failed packs: (plan order, how).
    pub failed: Vec<(usize, PackExecKind)>,
    /// Synthesized AST coverage of failed packs, by plan order.
    pub failed_coverage: Vec<(usize, Coverage)>,
    /// Selected packs reported unknown after a state loss: plan orders.
    pub unknown: Vec<usize>,
    /// The driver's typed diagnostics (failures, unknowns), location-pinned.
    pub diags: Vec<DiagnosticT>,
    pub counts: ObservedCounts,
}

impl<R> Default for SerialOutcome<R> {
    fn default() -> Self {
        SerialOutcome { visits: Vec::new(), visit_coverage: Vec::new(), failed: Vec::new(), failed_coverage: Vec::new(), unknown: Vec::new(), diags: Vec::new(), counts: ObservedCounts::default() }
    }
}

/// Precomputed per-ABC context parts shared from planning into batch sharding and serial
/// execution so neither recomputes custom namespaces or colliding multinames.
pub(crate) type AbcCtxSeed = (
    HashMap<String, crate::abc::decomp::names::Dotted>,
    Option<HashSet<usize>>,
);

/// Plans one input: the inventory's single decode has happened; this resolves paths, runs the
/// safety proof, attaches the paths to the records and returns the plan the selector sees.
///
/// Paths are resolved like the serial export's, but only where they can be trusted:
///
/// - An ABC the proof clears has order-independent printed names, so its packs' relative
///   paths are exact on a fresh context; they are computed and deduped globally in serial
///   order. Safe ABCs are never replayed for paths.
/// - A fresh-context path is computed only for an ABC the proof clears: its printed names
///   are order-independent, so the fresh-context name is exact and dedupes globally over
///   every proven pack so far.
/// - An ABC the proof does not clear gets `None` paths — never a guessed path — and poisons
///   every later ABC's paths too: the unproven names could dedupe against or collide with
///   any later path. No pack is converted here; planning performs zero AST work, so the
///   callback's view of the work budget (stats) shows only the execution.
/// - The authoritative paths are computed in [`execute_serial`]'s serial replay, which
///   refines `None` paths in place up to the last selected pack per ABC; report assembly
///   reads the refined plan.
pub(crate) fn plan_serial(
    inv: &mut InputView<'_>,
    deobfuscate: bool,
) -> (SerialPlan, Arc<crate::abc::decomp::index::AbcIndex>, Vec<Option<AbcCtxSeed>>, Vec<String>) {
    let _ = deobfuscate;
    // Enumerate and name every pack from the inventory's own parse; the paths are attached to
    // the records afterwards, once the immutable borrows have ended. The type index is
    // returned separately: the plan itself does not retain it, so a batch's artifacts never
    // pin one index per input for the whole run — the caller drops it when the input's
    // execution ends. The second element carries preparation-failure messages (an index build
    // panic on a malformed ABC): the caller turns them into the input's typed diagnostics.
    let first_blocked_abc = inv.abcs().find(|v| v.enumeration_blocked()).map(|v| v.id().ordinal);
    let parsed_count = inv.abcs().filter(|v| v.abc().is_some()).count();
    let (packs, skippable, index, mut ctx_seeds, ids_paths, prep_diags) = {
        let views: Vec<PackView> = inv.packs().collect();
        if views.is_empty() {
            (
                Vec::new(),
                Vec::new(),
                std::sync::Arc::new(crate::abc::decomp::index::AbcIndex::default()),
                vec![None; parsed_count],
                Vec::new(),
                Vec::<String>::new(),
            )
        } else {
            // Indexing runs the same name-collision traversal as pack enumeration.
            // Keep blocked ABCs in the manifest and parsed-slot numbering only.
            let abcs: Vec<&Abc> = inv.abcs().filter(|v| !v.enumeration_blocked()).filter_map(|v| v.abc()).collect();
            // The index build can panic on a malformed ABC (dangling method references reach the
            // trait indexing). The raw manifest is not touched by it; the caller reports the
            // input partial and no pack gets a path.
            let index = match catch_unwind(|| crate::abc::decomp::index_for(&abcs)) {
                Ok(index) => index,
                Err(payload) => {
                    return (
                        SerialPlan { packs: Vec::new(), skippable: Vec::new(), first_blocked_abc },
                        std::sync::Arc::new(crate::abc::decomp::index::AbcIndex::default()),
                        Vec::new(),
                        vec![plan_panic_message(payload.as_ref())],
                    );
                }
            };
            // The parsed index of each ABC ordinal: zero-pack ABCs have packs nowhere in the plan
            // but still occupy a parsed slot, so the two numberings are kept apart.
            let parsed_of_ordinal: HashMap<u32, usize> = inv.abcs().filter(|v| v.abc().is_some()).enumerate().map(|(i, v)| (v.id().ordinal, i)).collect();
            let mut ctx_seeds: Vec<Option<AbcCtxSeed>> = vec![None; parsed_count];
            let mut used: HashSet<String> = HashSet::new();
            // Whether an earlier ABC's printed names are unknown (an unproven predecessor): its
            // names could dedupe against — or collide case-insensitively with — any later path,
            // so one unproven ABC poisons every later path. Nothing here converts any pack: the
            // authoritative execution replays inside `execute_serial`, up to the last selected
            // pack per ABC, and refines the `None` paths there.
            let mut poisoned = false;
            let mut packs: Vec<SerialPack> = Vec::with_capacity(views.len());
            let mut skippable: Vec<bool> = Vec::new();
            let mut ids_paths: Vec<(PackId, String)> = Vec::new();
            let mut i = 0;
            while i < views.len() {
                let ordinal = views[i].abc_id().ordinal;
                // Pack views only exist for parsed ABCs, so `abc()` hands the model directly.
                let abc = views[i].abc();
                let end = i + views[i..].partition_point(|v| v.abc_id().ordinal == ordinal);
                let custom_ns = index.custom_namespaces(abc);
                let safe = abc_shard_safe(abc, &custom_ns);
                skippable.push(safe);
                let group = skippable.len() - 1;
                let abc_index = parsed_of_ordinal[&ordinal];
                if poisoned || !safe || first_blocked_abc.is_some_and(|blocked| blocked < ordinal) {
                    // Unproven names (this ABC's own proof failed, or an earlier ABC's would):
                    // the fresh-context path can be wrong after any predecessor's conversions,
                    // and no conversion runs here to prove it. The pack keeps its raw
                    // coordinates and stays selectable; only its path is unproven.
                    ctx_seeds[abc_index] = Some((custom_ns, None));
                    for v in &views[i..end] {
                        packs.push(SerialPack {
                            id: v.id(),
                            order: packs.len(),
                            abc: abc_index,
                            group,
                            abc_ordinal: ordinal,
                            tag_path: v.abc_id().tag_path.clone(),
                            script: v.pack().script,
                            pack: v.id().pack(),
                            traits: v.pack().traits.clone(),
                            is_simple: v.pack().is_simple,
                            path: None,
                            weight: pack_weight(abc, v.pack().script, &v.pack().traits),
                        });
                    }
                    poisoned = true;
                } else {
                    // Proven order-independent: the fresh-context path is exact. Deduped
                    // globally over every proven pack so far, in serial order.
                    let display_ns = crate::abc::usages::colliding_multinames(abc);
                    let ids = crate::abc::decomp::names::Idents::default();
                    let names = crate::abc::decomp::names::Names { abc, ids: &ids, custom_ns: &custom_ns, display_ns: &display_ns };
                    for v in &views[i..end] {
                        let (rel, _) = super::pack_rel_path(abc, v.pack().script, &v.pack().traits, &names, &ids, ".as", false);
                        let path = super::unique_pack_path(rel, ".as", &mut used);
                        packs.push(SerialPack {
                            id: v.id(),
                            order: packs.len(),
                            abc: abc_index,
                            group,
                            abc_ordinal: ordinal,
                            tag_path: v.abc_id().tag_path.clone(),
                            script: v.pack().script,
                            pack: v.id().pack(),
                            traits: v.pack().traits.clone(),
                            is_simple: v.pack().is_simple,
                            path: Some(path.clone()),
                            weight: pack_weight(abc, v.pack().script, &v.pack().traits),
                        });
                        ids_paths.push((v.id(), path));
                    }
                    ctx_seeds[abc_index] = Some((custom_ns, Some(display_ns)));
                }
                i = end;
            }
            (packs, skippable, index, ctx_seeds, ids_paths, Vec::<String>::new())
        }
    };
    for (id, path) in ids_paths {
        inv.set_pack_path(&id, path);
    }
    let _ = &mut ctx_seeds;
    (SerialPlan { packs, skippable, first_blocked_abc }, index, ctx_seeds, prep_diags)
}

/// Resolves a selection against a planned input: the matched (parsed-abc index, script, pack)
/// coordinates and one diagnostic per unmatched id. Only the current plan's own pass ids
/// match: a candidate id is first located by its token-free coordinates, then its pass token
/// is compared explicitly against the plan pack's own stamp — an id from another pass is a
/// diagnostic, never a match. Duplicate ids of the current pass dedup by pack identity.
///
/// A pack whose path the plan left unknown is still selectable by id: it keeps its raw
/// coordinates in the plan, so selecting one executes it; only its report path stays `None`.
pub(crate) fn match_plan(plan: &SerialPlan, input_id: InputId, selection: &Selection) -> (BTreeSet<(usize, usize, usize)>, Vec<DiagnosticT>) {
    match selection {
        Selection::None => return (BTreeSet::new(), Vec::new()),
        Selection::All => {
            let matched = plan.packs.iter().map(|p| (p.abc, p.script, p.pack)).collect();
            return (matched, Vec::new());
        }
        Selection::Only(_) => {}
    }
    // The current input's ABC ordinals, by parsed index, and the plan's pack coordinates with
    // their own (current-pass) ids. Every pack of the input is in the plan (path-unproven
    // packs included), so a selector id naming one still matches and executes.
    let mut ordinals: Vec<u32> = Vec::new();
    let mut positions: HashMap<(u32, usize, usize), (PackId, usize)> = HashMap::with_capacity(plan.packs.len());
    let mut script_counts: HashMap<usize, HashMap<usize, usize>> = HashMap::new();
    for p in &plan.packs {
        if ordinals.len() <= p.abc {
            ordinals.resize(p.abc + 1, u32::MAX);
        }
        if ordinals[p.abc] == u32::MAX {
            ordinals[p.abc] = p.abc_ordinal;
        }
        positions.insert((p.abc_ordinal, p.script, p.pack), (p.id, p.abc));
        *script_counts.entry(p.abc).or_default().entry(p.script).or_insert(0) += 1;
    }
    let mut matched = BTreeSet::new();
    let mut diags = Vec::new();
    match selection {
        Selection::All => matched.extend(plan.packs.iter().map(|p| (p.abc, p.script, p.pack))),
        Selection::None => {}
        Selection::Only(ids) => {
            for id in ids {
                if id.input() != input_id {
                    diags.push(unmatched(input_id, id, "the id names another input".into()));
                    continue;
                }
                let Some((plan_id, abc)) = positions.get(&(id.abc_ordinal(), id.script(), id.pack())) else {
                    let reason = match ordinals.iter().position(|&o| o == id.abc_ordinal()) {
                        None => format!("no ABC tag with ordinal {} has packs in this input", id.abc_ordinal()),
                        Some(abc) => match script_counts.get(&abc).and_then(|s| s.get(&id.script())) {
                            None => format!("script {} of ABC tag {} is out of range ({} scripts have packs)", id.script(), id.abc_ordinal(), script_counts.get(&abc).map(|s| s.len()).unwrap_or(0)),
                            Some(packs) => format!("pack {} of script {} is out of range ({} packs)", id.pack(), id.script(), packs),
                        },
                    };
                    diags.push(unmatched(input_id, id, reason));
                    continue;
                };
                // The token-free Eq would match an id re-stamped by another pass; the plan
                // only ever matches the current pass's own ids.
                if id.pass() != plan_id.pass() {
                    diags.push(unmatched(input_id, id, "the id was stamped by another inspection pass".into()));
                    continue;
                }
                matched.insert((*abc, id.script(), id.pack()));
            }
        }
    }
    (matched, diags)
}

fn unmatched(input_id: InputId, id: &PackId, reason: String) -> DiagnosticT {
    DiagnosticT::new(
        Stage::Pack,
        DiagnosticKind::InvalidSelection,
        Location::pack(input_id, Vec::new(), id.abc_ordinal(), id.script(), id.pack()),
        format!("selection id (input {}, ABC {}, script {}, pack {}) matched no pack: {reason}", id.input().0, id.abc_ordinal(), id.script(), id.pack()),
    )
}

/// The panic payload of a failed plan phase, as text for the input-level diagnostic.
pub(crate) fn plan_panic_message(payload: &(dyn std::any::Any + Send)) -> String {
    let text = payload.downcast_ref::<String>().map(String::as_str)
        .or_else(|| payload.downcast_ref::<&str>().copied())
        .unwrap_or("<non-string panic payload>");
    format!("the plan phase panicked: {text}; the report is partial")
}

/// Synthesizes the AST coverage of one executed pack from its pass evidence: failed body or
/// closure records, degradation events and printing panics make it `Partial`; a clean dry run
/// is `Complete`. The callback ran, so the AST was available.
pub(crate) fn ast_coverage(ast: &PackAst<'_>) -> Coverage {
    // Degraded evidence: recoveries, fallbacks, failed conversions (bodies and closures),
    // printing panics. A failed conversion means no AST for that method, so the pack's
    // coverage is Partial even though the pass itself completed.
    let degraded = !ast.events().is_empty()
        || !ast.print_panics().is_empty()
        || ast.bodies().iter().any(|b| b.result.as_ref().is_some_and(|r| r.is_err()))
        || ast.closures().iter().any(|c| c.result.is_err());
    if degraded {
        return Coverage::Partial;
    }
    // An empty conversion record with a trustworthy absence decision is a legitimately
    // available empty AST (nothing in this pack converts — e.g. no bodies at all): Complete.
    // Without trust, absence in the evidence is not evidence — an unchecked missing body
    // never reads Complete — so the pack's coverage stays Unknown.
    if !ast.absence_trustworthy() {
        return if ast.conversion_counts().conversions() == 0 { Coverage::Unknown } else { Coverage::Partial };
    }
    Coverage::Complete
}

/// Maps one pass's structured AST evidence into typed report diagnostics, pinned to the
/// pack's raw coordinates. Shared by the serial and the shard path, so both report the same
/// findings in the same shapes: failed conversions (timeout and non-timeout as distinct
/// kinds), CFG fallbacks (no usable AST), decoder recoveries (degraded), printing panics and
/// ownership ambiguities, using evidence from the conversion and dry print. The kind mapping
/// is one-to-one with the evidence's own [`crate::abc::decomp::inspection::DiagnosticKind`]:
/// callers read the kind, never the message.
pub(crate) fn ast_diagnostics(input_id: InputId, p: &SerialPack, ast: &PackAst<'_>, diags: &mut Vec<DiagnosticT>) {
    for d in ast.diagnostics() {
        let (kind, phase, message) = ast_diag_of(&d);
        diags.push(
            DiagnosticT::new(
                Stage::Body,
                kind,
                Location::body(input_id, p.tag_path.clone(), p.abc_ordinal, d.method, None, None),
                message,
            )
            .with_phase(phase),
        );
    }
}

/// The report kind, phase and human message for one evidence finding. Pure: the kind and the
/// phase are decided by the evidence's kind alone, never by parsing any text.
fn ast_diag_of(d: &crate::abc::decomp::inspection::InspectionDiagnostic) -> (DiagnosticKind, DiagnosticPhase, String) {
    use crate::abc::decomp::inspection::DiagnosticKind as Src;
    match d.kind {
        Src::ConversionFailed { timeout: true } => (DiagnosticKind::Timeout, DiagnosticPhase::Convert, format!("method {}: conversion timed out", d.method)),
        Src::ConversionFailed { timeout: false } => (DiagnosticKind::ConversionFailed, DiagnosticPhase::Convert, format!("method {}: conversion failed", d.method)),
        Src::CfgFallbackEmpty => (DiagnosticKind::CfgFallbackEmpty, DiagnosticPhase::Convert, format!("method {}: both graph passes failed; the converted body is empty", d.method)),
        Src::DecoderRecovered => (DiagnosticKind::DecoderRecovered, DiagnosticPhase::Convert, format!("method {}: converted from raw code after decoder recovery", d.method)),
        Src::PrintPanic => (DiagnosticKind::PrintPanic, DiagnosticPhase::Finalize, format!("method {}: rendering panicked; an error comment replaced the body", d.method)),
        Src::AmbiguousOwnership => (DiagnosticKind::AmbiguousOwnership, DiagnosticPhase::Finalize, format!("method {}: converted under more than one owner; the method-keyed view keeps only the last", d.method)),
    }
}

/// Whether one pass's AST is usable enough to hand to the inspect callback: any usable
/// instance does it — a fully converted one, or a degraded one (decoder recovery, print
/// panic) that still carries a real tree. A CFG-fallback instance converted to an empty list
/// is not a usable tree and never counts, so a pack whose every conversion fell back is
/// refused. A healthy empty AST — a trustworthy absence decision with no failures at all
/// (nothing in this pack converts) — is usable too. Everything else (every conversion failed
/// or fell back, or untrusted absence with nothing usable) is not, and the pack reports the
/// evidence's own coverage instead. Shared by the serial and the shard path, so both agree on
/// what a callback may see.
pub(crate) fn ast_usable(ast: &PackAst<'_>, absence_trust: bool) -> bool {
    use crate::abc::decomp::inspection::{BodyState, ClosureState};
    let any_usable = ast.body_states().any(|(_, state)| matches!(state, BodyState::Ok | BodyState::DecoderRecovered | BodyState::PrintPanic))
        || ast.closure_states().any(|(_, state)| matches!(state, ClosureState::Ok | ClosureState::DecoderRecovered | ClosureState::PrintPanic));
    if any_usable {
        return true;
    }
    let any_converted = !ast.bodies().is_empty() || !ast.closures().is_empty() || !ast.print_panics().is_empty();
    if any_converted {
        return false;
    }
    // No conversion at all: usable only when the absence decision is trustworthy.
    absence_trust
}

/// Builds the [`PackView`] the callback receives for one planned pack: the id, the ABC's
/// identity, the parsed ABC, the pack record, and the planned path. Built only when the pack
/// is selected and its dry run produced an AST, so the view's pack/path clones happen only
/// for a real callback.
pub(crate) fn pack_view_of<'a>(input_id: InputId, p: &SerialPack, abc: &'a Abc, pack: &Pack) -> PackView<'a> {
    let abc_id = AbcId { input: input_id, tag_path: p.tag_path.clone(), ordinal: p.abc_ordinal };
    PackView::new(p.id, abc_id, abc, pack, p.path.as_deref())
}

/// Executes a planned, matched selection serially: the selected packs' AST visits in serial
/// export order, with panic isolation and — for ABCs the proof does not clear — the serial
/// fallback's state-advancing walk of the unselected packs. `abcs` is the inventory's own
/// parse; nothing is decoded again, and the pack views are rebuilt over it.
pub(crate) fn execute_serial<R: Send>(
    swf: &crate::Swf,
    abcs: Vec<(Vec<usize>, Abc)>,
    plan: &mut SerialPlan,
    index: &Arc<crate::abc::decomp::index::AbcIndex>,
    matched: &BTreeSet<(usize, usize, usize)>,
    deobfuscate: bool,
    abc_trust: &[bool],
    ctx_seeds: &mut [Option<AbcCtxSeed>],
    inspect: &(impl for<'a> Fn(PackView<'a>, PackAst<'a>) -> R + Sync),
    input_id: InputId,
) -> SerialOutcome<R> {
    let mut outcome = SerialOutcome::default();
    if matched.is_empty() || plan.packs.is_empty() {
        return outcome;
    }
    // The execution's context pieces, exactly as the serial export builds them. `embeds`
    // needs only the SWF's names and characters, never the ABC cache.
    let embeds = Exporter::new(swf).as3_embeds(false);
    let swf_ctx = SwfContext::of(swf);
    let cfg = Config { file_writer: true, deobfuscate, ..Default::default() };
    // The plan's packs are grouped per parsed ABC in ordinal order; find each parsed ABC's
    // group by its tag path, so ABCs without packs stay aligned. The groups borrow the plan
    // mutably: the fallback's replay refines path-unproven packs in place.
    let mut groups: Vec<(u32, bool, Vec<&mut SerialPack>)> = Vec::new();
    for p in plan.packs.iter_mut() {
        match groups.last_mut() {
            Some((o, _, g)) if *o == p.abc_ordinal => g.push(p),
            _ => groups.push((p.abc_ordinal, plan.skippable[groups.len()], vec![p])),
        }
    }
    let groups_by_tag: HashMap<Vec<usize>, usize> = groups.iter().enumerate().map(|(gi, (_, _, g))| (g[0].tag_path.clone(), gi)).collect();
    let selected = |p: &SerialPack| matched.contains(&(p.abc, p.script, p.pack));
    // One global case-fold dedupe set across every ABC's replay, exactly as the serial
    // export's single pass holds. `prefix_known` says whether every path-relevant pack
    // printed before the current group had exact, dedupe-registered paths: a skipped
    // unproven predecessor (or a truncated replay, or a state loss) clears it, and paths
    // after that stay `None` — never overwritten by a guess.
    let mut used: HashSet<String> = HashSet::new();
    let mut prefix_known = true;
    for (ai, (tag_path, abc)) in abcs.iter().enumerate() {
        let Some(gi) = groups_by_tag.get(tag_path) else { continue };
        let (ordinal, skippable, group) = &mut groups[*gi];
        if plan.first_blocked_abc.is_some_and(|blocked| blocked < *ordinal) {
            prefix_known = false;
        }
        if group.is_empty() {
            continue;
        }
        if *skippable && !group.iter().any(|p| selected(p)) && (!prefix_known || group.iter().all(|p| p.path.is_some())) {
            if prefix_known {
                for p in group.iter() {
                    if let Some(path) = &p.path {
                        used.insert(super::fold_case(path));
                    }
                }
            }
            continue;
        }
        let seed = ctx_seeds.get_mut(ai).and_then(Option::take);
        let mut pool_lost = false;
        with_big_stack(|| {
            let mut ctx = match seed {
                Some((custom_ns, display_ns)) => {
                    let display_ns = display_ns.unwrap_or_else(|| crate::abc::usages::colliding_multinames(abc));
                    Ctx::with_parts(abc, cfg.clone(), custom_ns, display_ns, Some(index.clone()))
                }
                None => Ctx::new(abc, cfg.clone()).with_index(index.clone()),
            };
            ctx.swf_version = swf_ctx.version;
            ctx.doc = swf_ctx.doc.clone();
            ctx.embeds = embeds.clone();
            ctx.fla = false;
            if *skippable {
                let names = ctx.names();
                for p in group.iter_mut() {
                    if prefix_known {
                        if let Some(path) = &p.path {
                            used.insert(super::fold_case(path));
                        } else {
                            let (rel, _) = super::pack_rel_path(abc, p.script, &p.traits, &names, &ctx.ids, ".as", false);
                            p.path = Some(super::unique_pack_path(rel, ".as", &mut used));
                        }
                    }
                    if selected(p) {
                        let pack = Pack { script: p.script, traits: p.traits.clone(), is_simple: p.is_simple };
                        visit_selected(&ctx, abc, &pack, p, inspect, &mut outcome, input_id, false, abc_trust.get(p.abc).copied().unwrap_or(false));
                    }
                }
                return;
            }

            let Some(last_selected) = group.iter().rposition(|p| selected(p)) else {
                prefix_known = false;
                return;
            };
            let names = ctx.names();
            let mut cursor = 0;
            'walk: for script_i in 0..abc.scripts.len() {
                for (pi, pack) in script::packs(&ctx, script_i).into_iter().enumerate() {
                    let Some(p) = group.get_mut(cursor) else { break 'walk };
                    if (p.script, p.pack) != (script_i, pi) || pool_lost {
                        break 'walk;
                    }
                    // Computing the path can also advance this ABC's identifier pool.
                    let (rel, _) = super::pack_rel_path(abc, script_i, &pack.traits, &names, &ctx.ids, ".as", false);
                    if prefix_known {
                        p.path = Some(super::unique_pack_path(rel, ".as", &mut used));
                    }
                    pool_lost = if selected(p) {
                        visit_selected(&ctx, abc, &pack, p, inspect, &mut outcome, input_id, true, abc_trust.get(p.abc).copied().unwrap_or(false))
                    } else {
                        advance(&ctx, &pack, &mut outcome)
                    };
                    cursor += 1;
                    if cursor > last_selected {
                        break 'walk;
                    }
                }
            }
            if cursor < group.len() {
                prefix_known = false;
            }
            for p in group.iter().skip(cursor).take((last_selected + 1).saturating_sub(cursor)) {
                if selected(p) {
                    outcome.unknown.push(p.order);
                    outcome.diags.push(unknown_diag(input_id, p));
                }
            }
        });
    }
    outcome
}

fn unknown_diag(input_id: InputId, p: &SerialPack) -> DiagnosticT {
    DiagnosticT::new(
        Stage::Pack,
        DiagnosticKind::Other,
        Location::pack(input_id, p.tag_path.clone(), p.abc_ordinal, p.script, p.pack),
        format!("selected pack `{}` was skipped: an earlier conversion in the same ABC lost the shared identifier state", p.path.as_deref().unwrap_or("<unknown>")),
    )
}

/// One failed pack's diagnostic; conversion and visitor panics are diagnosed separately.
pub(crate) fn failed_diag(input_id: InputId, tag_path: &[usize], abc_ordinal: u32, script: usize, pack: usize, path: &str, kind: PackExecKind) -> DiagnosticT {
    let (kind_kind, message) = match kind {
        PackExecKind::ConversionFailed => (DiagnosticKind::ConversionPanic, format!("{path}: decompilation error")),
        PackExecKind::VisitorFailed => (DiagnosticKind::VisitorPanic, format!("{path}: the AST visitor panicked")),
    };
    DiagnosticT::new(Stage::Pack, kind_kind, Location::pack(input_id, tag_path.to_vec(), abc_ordinal, script, pack), message)
}

/// Visits one selected pack. `tracked` marks a fallback ABC: a conversion panic there also
/// loses the shared state, which the caller reads from the returned flag. The callback runs
/// only when the dry run produced an AST; its coverage is synthesized from the evidence.
#[allow(clippy::too_many_arguments)]
fn visit_selected<R: Send>(
    ctx: &Ctx<'_>,
    abc: &Abc,
    pack: &Pack,
    p: &SerialPack,
    inspect: &(impl for<'a> Fn(PackView<'a>, PackAst<'a>) -> R + Sync),
    outcome: &mut SerialOutcome<R>,
    input_id: InputId,
    tracked: bool,
    absence_trust: bool,
) -> bool {
    let mut result: Option<Result<Option<(AstVisit<R>, Coverage)>, (PackExecKind, Coverage)>> = None;
    let seen = catch_unwind(AssertUnwindSafe(|| {
        script::inspect_pack_with(ctx, pack, absence_trust, |ast| {
            outcome.counts.add(ast.conversion_counts());
            let cov = ast_coverage(&ast);
            // The callback runs only for a usable AST: a healthy empty one (trustworthy
            // absence, no failures) is available; one whose every conversion failed or whose
            // evidence is untrustworthy with nothing usable is not — the pack is Failed with
            // the evidence's coverage, never a silent empty visit.
            ast_diagnostics(input_id, p, &ast, &mut outcome.diags);
            if !ast_usable(&ast, absence_trust) {
                // The pass completed but produced nothing usable: a distinct kind from a
                // conversion panic, with the evidence's own coverage.
                result = Some(Err((PackExecKind::ConversionFailed, cov)));
                outcome.diags.push(DiagnosticT::new(
                    Stage::Pack,
                    DiagnosticKind::AstUnavailable,
                    Location::pack(input_id, p.tag_path.clone(), p.abc_ordinal, p.script, p.pack),
                    format!("{}: the pass produced no usable AST", p.path.as_deref().unwrap_or("<unknown>")),
                )
                .with_phase(DiagnosticPhase::Convert));
                return;
            }
            // The callback runs after the conversion and the null-writer dry print; a panic
            // in it cannot corrupt the shared state, so it loses only this pack.
            let seen = catch_unwind(AssertUnwindSafe(|| {
                let view = pack_view_of(input_id, p, abc, pack);
                inspect(view, ast)
            }));
            match seen {
                Ok(value) => result = Some(Ok(Some((AstVisit { path: p.path.clone().unwrap_or_default(), value }, cov)))),
                // The visitor panicked; the AST itself was available, so the computed
                // coverage rides in the same (kind, Coverage) shape the report reads.
                Err(_) => {
                    result = Some(Err((PackExecKind::VisitorFailed, cov)));
                    outcome.diags.push(failed_diag(input_id, &p.tag_path, p.abc_ordinal, p.script, p.pack, p.path.as_deref().unwrap_or("<unknown>"), PackExecKind::VisitorFailed).with_phase(DiagnosticPhase::Inspect));
                }
            }
        })
    }));
    match seen {
        Ok(()) => match result.take().expect("the callback always sets the result") {
            Ok(Some((visit, cov))) => {
                outcome.visits.push((p.order, visit));
                outcome.visit_coverage.push((p.order, cov));
                false
            }
            // The callback's inner catch reported the panic but left no result (defensive;
            // the callback contract always sets one): the pack fails as a visitor panic.
            Ok(None) => {
                outcome.failed.push((p.order, PackExecKind::VisitorFailed));
                outcome.failed_coverage.push((p.order, Coverage::Unknown));
                false
            }
            // No usable AST, or the visitor panicked: both keep the computed coverage.
            Err((kind, cov)) => {
                outcome.failed.push((p.order, kind));
                outcome.failed_coverage.push((p.order, cov));
                false
            }
        },
        // The conversion panicked before any AST existed: the callback never ran, and no
        // evidence was reported for this pack.
        Err(_) => {
            outcome.counts.unmeasured_packs += 1;
            outcome.failed.push((p.order, PackExecKind::ConversionFailed));
            outcome.failed_coverage.push((p.order, Coverage::Partial));
            outcome.diags.push(failed_diag(input_id, &p.tag_path, p.abc_ordinal, p.script, p.pack, p.path.as_deref().unwrap_or("<unknown>"), PackExecKind::ConversionFailed).with_phase(DiagnosticPhase::Convert));
            tracked
        }
    }
}

/// Advances the shared identifier state with one unselected pack's null render. Returns
/// whether the conversion panicked, losing the state for the rest of the ABC.
fn advance<R>(ctx: &Ctx<'_>, pack: &Pack, outcome: &mut SerialOutcome<R>) -> bool {
    let seen = catch_unwind(AssertUnwindSafe(|| {
        script::inspect_pack_with(ctx, pack, false, |ast| outcome.counts.add(ast.conversion_counts()));
    }));
    match seen {
        Ok(()) => false,
        Err(_) => {
            outcome.counts.unmeasured_packs += 1;
            true
        }
    }
}

/// Assembles the report of one inspected input: the raw shell's manifest and inventory
/// diagnostics, the driver's statuses and payload values in serial order, the two coverages
/// and the typed work counters. Takes `visits` by value and moves the payload values out of
/// it; no value is cloned through the assembly. `paths` is the plan's established paths in
/// shell order — `None` where the plan could not trust one. `run_ok` is false when the
/// input's run aborted: packs the plan selected but that never reported then stay `Pending`
/// instead of reading as deliberately skipped, and the input's AST coverage is `Unknown`.
pub(crate) fn finalize_report<R>(
    shell: InputReport<()>,
    paths: Vec<Option<String>>,
    mut visits: Vec<(usize, AstVisit<R>)>,
    visit_coverage: &[(usize, Coverage)],
    failed: &[(usize, PackExecKind)],
    failed_coverage: &[(usize, Coverage)],
    unknown: &[usize],
    matched_orders: &BTreeSet<usize>,
    run_ok: bool,
    selection_incomplete: bool,
    stats: Option<InspectionStats>,
    diags: Vec<DiagnosticT>,
) -> InputReport<R> {
    // The outcome tables are keyed by pack order (the manifest pack index); one pass over
    // each turns them into order-indexed slots, so the pack loop below is a direct lookup —
    // no by-path matching and no rescans, whatever the pack's path provenance.
    let mut value_slots: Vec<Option<R>> = (0..shell.packs.len()).map(|_| None).collect();
    let mut value_seen: Vec<bool> = vec![false; shell.packs.len()];
    for (order, visit) in visits.drain(..) {
        if order < value_slots.len() && !value_seen[order] {
            value_seen[order] = true;
            value_slots[order] = Some(visit.value);
        }
    }
    let cov_slots = |table: &[(usize, Coverage)], default: Coverage| -> Vec<Coverage> {
        let mut slots = vec![default; shell.packs.len()];
        for (order, cov) in table {
            if *order < slots.len() {
                slots[*order] = *cov;
            }
        }
        slots
    };
    let visit_cov = cov_slots(visit_coverage, Coverage::Complete);
    let failed_cov = cov_slots(failed_coverage, Coverage::Partial);
    let failed_kind: Vec<Option<PackExecKind>> = {
        let mut slots: Vec<Option<PackExecKind>> = vec![None; shell.packs.len()];
        for (order, kind) in failed {
            if *order < slots.len() && slots[*order].is_none() {
                slots[*order] = Some(*kind);
            }
        }
        slots
    };
    let unknown_slot = |order: usize| unknown.binary_search(&order).is_ok();
    // No valid plan (a panicking selector or planning): undecided, not deliberately
    // skipped — every pack of the manifest stays Pending/Unknown, whatever its selection.
    let undecided = !run_ok && matched_orders.is_empty();
    // The manifest drives the loop: an empty `paths` (no valid plan) keeps every pack
    // listed with `path: None` instead of dropping the whole manifest via a zip.
    let mut path_iter = paths.into_iter();
    let mut diagnostics = shell.diagnostics;
    diagnostics.extend(diags);
    let packs: Vec<PackReport<R>> = shell
        .packs
        .into_iter()
        .enumerate()
        .map(|(order, rp)| {
            let path = path_iter.next().flatten();
            let (status, ast_coverage, value) = match failed_kind[order] {
                Some(_) => (PackStatus::Failed, failed_cov[order], None),
                None if undecided || unknown_slot(order) => (PackStatus::Pending, Coverage::Unknown, None),
                None if value_seen[order] => (PackStatus::Done, visit_cov[order], value_slots[order].take()),
                None if run_ok => (PackStatus::Skipped, Coverage::NotRequested, None),
                // The run aborted: an unrecorded selected pack never finished, and an
                // unrecorded unselected one was never reached.
                None if matched_orders.contains(&order) => (PackStatus::Pending, Coverage::Unknown, None),
                None => (PackStatus::Skipped, Coverage::NotRequested, None),
            };
            if path.is_none() && matched_orders.contains(&order) && !undecided {
                let abc = shell.abcs.get(rp.id.abc_ordinal() as usize);
                let tag_path = abc.map_or_else(Vec::new, |abc| abc.abc.tag_path.clone());
                diagnostics.push(DiagnosticT::new(
                    Stage::Pack,
                    DiagnosticKind::PlanPreparation,
                    Location::pack(shell.identity.id, tag_path, rp.id.abc_ordinal(), rp.id.script(), rp.id.pack()),
                    "the final path depends on unobserved predecessor paths",
                ).with_phase(DiagnosticPhase::Plan));
            }
            PackReport { id: rp.id, path, status, ast_coverage, value }
        })
        .collect();
    diagnostics.sort();
    let ast_coverage = if undecided {
        // No valid plan: the AST pass never ran to a decision, even on a zero-pack input.
        Coverage::Unknown
    } else if run_ok || !packs.iter().any(|p| p.status == PackStatus::Pending) {
        Coverage::fold(packs.iter().map(|p| &p.ast_coverage))
    } else {
        Coverage::Unknown
    };
    let ast_coverage = if selection_incomplete {
        match ast_coverage {
            Coverage::Complete => Coverage::Partial,
            Coverage::NotRequested => Coverage::Unknown,
            coverage => coverage,
        }
    } else {
        ast_coverage
    };
    InputReport {
        identity: shell.identity,
        abcs: shell.abcs,
        ast_coverage,
        inventory_coverage: shell.inventory_coverage,
        stats,
        diagnostics,
        packs,
    }
}

impl Exporter<'_> {
    /// AS3-only, plan-driven AST inspection of this exporter's SWF.
    ///
    /// The two phases of [`batch_inspect_as3`], on one already-held SWF. The driver builds
    /// the raw inventory ([`InputView`]) — the one ABC decode with its evidence — plans once
    /// against it (paths attached to the records, safety proof per ABC), hands the view to
    /// `plan` exactly once, then executes the selected packs' post-dry-run AST visits in
    /// serial export order and returns the input's report.
    ///
    /// `plan(&InputView) -> Selection` chooses the scope. [`Selection::All`] requests every
    /// pack, [`Selection::None`] skips conversion, and [`Selection::only`] uses opaque
    /// [`PackId`]s from the current input and pass. A mismatched ID yields
    /// [`DiagnosticKind::InvalidSelection`]. Duplicate matching IDs select a pack once.
    /// Save raw coordinates if a later pass must select the same locations.
    ///
    /// `inspect(view, ast)` borrows the pack and its usable AST evidence during a synchronous
    /// callback after the dry run. The callback returns owned data that can outlive the SWF.
    /// A visitor panic affects that pack. A conversion panic during serial replay may also
    /// lose the ABC's shared naming state. The report marks its remaining selected packs
    /// as [`PackStatus::Pending`] with [`Coverage::Unknown`]. An ABC requiring serial
    /// replay may need conversion and null rendering of unselected packs before a selected
    /// pack. Only selected packs can reach the callback.
    ///
    /// The report carries discovery evidence even when the AST pass cannot complete.
    ///
    /// Nothing is written to disk and no AS1/2 script is visited. The executed ABCs are the
    /// inventory's own parse; the exporter's own AS3 cache is not built and not consulted.
    /// The report carries the typed work counters ([`InputReport::stats`]) and the two
    /// independent coverages.
    pub fn inspect_as3<R, P, I>(&self, plan: P, inspect: I) -> InputReport<R>
    where
        P: Fn(&InputView<'_>) -> Selection + Sync,
        I: for<'a> Fn(PackView<'a>, PackAst<'a>) -> R + Sync,
        R: Send,
    {
        self.inspect_as3_inventory(InputView::build("", self.swf()), plan, inspect)
    }

    /// The diff has already inventoried the input to compare raw packs before conversion.
    pub(crate) fn inspect_as3_inventory<R, P, I>(&self, mut inv: InputView<'_>, plan: P, inspect: I) -> InputReport<R>
    where
        P: Fn(&InputView<'_>) -> Selection + Sync,
        I: for<'a> Fn(PackView<'a>, PackAst<'a>) -> R + Sync,
        R: Send,
    {
        debug_assert!(std::ptr::eq(inv.swf(), self.swf()));
        // Phase 1: path/proof planning and selection on the already-decoded inventory.
        let abc_parses = inv.abcs().filter(|v| v.raw_abc().is_some()).count();
        let rounds = Rounds { input_reads: 0, swf_parses: 0, abc_parses: abc_parses as u64 };
        let input_id = inv.identity().id;
        let deobf = self.deobfuscate.get();
        let mut diags: Vec<DiagnosticT> = Vec::new();
        // Planning runs first — one ordered SerialPack per manifest pack, paths proven or
        // `None`, zero conversion — so the finalized view is handed to the caller's selector
        // exactly once, afterwards. A panic in the planning is contained and leaves a partial
        // report with the raw manifest intact.
        let planned = catch_unwind(AssertUnwindSafe(|| {
            let (serial, index, ctx_seeds, prep_msgs) = plan_serial(&mut inv, deobf);
            let shell = report::raw::input_report(&inv);
            (serial, index, ctx_seeds, shell, prep_msgs)
        }));
        let (mut serial, index, mut ctx_seeds, shell, prep_msgs) = match planned {
            Ok(ok) => ok,
            Err(payload) => {
                // The raw manifest is still intact: keep it and mark the input partial.
                let shell = report::raw::input_report(&inv);
                let input_id = shell.identity.id;
                diags.push(DiagnosticT::new(Stage::Input, DiagnosticKind::PlanPanicked, Location::input(input_id), plan_panic_message(&payload)).with_phase(DiagnosticPhase::Plan));
                return finalize_report(shell, Vec::new(), Vec::new(), &[], &[], &[], &[], &BTreeSet::new(), false, false, Some(InspectionStats { rounds, conversions: ObservedCounts::default() }), diags);
            }
        };
        // The selector sees the finalized view (paths attached, proof run), exactly once. A
        // panicking selector is undecided: nothing executes, every pack stays Pending, the
        // parse rounds stay, and one typed diagnostic records the panic.
        let selection = match catch_unwind(AssertUnwindSafe(|| plan(&inv))) {
            Ok(sel) => sel,
            Err(payload) => {
                diags.push(DiagnosticT::new(Stage::Input, DiagnosticKind::PlanPanicked, Location::input(input_id), plan_panic_message(&payload)).with_phase(DiagnosticPhase::Plan));
                let stats = InspectionStats { rounds, conversions: ObservedCounts::default() };
                return finalize_report(shell, Vec::new(), Vec::new(), &[], &[], &[], &[], &BTreeSet::new(), false, false, Some(stats), diags);
            }
        };
        let run_ok = serial.packs.len() == shell.packs.len();
        let (matched, matched_diags) = match_plan(&serial, input_id, &selection);
        let selection_incomplete = !matched_diags.is_empty()
            || (matches!(selection, Selection::All) && shell.inventory_coverage != Coverage::Complete);
        diags.extend(matched_diags.into_iter().map(|d| d.with_phase(DiagnosticPhase::Plan)));
        // Preparation failures (an index-build panic on a malformed ABC) surface as the
        // input's typed diagnostics; the shell's manifest stays complete.
        for msg in prep_msgs {
            diags.push(DiagnosticT::new(Stage::Input, DiagnosticKind::PlanPreparation, Location::input(input_id), msg).with_phase(DiagnosticPhase::Plan));
        }
        // Phase 2: the inventory's own parse serves the decompiler unchanged; the pack views
        // are rebuilt over it. The absence-trust decision is read from the inventory's
        // per-tag evidence before the parsed ABCs move out.
        // The trust table indexes parsed ABCs only (the same numbering the execution's
        // `abcs` uses), so a tag whose payload did not parse is skipped, not trusted.
        let abc_trust: Vec<bool> = inv.abcs().filter(|v| v.abc().is_some()).map(|v| v.absence_trustworthy()).collect();
        let (abcs, _) = inv.into_parsed_abc_tags();
        let mut outcome = if matched.is_empty() {
            SerialOutcome::default()
        } else {
            execute_serial(self.swf(), abcs, &mut serial, &index, &matched, deobf, &abc_trust, &mut ctx_seeds, &inspect, input_id)
        };
        // The executions' own diagnostics (conversion/visitor panics, state losses) join the
        // selection's.
        diags.append(&mut outcome.diags);
        let stats = InspectionStats { rounds, conversions: outcome.counts };
        let matched_orders: BTreeSet<usize> = serial.packs.iter().filter(|p| matched.contains(&(p.abc, p.script, p.pack))).map(|p| p.order).collect();
        finalize_report(shell, serial.paths(), outcome.visits, &outcome.visit_coverage, &outcome.failed, &outcome.failed_coverage, &outcome.unknown, &matched_orders, run_ok, selection_incomplete, Some(stats), diags)
    }

    /// Diff-targeted AS3 inspection: skips `pack_rel_path`/`unique_pack_path`/`pack_weight` and
    /// `colliding_multinames` for unselected ABCs, borrows `&Abc` without cloning, and shards
    /// `abc_shard_safe` packs in parallel via `rayon` when `parallel` is `true`.
    pub(crate) fn inspect_as3_diff<R, I>(
        &self,
        inv: &InputView<'_>,
        selected: &BTreeSet<PackId>,
        parallel: bool,
        inspect: I,
    ) -> (Vec<(PackId, R)>, Vec<DiagnosticT>)
    where
        I: for<'a> Fn(PackView<'a>, PackAst<'a>) -> R + Sync,
        R: Send,
    {
        debug_assert!(std::ptr::eq(inv.swf(), self.swf()));
        let mut diags = inv.diagnostics().to_vec();
        if selected.is_empty() {
            return (Vec::new(), diags);
        }
        let input_id = inv.identity().id;
        let deobf = self.deobfuscate.get();

        // Build type index across all non-blocked parsed ABCs without cloning any `Abc`.
        let abcs: Vec<&Abc> = inv
            .abcs()
            .filter(|v| !v.enumeration_blocked())
            .filter_map(|v| v.abc())
            .collect();
        let index = match catch_unwind(AssertUnwindSafe(|| crate::abc::decomp::index_for(&abcs))) {
            Ok(index) => index,
            Err(payload) => {
                diags.push(
                    DiagnosticT::new(
                        Stage::Input,
                        DiagnosticKind::PlanPreparation,
                        Location::input(input_id),
                        plan_panic_message(payload.as_ref()),
                    )
                    .with_phase(DiagnosticPhase::Plan),
                );
                return (Vec::new(), diags);
            }
        };

        let first_blocked_abc = inv
            .abcs()
            .find(|v| v.enumeration_blocked())
            .map(|v| v.id().ordinal);
        let embeds = Arc::new(Exporter::new(self.swf()).as3_embeds(false));
        let swf_ctx = SwfContext::of(self.swf());
        let cfg = Config { file_writer: true, deobfuscate: deobf, ..Default::default() };

        // Group selected packs by ABC ordinal.
        let mut selected_by_abc: HashMap<u32, Vec<PackView<'_>>> = HashMap::new();
        for pv in inv.packs() {
            if selected.contains(&pv.id()) {
                selected_by_abc.entry(pv.abc_id().ordinal).or_default().push(pv);
            }
        }
        let mut ordinals: Vec<u32> = selected_by_abc.keys().copied().collect();
        ordinals.sort_unstable();

        struct SafeTask<'a> {
            pv: PackView<'a>,
            custom_ns: Arc<HashMap<String, crate::abc::decomp::names::Dotted>>,
            display_ns: Arc<HashSet<usize>>,
            absence_trust: bool,
        }

        let mut safe_tasks: Vec<SafeTask<'_>> = Vec::new();
        let mut unsafe_abcs: Vec<u32> = Vec::new();

        for ord in ordinals {
            let Some(abc_view) = inv.abc_view(ord) else { continue };
            let Some(abc) = abc_view.abc() else { continue };
            let custom_ns = index.custom_namespaces(abc);
            let safe = abc_shard_safe(abc, &custom_ns);
            if safe && first_blocked_abc.is_none_or(|b| b >= ord) {
                let custom_ns = Arc::new(custom_ns);
                let display_ns = Arc::new(crate::abc::usages::colliding_multinames(abc));
                let absence_trust = abc_view.absence_trustworthy();
                for pv in selected_by_abc.remove(&ord).unwrap_or_default() {
                    safe_tasks.push(SafeTask {
                        pv,
                        custom_ns: Arc::clone(&custom_ns),
                        display_ns: Arc::clone(&display_ns),
                        absence_trust,
                    });
                }
            } else {
                unsafe_abcs.push(ord);
            }
        }

        let run_safe = |task: SafeTask<'_>| -> (Option<(PackId, R)>, Vec<DiagnosticT>) {
            let pv = task.pv;
            let abc = pv.abc();
            let abc_id = pv.abc_id();
            let id = pv.id();
            let mut local_diags = Vec::new();
            let mut visited: Option<R> = None;
            let seen = with_big_stack(|| {
                catch_unwind(AssertUnwindSafe(|| {
                    let mut ctx = Ctx::with_parts(
                        abc,
                        cfg.clone(),
                        (*task.custom_ns).clone(),
                        (*task.display_ns).clone(),
                        Some(index.clone()),
                    );
                    ctx.swf_version = swf_ctx.version;
                    ctx.doc = swf_ctx.doc.clone();
                    ctx.embeds = (*embeds).clone();
                    ctx.fla = false;
                    script::inspect_pack_with(&ctx, pv.pack(), task.absence_trust, |ast| {
                        for d in ast.diagnostics() {
                            let (kind, phase, message) = ast_diag_of(&d);
                            local_diags.push(
                                DiagnosticT::new(
                                    Stage::Body,
                                    kind,
                                    Location::body(input_id, abc_id.tag_path.clone(), abc_id.ordinal, d.method, None, None),
                                    message,
                                )
                                .with_phase(phase),
                            );
                        }
                        if !ast_usable(&ast, task.absence_trust) {
                            local_diags.push(
                                DiagnosticT::new(
                                    Stage::Pack,
                                    DiagnosticKind::AstUnavailable,
                                    Location::pack(input_id, abc_id.tag_path.clone(), abc_id.ordinal, pv.pack().script, id.pack()),
                                    "<unknown>: the pass produced no usable AST",
                                )
                                .with_phase(DiagnosticPhase::Convert),
                            );
                            return;
                        }
                        let view_copy = pv.clone();
                        if let Ok(val) = catch_unwind(AssertUnwindSafe(|| inspect(view_copy, ast))) {
                            visited = Some(val);
                        } else {
                            local_diags.push(
                                failed_diag(
                                    input_id,
                                    &abc_id.tag_path,
                                    abc_id.ordinal,
                                    pv.pack().script,
                                    id.pack(),
                                    "<unknown>",
                                    PackExecKind::VisitorFailed,
                                )
                                .with_phase(DiagnosticPhase::Inspect),
                            );
                        }
                    });
                }))
            });
            if seen.is_err() {
                local_diags.push(
                    failed_diag(
                        input_id,
                        &abc_id.tag_path,
                        abc_id.ordinal,
                        pv.pack().script,
                        id.pack(),
                        "<unknown>",
                        PackExecKind::ConversionFailed,
                    )
                    .with_phase(DiagnosticPhase::Convert),
                );
            }
            (visited.map(|v| (id, v)), local_diags)
        };

        let safe_results: Vec<_> = if parallel && safe_tasks.len() > 1 {
            safe_tasks.into_par_iter().map(run_safe).collect()
        } else {
            safe_tasks.into_iter().map(run_safe).collect()
        };

        let mut results = Vec::new();
        for (res, d) in safe_results {
            if let Some(item) = res {
                results.push(item);
            }
            diags.extend(d);
        }

        // Fallback serial replay for any ABC whose identifier state is order-dependent.
        for ord in unsafe_abcs {
            let Some(abc_view) = inv.abc_view(ord) else { continue };
            let Some(abc) = abc_view.abc() else { continue };
            let abc_id = abc_view.id();
            let absence_trust = abc_view.absence_trustworthy();
            let all_packs: Vec<PackView<'_>> = inv
                .packs()
                .filter(|p| p.abc_id().ordinal == ord)
                .collect();
            let Some(last_selected) = all_packs.iter().rposition(|p| selected.contains(&p.id())) else {
                continue;
            };
            with_big_stack(|| {
                let mut ctx = Ctx::new(abc, cfg.clone()).with_index(index.clone());
                ctx.swf_version = swf_ctx.version;
                ctx.doc = swf_ctx.doc.clone();
                ctx.embeds = (*embeds).clone();
                ctx.fla = false;
                let names = ctx.names();
                let mut pool_lost = false;
                for pv in &all_packs[..=last_selected] {
                    if pool_lost {
                        break;
                    }
                    let id = pv.id();
                    let pack = pv.pack();
                    let _ = super::pack_rel_path(abc, pack.script, &pack.traits, &names, &ctx.ids, ".as", false);
                    if selected.contains(&id) {
                        let seen = catch_unwind(AssertUnwindSafe(|| {
                            script::inspect_pack_with(&ctx, pack, absence_trust, |ast| {
                                for d in ast.diagnostics() {
                                    let (kind, phase, message) = ast_diag_of(&d);
                                    diags.push(
                                        DiagnosticT::new(
                                            Stage::Body,
                                            kind,
                                            Location::body(input_id, abc_id.tag_path.clone(), abc_id.ordinal, d.method, None, None),
                                            message,
                                        )
                                        .with_phase(phase),
                                    );
                                }
                                if !ast_usable(&ast, absence_trust) {
                                    diags.push(
                                        DiagnosticT::new(
                                            Stage::Pack,
                                            DiagnosticKind::AstUnavailable,
                                            Location::pack(input_id, abc_id.tag_path.clone(), abc_id.ordinal, pack.script, id.pack()),
                                            "<unknown>: the pass produced no usable AST",
                                        )
                                        .with_phase(DiagnosticPhase::Convert),
                                    );
                                    return;
                                }
                                if let Ok(val) = catch_unwind(AssertUnwindSafe(|| inspect(pv.clone(), ast))) {
                                    results.push((id, val));
                                } else {
                                    diags.push(
                                        failed_diag(
                                            input_id,
                                            &abc_id.tag_path,
                                            abc_id.ordinal,
                                            pack.script,
                                            id.pack(),
                                            "<unknown>",
                                            PackExecKind::VisitorFailed,
                                        )
                                        .with_phase(DiagnosticPhase::Inspect),
                                    );
                                }
                            });
                        }));
                        if seen.is_err() {
                            diags.push(
                                failed_diag(
                                    input_id,
                                    &abc_id.tag_path,
                                    abc_id.ordinal,
                                    pack.script,
                                    id.pack(),
                                    "<unknown>",
                                    PackExecKind::ConversionFailed,
                                )
                                .with_phase(DiagnosticPhase::Convert),
                            );
                            pool_lost = true;
                        }
                    } else {
                        let seen = catch_unwind(AssertUnwindSafe(|| {
                            script::inspect_pack_with(&ctx, pack, false, |_| {});
                        }));
                        if seen.is_err() {
                            pool_lost = true;
                        }
                    }
                }
            });
        }

        (results, diags)
    }
}

#[cfg(test)]
mod ast_diag_tests {
    use super::*;

    /// Every evidence kind maps to its own report kind (timeout flagged or not), and the
    /// phase is fixed per kind — decided by the enum, never by parsing the message.
    #[test]
    fn ast_diag_of_maps_every_evidence_kind_one_to_one() {
        use crate::abc::decomp::inspection::DiagnosticKind as Src;
        let cases: [(Src, DiagnosticKind, DiagnosticPhase); 6] = [
            (Src::ConversionFailed { timeout: true }, DiagnosticKind::Timeout, DiagnosticPhase::Convert),
            (Src::ConversionFailed { timeout: false }, DiagnosticKind::ConversionFailed, DiagnosticPhase::Convert),
            (Src::CfgFallbackEmpty, DiagnosticKind::CfgFallbackEmpty, DiagnosticPhase::Convert),
            (Src::DecoderRecovered, DiagnosticKind::DecoderRecovered, DiagnosticPhase::Convert),
            (Src::PrintPanic, DiagnosticKind::PrintPanic, DiagnosticPhase::Finalize),
            (Src::AmbiguousOwnership, DiagnosticKind::AmbiguousOwnership, DiagnosticPhase::Finalize),
        ];
        for (src, kind, phase) in cases {
            let d = crate::abc::decomp::inspection::InspectionDiagnostic { kind: src, method: 3 };
            let (got_kind, got_phase, message) = ast_diag_of(&d);
            assert_eq!(got_kind, kind, "kind for {src:?}");
            assert_eq!(got_phase, phase, "phase for {src:?}");
            // The machine keys do not depend on the message: any two messages of the same
            // evidence kind must map identically (the timeout flag is part of the kind).
            assert!(message.contains("method 3"), "the message still names the method: {message}");
        }
    }
}
