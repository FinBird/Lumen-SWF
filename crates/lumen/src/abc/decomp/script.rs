//! AS3 source of whole scripts: script packs, trait printing and import resolution.

use std::collections::HashSet;
use std::ops::ControlFlow;

use rustc_hash::FxHashMap;
use rustc_hash::FxHashSet;

use super::code::{op, Code};
use super::ctx::{Ctx, LocalData};
use super::index;
use super::inspection::{self, BodyInstance, BodyState, ClosureState, ConversionCounts, DiagnosticKind, InspectionDiagnostic, Owner, PassEvent};
use super::item::*;
use super::method::{self, ClosureRecord, ConvertData, Converted, MethodReq, TRAIT_CLASS_INITIALIZER, TRAIT_INSTANCE_INITIALIZER, TRAIT_SCRIPT_INITIALIZER};
use super::names::{Dotted, Idents};
use super::writer::{ClosureCollector, Writer};
use crate::abc::metadata::{classify_metadata, MetadataKind};
use crate::abc::opcodes::Operand;
use crate::abc::{instance_flags, method_flags, ns_kind, trait_attr, Abc, Multiname, Trait, TraitData};

const BUILT_IN_CLASSES: &[&str] = &[
    "ArgumentError", "arguments", "Array", "Boolean", "Class", "Date", "DefinitionError", "Error", "EvalError", "Function", "int", "JSON", "Math", "Namespace", "Number", "Object", "QName",
    "RangeError", "ReferenceError", "RegExp", "SecurityError", "String", "SyntaxError", "TypeError", "uint", "URIError", "VerifyError", "XML", "XMLList",
];

const DEP_NAMESPACE: u8 = 0;
const DEP_INHERITANCE: u8 = 1;
const DEP_SIGNATURE: u8 = 2;
const DEP_EXPRESSION: u8 = 3;

/// A script pack: one public definition and the private ones that follow it (`ScriptInfo.getPacks`).
#[derive(Debug, Clone, PartialEq)]
pub struct Pack {
    pub script: usize,
    pub traits: Vec<usize>,
    pub is_simple: bool,
}

fn is_package_kind(k: u8) -> bool {
    k == ns_kind::PACKAGE || k == ns_kind::PACKAGE_INTERNAL
}

/// `ScriptInfo.getPacks`.
pub fn packs(ctx: &Ctx, script: usize) -> Vec<Pack> {
    packs_for_abc(ctx.abc, script)
}

/// `ScriptInfo.getPacks` directly on an `Abc` without constructing a `Ctx` or scanning
/// colliding multinames.
pub fn packs_for_abc(abc: &Abc, script: usize) -> Vec<Pack> {
    let ids = Idents::default();
    let custom_ns = std::collections::HashMap::new();
    let display_ns = std::collections::HashSet::new();
    let names = super::names::Names { abc, ids: &ids, custom_ns: &custom_ns, display_ns: &display_ns };
    let traits = &abc.scripts[script].traits;
    let kind = |t: &Trait| names.simple_ns_kind(t.name);
    let mut initial_private: Vec<usize> = Vec::new();
    for (j, t) in traits.iter().enumerate() {
        if is_package_kind(kind(t)) {
            break;
        }
        initial_private.push(j);
    }
    let public_count = traits.iter().filter(|t| is_package_kind(kind(t))).count();
    let is_simple = public_count == 1;
    let mut ret = Vec::new();
    for (j, t) in traits.iter().enumerate() {
        if !is_simple && matches!(t.data, TraitData::Slot { .. } | TraitData::Const { .. }) {
            continue;
        }
        if !is_package_kind(kind(t)) {
            continue;
        }
        initial_private.clear();
        ret.push(Pack { script, traits: crate::abc::scripts::pack_traits(abc, script, j), is_simple });
    }
    if ret.is_empty() && !initial_private.is_empty() {
        for &t in &initial_private {
            ret.push(Pack { script, traits: vec![t], is_simple: false });
        }
    }
    if !is_simple {
        ret.push(Pack { script, traits: Vec::new(), is_simple: false });
    }
    ret
}

/// Each pack's class path with its script's dependencies, as `SwfToSwcExporter` lists them.
pub fn swc_packs(ctx: &Ctx, with_deps: bool) -> Vec<(Dotted, Vec<(Dotted, u8)>)> {
    let names = ctx.names();
    let sp = Sp { ctx, cd: ConvertData::default(), convs: FxHashMap::default(), class_init_empty: FxHashMap::default(), script_init_empty: true, fla_ignored: FxHashMap::default(), inspect: false, declaration_initializers: DeclarationInitializerLog::default() };
    let mut out = Vec::new();
    for script in 0..ctx.abc.scripts.len() {
        let mut deps = Deps::default();
        if with_deps {
            let ignore = Some(Dotted::new(&["NO:PACKAGE"]));
            for t in &ctx.abc.scripts[script].traits {
                sp.trait_deps(t, script, -1, false, &None, &mut deps, &ignore, &mut Vec::new());
            }
        }
        let deps: Vec<(Dotted, u8)> = deps.list.into_iter().map(|d| (d.id, d.ty)).collect();
        for p in packs(ctx, script) {
            let path = match p.traits.first() {
                Some(&t) => {
                    let n = ctx.abc.scripts[script].traits[t].name;
                    names.simple_ns_name(n).unwrap_or_default().add(&names.name(n, &[], true, false), "")
                }
                None => Dotted::new(&[&format!("script_{script}")]),
            };
            out.push((path, deps.clone()));
        }
    }
    out
}

/// The pack a script entry of the tree belongs to.
pub fn pack_of(ctx: &Ctx, script: usize, trait_index: Option<usize>) -> Pack {
    let all = packs(ctx, script);
    match trait_index {
        Some(t) => all.iter().find(|p| p.traits.first() == Some(&t)).cloned().unwrap_or(Pack { script, traits: vec![t], is_simple: false }),
        None => all.into_iter().find(|p| p.traits.is_empty()).unwrap_or(Pack { script, traits: Vec::new(), is_simple: false }),
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Dep {
    id: Dotted,
    ty: u8,
}

/// A script pack's dependencies in the order found, with a set beside them so that a class importing thousands of
/// others is not checked against each one.
#[derive(Default)]
struct Deps {
    list: Vec<Dep>,
    set: FxHashSet<Dep>,
}

impl Deps {
    fn contains(&self, d: &Dep) -> bool {
        self.set.contains(d)
    }

    fn push(&mut self, d: Dep) {
        self.set.insert(d.clone());
        self.list.push(d);
    }

    fn iter(&self) -> std::slice::Iter<'_, Dep> {
        self.list.iter()
    }

    fn retain(&mut self, f: impl FnMut(&Dep) -> bool) {
        self.list.retain(f);
        self.set = self.list.iter().cloned().collect();
    }
}

fn push_dep(deps: &mut Deps, d: Dep) {
    if !deps.contains(&d) {
        deps.push(d);
    }
}

/// A slot/const initializer expression that the printed declaration owns instead of the
/// initializer method's converted body.
///
/// The expression is the extraction record's value (`ConvertData.assigned`), borrowed for the
/// inspection callback; it is exactly the item the declaration prints after `=`.
pub struct DeclarationInitializer<'a> {
    /// Script index of the trait that owns the declaration.
    pub script: usize,
    /// Class index of the trait, or -1 for a script trait.
    pub class: i32,
    /// Namespace-qualified trait name, as `Multiname.getNameWithNamespace` renders it.
    pub name: &'a Dotted,
    /// The trait is a class static member; false for instance traits and script traits.
    pub is_static: bool,
    /// Method whose conversion produced the value.
    pub method: usize,
    /// The expression the declaration prints after `=`.
    pub value: &'a It,
    /// The trait's exact owner with its ordinal in the owner's trait vector, when the position
    /// could be proven against the ABC; `Partial` otherwise, and no position is then claimed.
    pub owner: &'a Owner,
    /// Index into the extraction log (`ConvertData.assigned`), in extraction order.
    pub extraction: usize,
    /// The original assignment command the value was extracted from, when conversion kept one.
    /// A `None` here means the extraction record has no command item, not that the value had no
    /// assignment site.
    pub command: Option<&'a It>,
    /// Instruction index of the original command; `None` when unknown (no command item, or a
    /// command without source-position evidence).
    pub original_offset: Option<usize>,
}

/// One recorded declaration initializer. `assigned` indexes `ConvertData.assigned`, so the log
/// borrows the extraction's expression tree instead of cloning it.
struct DeclarationInitializerRecord {
    assigned: usize,
    script: usize,
    class: i32,
    name: Dotted,
    is_static: bool,
    method: usize,
    owner: Owner,
    command: Option<It>,
}

/// Opt-in collection of declaration initializers, deduplicated by extracted assigned value.
#[derive(Default)]
struct DeclarationInitializerLog {
    values: Vec<DeclarationInitializerRecord>,
}

impl DeclarationInitializerLog {
    fn contains(&self, assigned: usize) -> bool {
        self.values.iter().any(|v| v.assigned == assigned)
    }

    #[allow(clippy::too_many_arguments)]
    fn record(&mut self, assigned: usize, script: usize, class: i32, is_static: bool, name: Dotted, method: usize, owner: Owner, command: Option<It>) {
        if self.contains(assigned) {
            return;
        }
        self.values.push(DeclarationInitializerRecord { assigned, script, class, name, is_static, method, owner, command });
    }
}

/// Printing state of one script pack.
struct Sp<'c, 'a> {
    ctx: &'c Ctx<'a>,
    cd: ConvertData,
    convs: FxHashMap<usize, Result<Converted, String>>,
    class_init_empty: FxHashMap<usize, bool>,
    script_init_empty: bool,
    /// Instance traits left out in FLA mode, by class.
    fla_ignored: FxHashMap<usize, Vec<String>>,
    /// Opt-in: report closures converted while printing, on the dry print of every root.
    inspect: bool,
    /// Opt-in: declaration initializer records; empty (and unallocated) on the default path.
    declaration_initializers: DeclarationInitializerLog,
}

impl<'c, 'a> Sp<'c, 'a> {
    /// Runs the conversion pass and a null-writer rendering pass, collecting the evidence of
    /// both: the closures converted under each root method, the conversion counts entered, the
    /// root body instances with their owners, the recoveries/fallbacks and printing panics. Only
    /// the opt-in hooks call this; the default `pack_source` neither flags nor collects.
    ///
    /// Every root converts in `convert_body`, whose dry print writes to a null writer; in opt-in
    /// mode that print reports the closures printed from that root's converted tree, whether or
    /// not `append_pack` later renders the body. The null rendering pass reaches the print-time
    /// fallback, whose conversion reports on its own null writer; rendering itself does not report.
    ///
    /// # Panics
    ///
    /// Panics when `ctx.cfg.pcode` is set: p-code mode prints bodies without conversion, so the
    /// inspection would otherwise succeed with an empty AST. `pack_source` itself still supports
    /// p-code.
    fn prepare_pack(&mut self, pack: &Pack) -> PassEvidence {
        assert!(!self.ctx.cfg.pcode, "AST inspection requires pcode = false: p-code mode has no converted bodies");
        self.inspect = true;
        let collector = ClosureCollector::start();
        let _pass = inspection::Pass::start();
        self.convert_pack(pack);
        self.append_pack(pack, &mut Writer::nul());
        self.inspect = false;
        let counts = collector.counts();
        let mut closures = collector.drain();
        let (bodies, events, print_panics, root_print_panics, closure_evidence) = inspection::take();
        // Per-occurrence events and print panics join their closure records, keyed by occurrence
        // id; the pack log keeps everything as well.
        for c in &mut closures {
            if let Some((ev, pp)) = closure_evidence.get(&c.id) {
                c.events = ev.clone();
                c.print_panics = pp.clone();
            }
        }
        // Every root conversion pushed its instance at its entry, so the entry count is the
        // number of instances.
        let counts = ConversionCounts { roots: bodies.len(), ..counts };
        PassEvidence { closures, counts, bodies, events, print_panics, root_print_panics }
    }

    fn ast<'r>(&'r self, evidence: &'r PassEvidence, absence_trustworthy: bool) -> PackAst<'r> {
        let mut order: Vec<usize> = self.convs.keys().copied().collect();
        order.sort_unstable();
        PackAst {
            convs: &self.convs,
            order,
            class_init_empty: &self.class_init_empty,
            script_init_empty: self.script_init_empty,
            closures: &evidence.closures,
            counts: evidence.counts,
            bodies: &evidence.bodies,
            events: &evidence.events,
            print_panics: &evidence.print_panics,
            root_print_panics: &evidence.root_print_panics,
            cd: &self.cd,
            declaration_initializers: &self.declaration_initializers.values,
            absence_trustworthy,
            ctx: Some(self.ctx),
        }
    }
}

/// What one opt-in pass collected, held while the `PackAst` views borrow it.
struct PassEvidence {
    closures: Vec<ClosureRecord>,
    counts: ConversionCounts,
    bodies: Vec<BodyInstance>,
    events: Vec<PassEvent>,
    print_panics: Vec<usize>,
    /// Print panics outside any closure occurrence's print: the ones a root instance's own
    /// state may read by method.
    root_print_panics: Vec<usize>,
}

/// Converted bodies of one script pack, borrowed from the per-pack printing state.
pub struct PackAst<'a> {
    convs: &'a FxHashMap<usize, Result<Converted, String>>,
    /// Method indices in the fixed order `methods` yields.
    order: Vec<usize>,
    class_init_empty: &'a FxHashMap<usize, bool>,
    script_init_empty: bool,
    closures: &'a [ClosureRecord],
    counts: ConversionCounts,
    bodies: &'a [BodyInstance],
    events: &'a [PassEvent],
    print_panics: &'a [usize],
    /// Print panics outside any closure occurrence's print, the ones a root instance's own
    /// state may read by method.
    root_print_panics: &'a [usize],
    cd: &'a ConvertData,
    declaration_initializers: &'a [DeclarationInitializerRecord],
    absence_trustworthy: bool,
    ctx: Option<&'a Ctx<'a>>,
}

impl<'a> PackAst<'a> {
    /// The conversion context for projecting a method body during diff inspection.
    pub(crate) fn ctx(&self) -> Option<&'a Ctx<'a>> {
        self.ctx
    }

    /// Converted bodies in method order.
    pub fn methods(&self) -> impl Iterator<Item = (usize, &'a Result<Converted, String>)> + '_ {
        self.order.iter().map(|&m| (m, &self.convs[&m]))
    }

    pub fn method(&self, method: usize) -> Option<&'a Result<Converted, String>> {
        self.convs.get(&method)
    }

    /// Every root conversion instance this pass entered, in conversion order, each with the
    /// owner it converted for. Methods appear as references; a method reachable under several
    /// owners has one instance per owner — see [`Self::is_ambiguous`]. Closure conversions are
    /// not instances here; they are [`Self::closures`] records.
    pub fn bodies(&self) -> &'a [BodyInstance] {
        self.bodies
    }

    /// [`Self::bodies`] paired with each instance's typed final state: `Ok` (complete AST),
    /// `CfgFallbackEmpty` / `DecoderRecovered` (degraded), `Failed` (no AST), `InFlight`. An
    /// `Ok` instance whose root print panicked reports `PrintPanic`: its AST is complete, but
    /// the printed text carries an error comment, matching [`Self::diagnostics`].
    pub fn body_states(&self) -> impl Iterator<Item = (&'a BodyInstance, BodyState)> + 'a {
        let root_print_panics = self.root_print_panics;
        self.bodies.iter().map(move |b| {
            let mut state = b.state();
            if state == BodyState::Ok && b.print_panicked(root_print_panics) {
                state = BodyState::PrintPanic;
            }
            (b, state)
        })
    }

    /// [`Self::closures`] paired with each occurrence's typed final state.
    pub fn closure_states(&self) -> impl Iterator<Item = (&'a ClosureRecord, ClosureState)> + 'a {
        self.closures.iter().map(|c| (c, c.state()))
    }

    /// The structured findings this evidence supports on its own, in a stable order: failed and
    /// degraded conversions first, then closure failures, then printing panics, then ownership
    /// ambiguities. The driver turns these into its diagnostics with its own ids and positions.
    pub fn diagnostics(&self) -> Vec<InspectionDiagnostic> {
        let mut out: Vec<InspectionDiagnostic> = Vec::new();
        for b in self.bodies {
            match b.state() {
                BodyState::Ok => {}
                BodyState::CfgFallbackEmpty => out.push(InspectionDiagnostic { kind: DiagnosticKind::CfgFallbackEmpty, method: b.method }),
                BodyState::DecoderRecovered => out.push(InspectionDiagnostic { kind: DiagnosticKind::DecoderRecovered, method: b.method }),
                BodyState::Failed { timeout } => out.push(InspectionDiagnostic { kind: DiagnosticKind::ConversionFailed { timeout }, method: b.method }),
                BodyState::InFlight => out.push(InspectionDiagnostic { kind: DiagnosticKind::ConversionFailed { timeout: false }, method: b.method }),
                BodyState::PrintPanic => {},
            }
        }
        for c in self.closures {
            match c.state() {
                ClosureState::Failed { timeout } => out.push(InspectionDiagnostic { kind: DiagnosticKind::ConversionFailed { timeout }, method: c.method }),
                ClosureState::CfgFallbackEmpty => out.push(InspectionDiagnostic { kind: DiagnosticKind::CfgFallbackEmpty, method: c.method }),
                ClosureState::DecoderRecovered => out.push(InspectionDiagnostic { kind: DiagnosticKind::DecoderRecovered, method: c.method }),
                ClosureState::PrintPanic | ClosureState::Ok => {}
            }
        }
        for &m in self.print_panics {
            out.push(InspectionDiagnostic { kind: DiagnosticKind::PrintPanic, method: m });
        }
        if self.bodies.len() > 1 {
            let mut owners = FxHashMap::default();
            let mut ambiguous = Vec::new();
            for (index, body) in self.bodies.iter().enumerate() {
                let (first, reported) = owners.entry(body.method).or_insert((index, false));
                if !*reported && self.bodies[*first].owner != body.owner {
                    ambiguous.push((*first, body.method));
                    *reported = true;
                }
            }
            ambiguous.sort_unstable_by_key(|(first, _)| *first);
            out.extend(ambiguous.into_iter().map(|(_, method)| InspectionDiagnostic {
                kind: DiagnosticKind::AmbiguousOwnership,
                method,
            }));
        }
        out
    }

    /// Conversions this pass actually entered, taken at each conversion call's entry: roots and
    /// closures separately, with recursive references and no-body occurrences counted apart and
    /// never as conversions. The final rendering pass of `pack_source_with_ast` converts each
    /// closure once more outside any observation; that residual is the driver's to annotate.
    pub fn conversion_counts(&self) -> ConversionCounts {
        self.counts
    }

    /// Recoveries and fallbacks the pass took, in order.
    pub fn events(&self) -> &'a [PassEvent] {
        self.events
    }

    /// Methods whose rendering panicked during the pass and was replaced by an error comment.
    /// A printing panic is a finalization failure of the printed text, not of the conversion.
    pub fn print_panics(&self) -> &'a [usize] {
        self.print_panics
    }

    /// Whether "no converted body for a method" may be read as "not visited by this pack".
    /// Rides the evidence snapshot; set by the entry the driver called.
    pub fn absence_trustworthy(&self) -> bool {
        self.absence_trustworthy
    }

    /// Whether this method converted under more than one distinct owner in this pack. The
    /// method-keyed views (`method`, and the rendering itself) keep only the last conversion, so
    /// an ambiguous method's per-owner truth lives in [`Self::bodies`].
    pub fn is_ambiguous(&self, method: usize) -> bool {
        let mut owners = self.bodies.iter().filter(|b| b.method == method).map(|b| &b.owner);
        match owners.next() {
            Some(first) => owners.any(|o| o != first),
            None => false,
        }
    }

    /// Closures converted while printing, in the order their printing finished: a nested closure
    /// comes before the closure that contains it. Repeated `(parent, method)` pairs are separate
    /// occurrences in that order. Every `parent` resolves to a record in this slice: a scope
    /// that fails mid-print rolls its completed descendants back instead of leaving them
    /// orphaned, and the root's `Err` marks the body incomplete.
    pub fn closures(&self) -> &'a [ClosureRecord] {
        self.closures
    }

    /// Slot/const initializer expressions printed with their declaration instead of inside an
    /// initializer method's converted body, borrowed from the extraction records that produced
    /// them.
    ///
    /// Records arrive in extraction order first, then declarations not already recorded, in
    /// rendering order. A value is listed once per extracted assignment, including scalar
    /// values; rendering a declaration does not duplicate an extraction record.
    ///
    /// Extraction records do not require the declaration itself to render in this pack: a
    /// trailing pack with no traits still reports the script slots its initializer moved out.
    /// They therefore describe the extracted declaration expression, not the rendered text: a
    /// declaration omitted by visibility or FLA rendering can still have its extraction record.
    /// Render-time records cover only declarations this pass actually printed.
    pub fn declaration_initializers(&self) -> impl Iterator<Item = DeclarationInitializer<'a>> + 'a {
        let records: &'a [DeclarationInitializerRecord] = self.declaration_initializers;
        let cd: &'a ConvertData = self.cd;
        let assigned = &cd.assigned;
        records.iter().map(move |r| DeclarationInitializer {
            script: r.script,
            class: r.class,
            name: &r.name,
            is_static: r.is_static,
            method: r.method,
            value: &assigned[r.assigned].1.value,
            owner: &r.owner,
            extraction: r.assigned,
            command: r.command.as_ref(),
            original_offset: r.command.as_ref().and_then(|c| c.borrow().src),
        })
    }

    pub fn class_init_empty(&self, class: usize) -> Option<bool> {
        self.class_init_empty.get(&class).copied()
    }

    pub fn script_init_empty(&self) -> bool {
        self.script_init_empty
    }
}

fn call_prop(it: &It) -> Option<(String, crate::abc::decomp::item::List)> {
    let b = it.borrow();
    let K::CallProperty { prop, args, .. } = &b.k else { return None };
    let p = prop.borrow();
    let K::FullMultiname { resolved: Some(r), .. } = &p.k else { return None };
    Some((r.clone(), args.clone()))
}

fn resolved_of(it: &It) -> Option<String> {
    match &it.borrow().k {
        K::FullMultiname { resolved, .. } => resolved.clone(),
        _ => None,
    }
}

/// The getter `obj.name` with a resolved name, as (object, name).
fn prop_get(it: &It) -> Option<(It, Option<String>)> {
    match &it.borrow().k {
        K::GetProperty { obj, prop, .. } => Some((obj.clone(), resolved_of(prop))),
        _ => None,
    }
}

/// Whether printing a value can convert a closure, including values whose closure is nested in
/// an array or object literal.
fn holds_new_function(value: &It) -> bool {
    is::new_function(value) || all_sub_items(value).iter().any(is::new_function)
}

/// Restores the identifier pool's allocation list when dropped, unwind included. An extra probe
/// print of a moved initializer value must leave the pool exactly as it found it: the mainline
/// render prints the value only with its owning declaration, in whichever pack renders it, and
/// an embed identifier allocated here would reorder the pool and change the printed names, and
/// with them the paths of packs computed after this one.
pub(crate) struct ProbeIdents<'a> {
    ids: &'a Idents,
    snapshot: Vec<(String, String)>,
}

impl<'a> ProbeIdents<'a> {
    pub(crate) fn new(ids: &'a Idents) -> ProbeIdents<'a> {
        ProbeIdents { ids, snapshot: ids.snapshot() }
    }
}

impl Drop for ProbeIdents<'_> {
    fn drop(&mut self) {
        self.ids.restore(std::mem::take(&mut self.snapshot));
    }
}

/// Prints a moved declaration value into a discarded inspecting writer, so its closures convert
/// and report exactly as they would when the declaration renders. The root is the initializer
/// method that produced the value.
fn print_moved_value(ctx: &Ctx<'_>, req: &MethodReq<'_>, value: &It) {
    let mut ld = LocalData::new(ctx);
    ld.fqn = req.fqn.clone();
    ld.class_index = req.class_index;
    ld.call_stack = vec![req.method];
    ld.instance_initializer = !req.is_static && req.class_index >= 0;
    // This print only converts and reports closures, so the root's mark and text-length tracking
    // (initializer-empty flags) stay as conversion left them.
    let mut w = Writer::nul();
    w.set_inspect(true);
    // The probe still resolves names through the shared `ctx.ids`; the pool snapshot keeps the
    // extra print from shifting later embed-name allocations away from the mainline order.
    let pool = ProbeIdents::new(&ctx.ids);
    super::print::ts(value, &mut w, &ld);
    drop(pool);
}

/// AS3 source of a script pack (`ScriptPack.toSource`).
pub fn pack_source(ctx: &Ctx, pack: &Pack) -> String {
    let mut sp = Sp { ctx, cd: ConvertData::default(), convs: FxHashMap::default(), class_init_empty: FxHashMap::default(), script_init_empty: true, fla_ignored: FxHashMap::default(), inspect: false, declaration_initializers: DeclarationInitializerLog::default() };
    sp.convert_pack(pack);
    let mut w = if ctx.cfg.file_writer { Writer::stream() } else { Writer::new() };
    sp.append_pack(pack, &mut w);
    w.finish()
}

/// Runs `inspect` on one pack's converted bodies after the conversion pass and a null-writer
/// printing pass, without producing the source. The conversion and printing are the ones the
/// printed source uses; the default `pack_source` does neither pass extra.
///
/// `inspect` is called once, synchronously, on the caller's thread and stack frame, and must only
/// read the views it is given: it runs before any source is produced and its result is returned
/// unchanged. A panic in it propagates to the caller exactly as one during `pack_source` does.
///
/// Absence in the evidence is not trustworthy here: a method with no converted body reports
/// [`inspection::Coverage::Unresolved`]. See [`inspect_pack_with`].
///
/// # Panics
///
/// Panics before calling `inspect` when `ctx.cfg.pcode` is set: p-code mode has no converted
/// bodies, so a successful return would be an empty, false AST. The callback is not invoked.
pub fn inspect_pack<R>(ctx: &Ctx, pack: &Pack, inspect: impl FnOnce(PackAst<'_>) -> R) -> R {
    inspect_pack_with(ctx, pack, false, inspect)
}

/// [`inspect_pack`] with the driver's coverage decision: `absence_trustworthy` set lets a method
/// with no converted body in this pack report [`inspection::Coverage::NotVisited`] instead of
/// [`inspection::Coverage::Unresolved`]. The flag rides the evidence snapshot
/// (`PackAst::absence_trustworthy`) so the driver can propagate it; the library draws no
/// coverage conclusion of its own beyond that.
pub fn inspect_pack_with<R>(ctx: &Ctx, pack: &Pack, absence_trustworthy: bool, inspect: impl FnOnce(PackAst<'_>) -> R) -> R {
    let mut sp = Sp { ctx, cd: ConvertData::default(), convs: FxHashMap::default(), class_init_empty: FxHashMap::default(), script_init_empty: true, fla_ignored: FxHashMap::default(), inspect: false, declaration_initializers: DeclarationInitializerLog::default() };
    let evidence = sp.prepare_pack(pack);
    inspect(sp.ast(&evidence, absence_trustworthy))
}

/// The source `pack_source` prints, with one chance to inspect the converted bodies and either
/// keep the normal rendering (`Continue`) or replace it (`Break`). `inspect` runs once,
/// synchronously, on the caller's thread and stack frame, and only reads its views; a panic in it
/// propagates as one during `pack_source` does.
///
/// Absence in the evidence is not trustworthy here; see [`inspect_pack_with`].
///
/// # Panics
///
/// Panics before calling `inspect` when `ctx.cfg.pcode` is set: p-code mode has no converted
/// bodies, so the callback would receive an empty, false AST. The callback is not invoked and no
/// source is produced. Normal p-code output through `pack_source` is unaffected.
pub fn pack_source_with_ast<R>(ctx: &Ctx, pack: &Pack, inspect: impl FnOnce(PackAst<'_>) -> ControlFlow<R, R>) -> (R, Option<String>) {
    pack_source_with_ast_with(ctx, pack, false, inspect)
}

/// [`pack_source_with_ast`] with the driver's coverage decision, as [`inspect_pack_with`] does
/// for `inspect_pack`. The evidence describes the dry passes only: the final rendering converts
/// each closure once more outside any observation, which the driver must annotate as its
/// unobserved residual.
pub fn pack_source_with_ast_with<R>(ctx: &Ctx, pack: &Pack, absence_trustworthy: bool, inspect: impl FnOnce(PackAst<'_>) -> ControlFlow<R, R>) -> (R, Option<String>) {
    let mut sp = Sp { ctx, cd: ConvertData::default(), convs: FxHashMap::default(), class_init_empty: FxHashMap::default(), script_init_empty: true, fla_ignored: FxHashMap::default(), inspect: false, declaration_initializers: DeclarationInitializerLog::default() };
    let evidence = sp.prepare_pack(pack);
    match inspect(sp.ast(&evidence, absence_trustworthy)) {
        ControlFlow::Continue(r) => {
            let mut w = if ctx.cfg.file_writer { Writer::stream() } else { Writer::new() };
            sp.append_pack(pack, &mut w);
            (r, Some(w.finish()))
        }
        ControlFlow::Break(r) => (r, None),
    }
}

/// Text with its own indentation, line by line under the writer's.
fn write_lines(w: &mut Writer, text: &str) {
    for l in text.lines() {
        if !l.is_empty() {
            w.append_no_hilight(l);
        }
        w.new_line();
    }
}

fn global_item() -> It {
    bare(K::Global, prec::PRIMARY)
}

impl<'c, 'a> Sp<'c, 'a> {
    fn abc(&self) -> &'a Abc {
        self.ctx.abc
    }

    fn names(&self) -> super::names::Names<'_> {
        self.ctx.names()
    }

    fn mn(&self, i: usize) -> Option<&'a Multiname> {
        self.abc().constants.multinames.get(i).filter(|_| i != 0)
    }

    fn own_ns(&self, mn: usize) -> usize {
        match self.mn(mn) {
            Some(Multiname::QName { ns, .. }) => *ns,
            _ => 0,
        }
    }

    fn is_interface(&self, class: i32) -> bool {
        class >= 0 && self.abc().instances.get(class as usize).is_some_and(|i| i.flags & instance_flags::INTERFACE != 0)
    }

    fn has_body(&self, method: usize) -> bool {
        self.abc().body(method).is_some()
    }

    fn req(&self, method: usize, is_static: bool, script: usize, class: i32, fqn: &[Dotted], scope: Vec<It>) -> MethodReq<'a> {
        let mut r = MethodReq::new(method);
        r.is_static = is_static;
        r.script_index = script as i32;
        r.class_index = class;
        r.fqn = fqn.to_vec();
        r.scope = scope;
        r
    }

    /// Converts one root body. `owner` is the exact definition the conversion runs for; the
    /// opt-in pass records one conversion instance per entry, so a method reached under several
    /// owners yields one instance each.
    fn convert_body(&mut self, req: &MethodReq, owner: Owner, w: &mut Writer) {
        if self.ctx.cfg.pcode {
            // P-code mode writes to the null writer instead of decompiling.
            w.append(" ");
            return;
        }
        let (r, root_occurrence) = if self.inspect {
            // Counted at the conversion's entry; the result is filled in when it returns. The
            // instance's occurrence id stays open while its dry print runs, so closure occurrences
            // printed from this tree name their root instance by id.
            inspection::note_body_entry(owner, req.method);
            // The root's conversion prints its tree once into this null writer; in opt-in mode that
            // print reports the closures under this root. Call sites always pass a throwaway writer.
            w.set_inspect(true);
            let r = method::convert_into(self.ctx, req, &mut self.cd, &HashSet::new(), w);
            inspection::note_body_result(&r);
            let root_occurrence = inspection::last_body_id().filter(|_| r.is_ok());
            (r, root_occurrence)
        } else {
            (method::convert_into(self.ctx, req, &mut self.cd, &HashSet::new(), w), None)
        };
        self.convs.insert(req.method, r);
        if self.inspect && matches!(req.initializer, TRAIT_INSTANCE_INITIALIZER | TRAIT_SCRIPT_INITIALIZER) {
            self.print_moved_initializers(req, root_occurrence);
        }
    }

    /// The exact owner of a trait assigned in the initializer `req` converts, or `Partial` when
    /// the trait's position in its owner's vector cannot be proven.
    fn initializer_owner(&self, req: &MethodReq, position: Option<usize>) -> Owner {
        let script = req.script_index.max(0) as usize;
        match (req.initializer, position) {
            (TRAIT_SCRIPT_INITIALIZER, Some(ordinal)) => Owner::Trait(super::inspection::TraitOwner { script, class: -1, ordinal, is_static: false }),
            (TRAIT_CLASS_INITIALIZER, Some(ordinal)) if req.class_index >= 0 => Owner::Trait(super::inspection::TraitOwner { script, class: req.class_index, ordinal, is_static: true }),
            (TRAIT_INSTANCE_INITIALIZER, Some(ordinal)) if req.class_index >= 0 => Owner::Trait(super::inspection::TraitOwner { script, class: req.class_index, ordinal, is_static: false }),
            _ => Owner::Partial { script, class: req.class_index, method: req.method },
        }
    }

    /// Slot values that conversion removed from the root's converted list are printed later with
    /// the owning declaration (or not at all), so no print of that root tree reaches them. The
    /// removal rule is the extraction's own, exposed by `method::script_slot_moves_to_declaration`.
    /// In opt-in mode each such value is recorded from the extraction record, and values holding
    /// closures are printed once here under the initializer method that assigned them, with the
    /// same expression entry the declaration uses.
    fn print_moved_initializers(&mut self, req: &MethodReq, root_occurrence: Option<usize>) {
        let Some(init) = req.init_traits else { return };
        // A failed conversion may have partially updated `assigned`; only a converted root is
        // reported here. The declaration render below records values that still print.
        let Some(Ok(_)) = self.convs.get(&req.method) else { return };
        let names = self.ctx.names();
        let owner_script = req.script_index.max(0) as usize;
        let owner_is_static = req.class_index >= 0 && req.is_static;
        // `ConvertData.assigned` holds entries in the order conversion extracted them, which is
        // the initializer trait/statement order, so records and occurrence IDs stay deterministic.
        let assigned = &self.cd.assigned;
        for (i, (p, a)) in assigned.iter().enumerate() {
            if a.method != req.method || a.command.is_none() {
                continue;
            }
            let Some(t) = init.iter().find(|t| std::ptr::eq(*t, *p)) else { continue };
            let removed = req.initializer == TRAIT_INSTANCE_INITIALIZER
                || (req.initializer == TRAIT_SCRIPT_INITIALIZER && method::script_slot_moves_to_declaration(&names, req.class_index, t));
            if !removed {
                continue;
            }
            let position = init.iter().position(|x| std::ptr::eq(x, *p));
            let owner = self.initializer_owner(req, position);
            let name = names.name_with_ns(t.name, true);
            self.declaration_initializers.record(i, owner_script, req.class_index, owner_is_static, name, a.method, owner, a.command.clone());
            if holds_new_function(&a.value) {
                // The probe print runs outside any conversion, but its closures still belong to
                // the root instance that produced the value: the exact `BodyInstance` id.
                inspection::with_root_in_flight(root_occurrence, || print_moved_value(self.ctx, req, &a.value));
            }
        }
    }

    /// The owner a defensive fallback conversion in `print_body` can claim. The initializer kind
    /// still names the owning initializer exactly; a plain method only narrows to its
    /// script/class scope, which is `Partial` and claims no trait position.
    fn fallback_owner(req: &MethodReq) -> Owner {
        match req.initializer {
            TRAIT_SCRIPT_INITIALIZER => Owner::Script { script: req.script_index.max(0) as usize },
            TRAIT_CLASS_INITIALIZER if req.class_index >= 0 => Owner::ClassInit { script: req.script_index.max(0) as usize, class: req.class_index as usize },
            TRAIT_INSTANCE_INITIALIZER if req.class_index >= 0 => Owner::InstanceInit { script: req.script_index.max(0) as usize, class: req.class_index as usize },
            _ => Owner::Partial { script: req.script_index.max(0) as usize, class: req.class_index, method: req.method },
        }
    }

    fn print_body(&mut self, req: &MethodReq, class_index: i32, w: &mut Writer) {
        if self.ctx.cfg.pcode {
            write_lines(w, &crate::abc::pcode::method_pcode(self.abc(), req.method));
            return;
        }
        if !self.convs.contains_key(&req.method) {
            // Dry conversion into a null writer before the real print. In opt-in mode
            // `convert_body` reports the closures of this conversion on that writer; the print
            // below goes to the rendering writer, which does not report.
            let mut nw = Writer::nul();
            let owner = Self::fallback_owner(req);
            self.convert_body(req, owner, &mut nw);
        }
        match self.convs.get(&req.method).unwrap() {
            Ok(conv) => {
                let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| method::to_source(self.ctx, req, conv, &HashSet::new(), class_index, w)));
                if r.is_err() {
                    if self.inspect {
                        inspection::note_print_panic(req.method);
                    }
                    method::error_comment(w, "printing failed");
                }
            }
            Err(e) => {
                let e = e.clone();
                method::error_comment(w, &e);
            }
        }
    }

    // Conversion pass.

    fn convert_pack(&mut self, pack: &Pack) {
        let abc = self.abc();
        let script = &abc.scripts[pack.script];
        if self.has_body(script.init) && (pack.is_simple || pack.traits.is_empty()) {
            let classes: Vec<usize> = script.traits.iter().filter_map(|t| if let TraitData::Class { class, .. } = t.data { Some(class) } else { None }).collect();
            let mut req = self.req(script.init, true, pack.script, -1, &[], Vec::new());
            req.init_traits = Some(&script.traits);
            req.init_trait_classes = classes;
            req.initializer = TRAIT_SCRIPT_INITIALIZER;
            req.path = ".scriptinitializer".into();
            let mut w = Writer::nul();
            w.mark();
            self.convert_body(&req, Owner::Script { script: pack.script }, &mut w);
            self.script_init_empty = !w.get_mark();
        }
        let scope = vec![global_item()];
        for &t in &pack.traits {
            self.convert_trait(&script.traits[t], false, pack.script, -1, t, &scope);
        }
    }

    fn convert_trait(&mut self, t: &'a Trait, is_static: bool, script: usize, class: i32, ordinal: usize, scope: &[It]) {
        match t.data {
            TraitData::Class { class: ci, .. } => self.convert_class(ci, script, scope),
            TraitData::Method { method, .. } | TraitData::Getter { method, .. } | TraitData::Setter { method, .. } => {
                if !(self.is_interface(class) || !self.has_body(method)) {
                    let owner = Owner::Trait(super::inspection::TraitOwner { script, class, ordinal, is_static });
                    let req = self.req(method, is_static, script, class, &[], scope.to_vec());
                    self.convert_body(&req, owner, &mut Writer::nul());
                }
            }
            TraitData::Function { method, .. } => {
                if self.has_body(method) {
                    let owner = Owner::Trait(super::inspection::TraitOwner { script, class, ordinal, is_static });
                    let req = self.req(method, is_static, script, class, &[], scope.to_vec());
                    self.convert_body(&req, owner, &mut Writer::nul());
                }
            }
            _ => {}
        }
    }

    fn convert_class(&mut self, ci: usize, script: usize, scope: &[It]) {
        let abc = self.abc();
        let inst = &abc.instances[ci];
        let class = &abc.classes[ci];
        let cname = self.names().name_with_ns(inst.name, true);
        self.cd.this_has_default_to_primitive = match &self.ctx.index {
            Some(idx) => !idx.local_instance_property(&cname, "toString"),
            None => true,
        };
        let mut new_scope = scope.to_vec();
        if self.has_body(class.cinit) {
            if inst.flags & instance_flags::INTERFACE == 0 {
                if let Some(idx) = &self.ctx.index {
                    let pkg = index::script_package(self.ctx, script as i32);
                    for a in idx.ancestors(&cname, pkg).into_iter().rev() {
                        new_scope.push(bare(K::Class { mn: None, name: Some(a) }, prec::PRIMARY));
                    }
                }
            }
            let mut req = self.req(class.cinit, true, script, ci as i32, &[], new_scope.clone());
            req.init_traits = Some(&class.traits);
            req.initializer = TRAIT_CLASS_INITIALIZER;
            let mut w = Writer::nul();
            w.mark();
            self.convert_body(&req, Owner::ClassInit { script, class: ci }, &mut w);
            new_scope.push(bare(K::Class { mn: Some(inst.name), name: None }, prec::PRIMARY));
            self.class_init_empty.insert(ci, !w.get_mark());
        }
        if inst.flags & instance_flags::INTERFACE == 0 && self.has_body(inst.iinit) {
            let mut req = self.req(inst.iinit, false, script, ci as i32, &[], Vec::new());
            req.init_traits = Some(&inst.traits);
            req.initializer = TRAIT_INSTANCE_INITIALIZER;
            self.convert_body(&req, Owner::InstanceInit { script, class: ci }, &mut Writer::nul());
            if self.ctx.fla {
                self.strip_fla_constructor(ci, inst.iinit);
            }
        }
        for (ordinal, t) in class.traits.iter().enumerate() {
            self.convert_trait(t, true, script, ci as i32, ordinal, &new_scope);
        }
        for (ordinal, t) in inst.traits.iter().enumerate() {
            self.convert_trait(t, false, script, ci as i32, ordinal, &new_scope);
        }
    }

    /// `ignoreFrameScripts` and `ignoreAccessibility`: drops `addFrameScript`, the generated
    /// accessibility calls and assignments from the converted constructor, and records the
    /// traits they name.
    fn strip_fla_constructor(&mut self, ci: usize, iinit: usize) {
        let Some(Ok(conv)) = self.convs.get(&iinit) else { return };
        let names = self.ctx.names();
        let abc = self.abc();
        let mut ignored: Vec<String> = Vec::new();
        conv.items.borrow_mut().retain(|it| {
            if let Some((name, args)) = call_prop(it) {
                if name == "addFrameScript" {
                    let args = args.borrow();
                    let mut i = 0;
                    while i + 1 < args.len() {
                        if matches!(args[i].borrow().k, K::IntegerValueA { .. }) {
                            match &args[i + 1].borrow().k {
                                K::GetLex { mn, .. } => ignored.push(names.name(*mn, &[], false, true)),
                                K::GetProperty { obj, prop, .. } if matches!(obj.borrow().k, K::This { .. }) => {
                                    if let K::FullMultiname { mn, .. } = &prop.borrow().k {
                                        ignored.push(names.name(*mn, &[], false, true));
                                    }
                                }
                                _ => {}
                            }
                        }
                        i += 2;
                    }
                    return false;
                }
                if (name.starts_with("__setAcc_") || name.starts_with("__setTab_")) && args.borrow().is_empty() {
                    return false;
                }
                if name == "addEventListener" {
                    let args = args.borrow();
                    if args.len() == 5 {
                        let first = prop_get(&args[0]).and_then(|p| p.1);
                        let second = prop_get(&args[1]).and_then(|p| p.1);
                        if first.as_deref() == Some("FRAME_CONSTRUCTED") && matches!(second.as_deref(), Some("__setAcc_handler" | "__setTab_handler")) {
                            return false;
                        }
                    }
                }
            }
            let b = it.borrow();
            if let K::SetProperty { obj, .. } = &b.k {
                if let Some(v) = &b.value {
                    if let K::ConstructProp { prop, .. } = &v.borrow().k {
                        if resolved_of(prop).as_deref() == Some("AccessibilityProperties") {
                            return false;
                        }
                    }
                }
                if let Some((o, Some(p))) = prop_get(obj) {
                    if p == "accessibilityProperties" {
                        if let Some((o2, Some(r))) = prop_get(&o) {
                            if r == "root" && matches!(o2.borrow().k, K::This { .. }) {
                                return false;
                            }
                        }
                    }
                }
            }
            true
        });
        for t in &abc.instances[ci].traits {
            let n = names.name(t.name, &[], true, false);
            if n.starts_with("__setAcc_") || n.starts_with("__setTab_") {
                ignored.push(names.name(t.name, &[], false, false));
            }
        }
        for v in ["__setAccDict", "__setTabDict", "__lastFrameAcc", "__lastFrameTab"] {
            ignored.push(v.to_string());
        }
        self.fla_ignored.insert(ci, ignored);
    }

    // Printing pass.

    fn append_pack(&mut self, pack: &Pack, w: &mut Writer) {
        let abc = self.abc();
        let script = &abc.scripts[pack.script];
        let names = self.ctx.names();
        let mut first = true;
        if !pack.is_simple && pack.traits.is_empty() {
            for t in &script.traits {
                if matches!(t.data, TraitData::Slot { .. } | TraitData::Const { .. }) {
                    continue;
                }
                // File-private classes are listed too, as `File/as$N/Class.as`.
                let full = names.name_with_ns(t.name, false).printable(&self.ctx.ids);
                w.append_no_hilight(&format!("include \"{}.as\";", full.replace('.', "/"))).new_line();
            }
            w.new_line();
        }
        let mut list: Vec<usize> = pack.traits.clone();
        let mut fqn: Vec<Dotted> = Vec::new();
        let mut i = 0;
        while i < list.len() {
            let t = &script.traits[list[i]];
            if !is_package_kind(names.simple_ns_kind(t.name)) {
                i += 1;
                continue;
            }
            if !first {
                w.new_line();
            }
            self.to_string_packaged(t, false, pack.script, -1, w, &mut fqn);
            first = false;
            list.remove(i);
        }
        if !first {
            w.new_line();
        }
        if !list.is_empty() {
            let needs_init = list.iter().any(|&t| matches!(script.traits[t].data, TraitData::Slot { .. } | TraitData::Const { .. }));
            let ts: Vec<&Trait> = list.iter().map(|&t| &script.traits[t]).collect();
            self.write_imports(&ts, if needs_init { script.init as i64 } else { -1 }, pack.script, -1, true, None, w, &mut fqn);
        }
        first = true;
        let mut i = 0;
        while i < list.len() {
            let t = &script.traits[list[i]];
            if matches!(t.data, TraitData::Slot { .. } | TraitData::Const { .. }) {
                i += 1;
                continue;
            }
            if !first {
                w.new_line();
            }
            self.trait_to_string(t, false, pack.script, -1, w, &mut Vec::new(), false);
            first = false;
            list.remove(i);
        }
        for &ti in &list {
            let t = &script.traits[ti];
            if !matches!(t.data, TraitData::Slot { .. } | TraitData::Const { .. }) || self.cd.get(t).is_some() {
                continue;
            }
            if !first {
                w.new_line();
            }
            if is_package_kind(names.simple_ns_kind(t.name)) {
                self.to_string_packaged(t, false, pack.script, -1, w, &mut Vec::new());
            } else {
                self.trait_to_string(t, false, pack.script, -1, w, &mut Vec::new(), false);
            }
            first = false;
        }
        if self.has_body(script.init) && (pack.is_simple || pack.traits.is_empty()) {
            if !self.script_init_empty {
                if !first {
                    w.new_line();
                }
                let mut req = self.req(script.init, true, pack.script, -1, &fqn, Vec::new());
                req.initializer = TRAIT_SCRIPT_INITIALIZER;
                req.init_traits = Some(&script.traits);
                self.print_body(&req, -1, w);
                w.new_line();
            }
        }
    }

    fn to_string_packaged(&mut self, t: &'a Trait, is_static: bool, script: usize, class: i32, w: &mut Writer, fqn: &mut Vec<Dotted>) {
        let names = self.ctx.names();
        if !is_package_kind(names.simple_ns_kind(t.name)) {
            return;
        }
        let pkg = names.simple_ns_name(t.name).unwrap_or_default();
        let nsname = pkg.printable(&self.ctx.ids);
        w.append_no_hilight("package");
        if !nsname.is_empty() {
            w.append_no_hilight(&format!(" {nsname}"));
        }
        w.start_block();
        self.write_imports(&[t], -1, script, class, is_static, Some(pkg), w, fqn);
        self.trait_to_string(t, is_static, script, class, w, fqn, false);
        w.end_block();
        w.new_line();
    }

    /// Records the initializer value this declaration prints, in opt-in mode. Extraction already
    /// recorded values it moved out of a successfully converted initializer; a failed conversion,
    /// or an assigned value extraction did not move, is recorded here. Its closures convert here
    /// too, because no body print reached them.
    fn record_declaration_initializer(&mut self, t: &'a Trait, is_static: bool, script: usize, class: i32, fqn: &[Dotted]) {
        let Some((assigned, method)) = self.cd.assigned.iter().enumerate().find_map(|(i, (p, a))| std::ptr::eq(*p, t).then_some((i, a.method))) else { return };
        if self.declaration_initializers.contains(assigned) {
            return;
        }
        let name = self.names().name_with_ns(t.name, true);
        let owner_is_static = class >= 0 && is_static;
        let owner = self.trait_owner(t, owner_is_static, script, class, method);
        let command = self.cd.assigned[assigned].1.command.clone();
        self.declaration_initializers.record(assigned, script, class, owner_is_static, name, method, owner, command);
        if holds_new_function(&self.cd.assigned[assigned].1.value) {
            let mut req = MethodReq::new(method);
            req.is_static = is_static;
            req.script_index = script as i32;
            req.class_index = class;
            req.fqn = fqn.to_vec();
            // The value was extracted from the initializer method's conversion, but which of
            // its (possibly several) instances produced it is not provable here — the record
            // keeps the method-level root only, never a guessed occurrence linkage.
            inspection::with_root_in_flight(None, || print_moved_value(self.ctx, &req, &self.cd.assigned[assigned].1.value));
        }
    }

    /// The trait's exact owner with its ordinal in the owner's trait vector, proven by pointer
    /// identity against the ABC's own vectors; `Partial` when the trait is not found, so no
    /// position is ever claimed without evidence.
    fn trait_owner(&self, t: &Trait, is_static: bool, script: usize, class: i32, method: usize) -> Owner {
        let abc = self.abc();
        let vec: &Vec<Trait> = if class < 0 {
            &abc.scripts[script].traits
        } else if is_static {
            &abc.classes[class as usize].traits
        } else {
            &abc.instances[class as usize].traits
        };
        match vec.iter().position(|x| std::ptr::eq(x, t)) {
            Some(ordinal) => Owner::Trait(super::inspection::TraitOwner { script, class, ordinal, is_static }),
            None => Owner::Partial { script, class, method },
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn trait_to_string(&mut self, t: &'a Trait, is_static: bool, script: usize, class: i32, w: &mut Writer, fqn: &mut Vec<Dotted>, inside_interface: bool) {
        match t.data {
            TraitData::Class { class: ci, .. } => self.class_to_string(t, ci, script, w, fqn),
            TraitData::Method { method, .. } | TraitData::Getter { method, .. } | TraitData::Setter { method, .. } => self.method_to_string(t, method, is_static, script, class, w, fqn, inside_interface),
            TraitData::Function { method, .. } => self.function_to_string(t, method, is_static, script, class, w, fqn, inside_interface),
            TraitData::Slot { .. } | TraitData::Const { .. } => {
                if self.inspect {
                    self.record_declaration_initializer(t, is_static, script, class, fqn);
                }
                let cd = self.cd.clone();
                slot_to_string(self.ctx, &cd, t, is_static, class, w, fqn, inside_interface);
            }
        }
    }

    fn class_header(&self, ci: usize, w: &mut Writer, fqn: &[Dotted]) {
        let abc = self.abc();
        let inst = &abc.instances[ci];
        let names = self.ctx.names();
        let mut modifiers = ns_prefix(names.ns_kind(self.own_ns(inst.name)));
        if modifiers == "private" {
            modifiers = String::new();
        }
        if !modifiers.is_empty() {
            modifiers.push(' ');
        }
        if inst.flags & instance_flags::FINAL != 0 {
            modifiers.push_str("final ");
        }
        let iface = inst.flags & instance_flags::INTERFACE != 0;
        if !iface && inst.flags & instance_flags::SEALED == 0 {
            modifiers.push_str("dynamic ");
        }
        w.append_no_hilight(&format!("{modifiers}{}", if iface { "interface " } else { "class " }));
        w.special(&names.name(inst.name, &[], false, true));
        if inst.flags & instance_flags::NON_NULLABLE != 0 {
            w.append_no_hilight("!");
        }
        if inst.super_name > 0 {
            let parent = names.name(inst.super_name, fqn, false, true);
            if parent != "Object" {
                w.append_no_hilight(" extends ");
                w.special(&parent);
            }
        }
        if !inst.interfaces.is_empty() {
            w.append_no_hilight(if iface { " extends " } else { " implements " });
            for (i, &x) in inst.interfaces.iter().enumerate() {
                if i > 0 {
                    w.append(", ");
                }
                w.special(&names.name(x, fqn, false, true));
            }
        }
    }

    fn class_to_string(&mut self, t: &'a Trait, ci: usize, script: usize, w: &mut Writer, fqn: &mut Vec<Dotted>) {
        let abc = self.abc();
        let inst = &abc.instances[ci];
        let class = &abc.classes[ci];
        let iface = inst.flags & instance_flags::INTERFACE != 0;
        if let Some(d) = self.ctx.doc.as_ref().filter(|_| !self.ctx.cfg.pcode) {
            if d.name == self.names().name_with_ns(inst.name, false).raw() {
                let rate = if (d.frame_rate - d.frame_rate.round()).abs() < 0.001 { format!("{}", d.frame_rate.round() as i64) } else { format!("{}", d.frame_rate) };
                let bg = d.background.as_ref().map(|b| format!(", backgroundColor=\"{b}\"")).unwrap_or_default();
                w.append_no_hilight(&format!("[SWF(width=\"{}\", height=\"{}\"{bg}, frameRate=\"{rate}\")]", d.width, d.height)).new_line();
            }
        }
        metadata(self.ctx, t, w);
        if let Some(lines) = self.ctx.embeds.get(&self.names().name_with_ns(inst.name, false).raw()) {
            for l in lines {
                w.append_no_hilight(l).new_line();
            }
        }
        self.class_header(ci, w, fqn);
        w.start_block();
        let mut first = true;
        let has_cinit = self.has_body(class.cinit);
        w.append("");
        w.new_line();
        let c = ci as i32;
        self.traits_to_string(&class.traits, &mut first, &[Kind::Slot], true, script, c, w, fqn, &[], iface);
        if has_cinit && !self.class_init_empty.get(&ci).copied().unwrap_or(true) {
            if !first {
                w.new_line();
            }
            first = false;
            let mut req = self.req(class.cinit, true, script, c, fqn, Vec::new());
            req.init_traits = Some(&class.traits);
            req.initializer = TRAIT_CLASS_INITIALIZER;
            // Both initializers print with TraitClass's own class index, -1 here.
            self.print_body(&req, -1, w);
        }
        let ignored = self.fla_ignored.get(&ci).cloned().unwrap_or_default();
        self.traits_to_string(&inst.traits, &mut first, &[Kind::Slot], false, script, c, w, fqn, &ignored, iface);
        if !iface {
            if !first {
                w.new_line();
            }
            first = false;
            w.append_no_hilight("public ");
            w.append_no_hilight("function ");
            w.append_no_hilight(&self.names().name(inst.name, &[], false, true));
            w.append_no_hilight("(");
            method::param_str(self.ctx, inst.iinit, fqn, w);
            w.append_no_hilight(")");
            w.start_block();
            if self.has_body(inst.iinit) {
                let mut req = self.req(inst.iinit, false, script, c, fqn, Vec::new());
                req.init_traits = Some(&inst.traits);
                req.initializer = TRAIT_INSTANCE_INITIALIZER;
                self.print_body(&req, -1, w);
            }
            w.end_block().new_line();
        }
        self.traits_to_string(&class.traits, &mut first, &[Kind::Class, Kind::Function, Kind::Method], true, script, c, w, fqn, &[], iface);
        self.traits_to_string(&inst.traits, &mut first, &[Kind::Class, Kind::Function, Kind::Method], false, script, c, w, fqn, &ignored, iface);
        if first {
            w.new_line();
        }
        w.end_block();
        w.new_line();
    }

    /// `Trait.isVisible` with `handleSkinPartsAutomatically`: Flex's generated `skinParts`
    /// getter and `_skinParts` slot are left out.
    fn is_visible(&self, t: &Trait, is_static: bool) -> bool {
        let names = self.names();
        let name = names.name(t.name, &[], true, true);
        let ns_kind = names.simple_ns_kind(t.name);
        match t.data {
            TraitData::Getter { method, .. } if name == "skinParts" => {
                let mi = &self.abc().methods[method];
                !(mi.param_types.is_empty() && names.name_with_ns(mi.return_type, true).raw() == "Object" && ns_kind == ns_kind::PROTECTED)
            }
            TraitData::Slot { .. } if is_static && name == "_skinParts" => ns_kind != ns_kind::PRIVATE,
            _ => true,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn traits_to_string(&mut self, traits: &'a [Trait], first: &mut bool, kinds: &[Kind], is_static: bool, script: usize, class: i32, w: &mut Writer, fqn: &mut Vec<Dotted>, ignored: &[String], inside_interface: bool) {
        for t in traits {
            if !kinds.contains(&Kind::of(t)) {
                continue;
            }
            if !self.is_visible(t, is_static) {
                continue;
            }
            if ignored.contains(&self.names().name(t.name, &[], false, false)) {
                continue;
            }
            if Kind::of(t) == Kind::Slot && is_static && self.cd.get(t).is_some() {
                continue;
            }
            if !*first {
                w.new_line();
            }
            *first = false;
            self.trait_to_string(t, is_static, script, class, w, fqn, inside_interface);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn method_to_string(&mut self, t: &'a Trait, mi: usize, is_static: bool, script: usize, class: i32, w: &mut Writer, fqn: &mut Vec<Dotted>, inside_interface: bool) {
        let abc = self.abc();
        metadata(self.ctx, t, w);
        let add = match t.data {
            TraitData::Getter { .. } => "get ",
            TraitData::Setter { .. } => "set ",
            _ => "",
        };
        modifiers(self.ctx, t, is_static, inside_interface, class, w);
        if abc.methods[mi].flags & method_flags::EXPLICIT != 0 {
            w.append_no_hilight("native ");
        }
        w.special(&format!("function {add}"));
        w.special(&self.names().name(t.name, &[], false, true));
        w.append_no_hilight("(");
        method::param_str(self.ctx, mi, fqn, w);
        w.append_no_hilight(") : ");
        w.special(&method::return_type_str(self.ctx, mi, fqn));
        if self.is_interface(class) || !self.has_body(mi) {
            w.append_no_hilight(";");
        } else {
            w.start_block();
            if self.ctx.cfg.pcode {
                // The trait header leaves the writer indented one level deeper.
                write_lines(w, &crate::abc::pcode::trait_header_pcode(abc, t));
                w.indent();
            }
            let req = self.req(mi, is_static, script, class, fqn, Vec::new());
            self.print_body(&req, class, w);
            w.end_block();
        }
        w.new_line();
    }

    #[allow(clippy::too_many_arguments)]
    fn function_to_string(&mut self, t: &'a Trait, mi: usize, is_static: bool, script: usize, class: i32, w: &mut Writer, fqn: &mut Vec<Dotted>, inside_interface: bool) {
        metadata(self.ctx, t, w);
        if !self.has_body(mi) {
            w.append_no_hilight("native ");
        }
        modifiers(self.ctx, t, is_static, inside_interface, class, w);
        w.special("function ");
        w.special(&self.names().name(t.name, fqn, false, true));
        w.append_no_hilight("(");
        method::param_str(self.ctx, mi, fqn, w);
        w.append_no_hilight(") : ");
        w.special(&method::return_type_str(self.ctx, mi, fqn));
        w.start_block();
        if self.has_body(mi) {
            let req = self.req(mi, is_static, script, class, fqn, Vec::new());
            self.print_body(&req, class, w);
        }
        w.end_block();
        w.new_line();
    }

    // Imports.

    fn find_custom_ns_uri(&self, uri: &str) -> Option<Dotted> {
        self.ctx.index.as_ref()?.ns_value_to_name(uri)
    }

    #[allow(clippy::too_many_arguments)]
    fn parse_ns(&self, custom: &Option<String>, ns_index: usize, ignore: &Option<Dotted>, name: &str, dtype: u8, deps: &mut Deps, uses: &mut Vec<String>) {
        let names = self.names();
        let kind = names.ns_kind(ns_index);
        let raw = names.ns_raw_name(ns_index);
        let name = if name.is_empty() { "*" } else { name };
        if kind == ns_kind::NAMESPACE || kind == ns_kind::PACKAGE_INTERNAL {
            if let Some(nsimport) = self.find_custom_ns_uri(&raw) {
                if nsimport == Dotted::new(&["-"]) {
                    return;
                }
                let last = nsimport.last().to_string();
                if !uses.contains(&last) {
                    uses.push(last);
                }
                if !nsimport.is_empty() {
                    let dep = Dep { id: nsimport.clone(), ty: DEP_NAMESPACE };
                    if (ignore.is_none() || nsimport.without_last() != *ignore.as_ref().unwrap()) && !deps.contains(&dep) {
                        deps.push(dep);
                    }
                    let _ = custom;
                    return;
                }
            }
        }
        if dtype == DEP_NAMESPACE || kind != ns_kind::PACKAGE {
            return;
        }
        let id = Dotted::parse_no_suffix(&raw).add_with_suffix(name);
        let dep = Dep { id: id.clone(), ty: dtype };
        if !deps.contains(&dep) {
            if id.without_last() == Dotted::new(&["__AS3__", "vec"]) {
                return;
            }
            deps.push(dep);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn parse_mn(&self, custom: &Option<String>, mn: usize, ignore: &Option<Dotted>, fqn: &[Dotted], dtype: u8, deps: &mut Deps, uses: &mut Vec<String>) {
        let Some(m) = self.mn(mn) else { return };
        if let Multiname::TypeName { name, params } = m {
            if *name != 0 {
                self.parse_mn(custom, *name, ignore, fqn, dtype, deps, uses);
            }
            for &p in params {
                if p != 0 {
                    self.parse_mn(custom, p, ignore, fqn, dtype, deps, uses);
                }
            }
            return;
        }
        let names = self.names();
        let name = names.name(mn, fqn, true, true);
        if let Multiname::QName { ns, .. } = m {
            if *ns != 0 && !self.ctx.display_ns.contains(&mn) {
                self.parse_ns(custom, *ns, ignore, &name, dtype, deps, uses);
            }
        }
        if let Some(set) = names.ns_set(mn) {
            let single = set.len() == 1;
            for &n in set {
                self.parse_ns(custom, n, ignore, if single { &name } else { "" }, dtype, deps, uses);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn trait_deps(&self, t: &Trait, script: usize, class: i32, is_static: bool, custom: &Option<String>, deps: &mut Deps, ignore: &Option<Dotted>, uses: &mut Vec<String>) {
        let names = self.names();
        let pkg = names.simple_ns_name(t.name);
        let base = |me: &Self, custom: &Option<String>, ignore: &Option<Dotted>, deps: &mut Deps, uses: &mut Vec<String>| {
            let mut c = custom.clone();
            if c.is_none() && names.simple_ns_kind(t.name) == ns_kind::NAMESPACE {
                c = names.simple_ns_name(t.name).map(|d| d.raw());
            }
            me.parse_mn(&c, t.name, ignore, &[], DEP_NAMESPACE, deps, uses);
        };
        let own_custom = || {
            let mut c = custom.clone();
            if c.is_none() && names.simple_ns_kind(t.name) == ns_kind::NAMESPACE {
                c = names.simple_ns_name(t.name).map(|d| d.raw());
            }
            c
        };
        match t.data {
            TraitData::Method { method, .. } | TraitData::Getter { method, .. } | TraitData::Setter { method, .. } => {
                let ig = if ignore.is_none() { pkg.clone() } else { ignore.clone() };
                base(self, custom, &ig, deps, uses);
                self.method_deps(method, script, class, is_static, &own_custom(), &ig, &mut Vec::new(), deps, uses);
            }
            TraitData::Function { method, .. } => {
                let ig = if ignore.is_none() { pkg.clone() } else { ignore.clone() };
                base(self, custom, &ig, deps, uses);
                self.method_deps(method, script, class, false, custom, &ig, &mut Vec::new(), deps, uses);
            }
            TraitData::Slot { type_name, .. } | TraitData::Const { type_name, .. } => {
                let ig = if ignore.is_none() { pkg.clone() } else { ignore.clone() };
                base(self, custom, &ig, deps, uses);
                self.parse_mn(custom, type_name, &pkg, &[], DEP_SIGNATURE, deps, uses);
            }
            TraitData::Class { class: ci, .. } => {
                let ig = if ignore.is_none() { pkg.clone() } else { ignore.clone() };
                base(self, custom, &ig, deps, uses);
                let abc = self.abc();
                let inst = &abc.instances[ci];
                let cls = &abc.classes[ci];
                let ins_ns = self.own_ns(inst.name);
                let package = Some(if ins_ns == 0 { Dotted::default() } else { names.ns_name(ins_ns) });
                if inst.super_name > 0 {
                    self.parse_mn(custom, inst.super_name, &package, &[], DEP_INHERITANCE, deps, uses);
                }
                for &i in &inst.interfaces {
                    self.parse_mn(custom, i, &package, &[], DEP_INHERITANCE, deps, uses);
                }
                for st in &cls.traits {
                    self.trait_deps(st, script, ci as i32, true, custom, deps, &package, uses);
                }
                self.method_deps(cls.cinit, script, ci as i32, true, custom, &package, &mut Vec::new(), deps, uses);
                for it in &inst.traits {
                    self.trait_deps(it, script, ci as i32, false, custom, deps, &package, uses);
                }
                self.method_deps(inst.iinit, script, ci as i32, false, custom, &package, &mut Vec::new(), deps, uses);
            }
        }
    }

    fn prepared(&self, method: usize, script: usize, class: i32, is_static: bool) -> Option<Code> {
        let body = self.abc().body(method)?;
        Some(method::prepare_code(self.ctx, body, self.ctx.cfg.deobfuscate, method, is_static, script as i32, class))
    }

    #[allow(clippy::too_many_arguments)]
    fn method_deps(&self, method: usize, script: usize, class: i32, is_static: bool, custom: &Option<String>, ignore: &Option<Dotted>, visited: &mut Vec<usize>, deps: &mut Deps, uses: &mut Vec<String>) {
        let abc = self.abc();
        let Some(mi) = abc.methods.get(method) else { return };
        visited.push(method);
        if mi.return_type != 0 {
            self.parse_mn(custom, mi.return_type, ignore, &[], DEP_SIGNATURE, deps, uses);
        }
        for &t in &mi.param_types {
            if t != 0 {
                self.parse_mn(custom, t, ignore, &[], DEP_SIGNATURE, deps, uses);
            }
        }
        let Some(body) = abc.body(method) else { return };
        let Some(code) = self.prepared(method, script, class, is_static) else { return };
        for t in &body.traits {
            self.trait_deps(t, script, class, is_static, custom, deps, ignore, uses);
        }
        for e in &code.exceptions {
            self.parse_mn(custom, e.type_name, ignore, &[], DEP_EXPRESSION, deps, uses);
        }
        let ins = &code.ins;
        let last_new_class = ins.iter().rposition(|i| i.code == op::NEWCLASS).map_or(-1, |p| p as i64);
        let has_new_class = last_new_class >= 0;
        let mut was_new_class = false;
        let mut prev: Option<usize> = None;
        for (i, x) in ins.iter().enumerate() {
            if class == -1 && has_new_class && !was_new_class {
                if x.code == op::NEWCLASS {
                    was_new_class = true;
                }
                continue;
            }
            if x.code == op::GETLEX && (i as i64) < last_new_class {
                continue;
            }
            if matches!(x.name, "li8" | "li16" | "li32" | "lf32" | "lf64" | "si8" | "si16" | "si32" | "sf32" | "sf64" | "sxi1" | "sxi8" | "sxi16") {
                push_dep(deps, Dep { id: Dotted::new(&["avm2", "intrinsics", "memory", x.name]), ty: DEP_EXPRESSION });
            }
            if x.code == op::NEWFUNCTION {
                let m = x.op(0) as usize;
                if m != method && !visited.contains(&m) {
                    self.method_deps(m, script, class, is_static, custom, ignore, visited, deps, uses);
                }
            }
            let ml = |mn: usize| matches!(self.mn(mn), Some(Multiname::MultinameL { attr: false, .. }));
            if x.code == op::CONSTRUCTPROP && ml(x.op(0) as usize) {
                deps.push(Dep { id: Dotted::new(&["flash", "utils", "getDefinitionByName"]), ty: DEP_NAMESPACE });
            }
            if x.code == op::CONSTRUCT {
                if let Some(p) = prev.map(|p| &ins[p]) {
                    if p.code == op::GETPROPERTY && ml(p.op(0) as usize) {
                        deps.push(Dep { id: Dotted::new(&["flash", "utils", "getDefinitionByName"]), ty: DEP_NAMESPACE });
                    }
                }
            }
            if x.code == op::CALLPROPERTY && class > -1 && followed_by_set_local(ins, i) {
                if let Some(p) = prev {
                    self.call_property_return_deps(script, class, &ins[p], x, custom, ignore, deps, uses);
                }
            }
            if class > -1 && x.name == "getouterscope" && x.op(0) > 0 {
                if let Some(idx) = &self.ctx.index {
                    let cname = self.names().name_with_ns(abc.instances[class as usize].name, true);
                    let mut chain = idx.ancestors(&cname, index::script_package(self.ctx, script as i32));
                    chain.reverse();
                    if (x.op(0) as usize) < 1 + chain.len() {
                        push_dep(deps, Dep { id: chain[x.op(0) as usize - 1].clone(), ty: DEP_EXPRESSION });
                    }
                }
            }
            for (k, kind) in x.kinds.iter().enumerate() {
                if matches!(kind, Operand::MultinameIndex) {
                    let m = x.op(k) as usize;
                    if m < abc.constants.multinames.len() {
                        self.parse_mn(custom, m, ignore, &[], DEP_EXPRESSION, deps, uses);
                    }
                }
            }
            prev = Some(i);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn call_property_return_deps(&self, script: usize, class: i32, prev: &super::code::Ins, call: &super::code::Ins, custom: &Option<String>, ignore: &Option<Dotted>, deps: &mut Deps, uses: &mut Vec<String>) {
        let _ = (script, custom, uses);
        if prev.code != op::GETLEX && prev.code != op::GETPROPERTY {
            return;
        }
        let rmn = prev.op(0) as usize;
        if self.mn(rmn).is_none() {
            return;
        }
        let names = self.names();
        let rname = names.name(rmn, &[], true, true);
        if rname.is_empty() {
            return;
        }
        let cur = ty_dotted(names.name_with_ns(self.abc().instances[class as usize].name, true));
        let mut rt = index::find_property_type(self.ctx, &cur, &rname, self.own_ns(rmn), true, true, true).map(|p| p.ty).unwrap_or_else(unbounded);
        if is_unbounded(&rt) || is_unknown(&rt) {
            rt = index::mn_type(self.ctx, rmn);
        }
        if is_unbounded(&rt) || is_unknown(&rt) {
            return;
        }
        let mut lookup = rt.clone();
        if let K::ApplyType { obj, .. } = &rt.borrow().k {
            lookup = obj.clone();
        }
        if !matches!(lookup.borrow().k, K::Type { .. }) || is_unknown(&lookup) {
            return;
        }
        let cmn = call.op(0) as usize;
        if self.mn(cmn).is_none() {
            return;
        }
        let pname = names.name(cmn, &[], true, true);
        if pname.is_empty() {
            return;
        }
        let ct = index::find_property_type(self.ctx, &lookup, &pname, 0, true, true, true).map(|p| p.call_ty).unwrap_or_else(unbounded);
        type_deps(&ct, ignore, deps);
    }

    #[allow(clippy::too_many_arguments)]
    fn write_imports(&self, traits: &[&Trait], method: i64, script: usize, class: i32, is_static: bool, ignore: Option<Dotted>, w: &mut Writer, fqn: &mut Vec<Dotted>) -> bool {
        let abc = self.abc();
        let names = self.names();
        let idx = self.ctx.index.clone();
        let names_in_package: Vec<String> = match (&idx, &ignore) {
            (Some(i), Some(p)) => i.names_in_package(p),
            _ => Vec::new(),
        };
        let mut script_names: Vec<String> = Vec::new();
        for st in &abc.scripts[script].traits {
            if let TraitData::Class { class: ci, .. } = st.data {
                let inst = &abc.instances[ci];
                for t in inst.traits.iter().chain(abc.classes[ci].traits.iter()) {
                    script_names.push(names.name(t.name, &[], true, true));
                }
                if inst.super_name != 0 {
                    if let Some(i) = &idx {
                        script_names.extend(i.inherited_trait_names(&names.name_with_ns(inst.super_name, true), index::script_package(self.ctx, script as i32)));
                    }
                }
            } else {
                script_names.push(names.name(st.name, &[], true, true));
            }
        }
        let mut seen = FxHashSet::default();
        script_names.retain(|n| seen.insert(n.clone()));
        let mut deps = Deps::default();
        let mut uses: Vec<String> = Vec::new();
        let mut custom: Option<String> = None;
        for t in traits {
            if names.simple_ns_kind(t.name) == ns_kind::NAMESPACE {
                custom = names.simple_ns_name(t.name).map(|d| d.raw());
            }
            self.trait_deps(t, script, class, is_static, &custom, &mut deps, &ignore, &mut uses);
        }
        let from_traits: Vec<Dotted> = deps.iter().map(|d| d.id.clone()).collect();
        if method != -1 {
            let m = method as usize;
            self.method_deps(m, script, class, is_static, &custom, &ignore, &mut Vec::new(), &mut deps, &mut uses);
            let mut nf = Deps::default();
            if let Some(code) = self.prepared(m, script, class, is_static) {
                let mut visited = Vec::new();
                for x in &code.ins {
                    if x.code == op::NEWFUNCTION {
                        let f = x.op(0) as usize;
                        if f != m && !visited.contains(&f) {
                            self.method_deps(f, script, class, is_static, &custom, &ignore, &mut visited, &mut nf, &mut uses);
                        }
                    }
                }
            }
            let from_nf: Vec<Dotted> = nf.iter().map(|d| d.id.clone()).collect();
            let defined: Vec<Dotted> = abc.scripts[script].traits.iter().filter(|st| is_package_kind(names.simple_ns_kind(st.name))).map(|st| names.name_with_ns(st.name, true)).collect();
            let (from_traits, from_nf): (FxHashSet<&Dotted>, FxHashSet<&Dotted>) = (from_traits.iter().collect(), from_nf.iter().collect());
            deps.retain(|d| !(defined.contains(&d.id) && !from_traits.contains(&d.id) && !from_nf.contains(&d.id)));
        }
        let mut imports: Vec<Dotted> = Vec::new();
        let mut import_ids: FxHashSet<&Dotted> = FxHashSet::default();
        for d in deps.iter() {
            if import_ids.insert(&d.id) && !BUILT_IN_CLASSES.contains(&d.id.raw().as_str()) {
                imports.push(d.id.clone());
            }
        }
        let packages: Vec<Dotted> = abc.scripts[script].traits.iter().filter(|st| is_package_kind(names.simple_ns_kind(st.name))).map(|st| names.simple_ns_name(st.name).unwrap_or_default()).collect();
        imports.retain(|i| !(i.last() == "*" && packages.contains(&i.without_last())));
        let mut imported: Vec<String> = BUILT_IN_CLASSES.iter().map(|s| s.to_string()).collect();
        imported.extend(names_in_package);
        imported.extend(script_names);
        for imp in &imports {
            if imp.last() == "*" {
                if Some(imp.without_last()) == ignore {
                    continue;
                }
                if let Some(i) = &idx {
                    imported.extend(i.package_objects(&imp.without_last()));
                }
            }
        }
        let all: FxHashSet<Dotted> = imports.iter().cloned().collect();
        imports.retain(|i| i.last() == "*" || !all.contains(&i.without_last().add("*", "")));
        if let Some(ig) = &ignore {
            if !ig.is_empty() {
                imports.retain(|i| i.without_last() != *ig);
            }
        }
        for imp in &imports {
            imported.push(imp.last().to_string());
        }
        let mut unique: Vec<String> = Vec::new();
        {
            let mut seen: FxHashSet<&str> = FxHashSet::default();
            let mut keep = Vec::with_capacity(imported.len());
            for n in &imported {
                keep.push(seen.insert(n.as_str()));
            }
            for (n, k) in imported.into_iter().zip(keep) {
                if k {
                    unique.push(n);
                } else {
                    fqn.push(Dotted::parse_with_suffix(&n));
                }
            }
        }
        imports.sort_by_key(|a| a.raw());
        let mut has_import = false;
        for imp in &imports {
            if imp.len() > 1 {
                w.append_no_hilight("import ");
                w.append_no_hilight(&imp.without_last().printable(&self.ctx.ids));
                w.append_no_hilight(".");
                if imp.last() == "*" {
                    w.append_no_hilight("*");
                } else {
                    w.special(&self.ctx.ids.print(imp.last()));
                }
                w.append_no_hilight(";").new_line();
                has_import = true;
            }
        }
        let has_use = !uses.is_empty();
        if has_use {
            if has_import {
                w.new_line();
            }
            for u in &uses {
                w.append_no_hilight(&format!("use namespace {u};")).new_line();
            }
        }
        if has_import || has_use {
            w.new_line();
        }
        has_import || has_use
    }
}

fn type_deps(t: &It, ignore: &Option<Dotted>, deps: &mut Deps) {
    if is_unbounded(t) || is_unknown(t) {
        return;
    }
    let k = t.borrow().k.clone();
    match k {
        K::ApplyType { obj, params } => {
            type_deps(&obj, ignore, deps);
            for p in params.borrow().iter() {
                type_deps(p, ignore, deps);
            }
        }
        K::Type { full, .. } => {
            if full.is_empty() || (full.last() == "*" && full.len() <= 1) || full.without_last() == Dotted::new(&["__AS3__", "vec"]) {
                return;
            }
            let dep = Dep { id: full.clone(), ty: DEP_EXPRESSION };
            if (ignore.is_none() || full.without_last() != *ignore.as_ref().unwrap()) && !deps.contains(&dep) {
                deps.push(dep);
            }
        }
        _ => {}
    }
}

fn followed_by_set_local(code: &[super::code::Ins], at: usize) -> bool {
    for x in &code[at + 1..] {
        if matches!(x.code, op::DEBUGLINE | op::DEBUGFILE | op::DEBUG) {
            continue;
        }
        return x.set_local_reg().is_some();
    }
    false
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Slot,
    Class,
    Function,
    Method,
}

impl Kind {
    fn of(t: &Trait) -> Kind {
        match t.data {
            TraitData::Slot { .. } | TraitData::Const { .. } => Kind::Slot,
            TraitData::Class { .. } => Kind::Class,
            TraitData::Function { .. } => Kind::Function,
            _ => Kind::Method,
        }
    }
}

fn ns_prefix(kind: u8) -> String {
    match kind {
        ns_kind::NAMESPACE => "",
        ns_kind::PRIVATE => "private",
        ns_kind::PACKAGE => "public",
        ns_kind::PACKAGE_INTERNAL => "internal",
        ns_kind::PROTECTED => "protected",
        ns_kind::EXPLICIT => "explicit",
        ns_kind::STATIC_PROTECTED => "protected",
        _ => "?",
    }
    .into()
}

/// `findCustomNsOfMultiname`, keeping Java's null.
fn custom_ns_of(ctx: &Ctx, mn: usize) -> Option<Dotted> {
    let names = ctx.names();
    let kind = names.simple_ns_kind(mn);
    if kind != ns_kind::NAMESPACE && kind != ns_kind::PACKAGE_INTERNAL {
        return None;
    }
    let name = names.simple_ns_name(mn).unwrap_or_default().raw();
    if name == "http://adobe.com/AS3/2006/builtin" {
        return Some(Dotted::new(&["AS3"]));
    }
    ctx.custom_ns.get(&name).cloned()
}

fn is_namespace_value(t: &Trait) -> bool {
    match t.data {
        TraitData::Slot { value: Some(v), .. } | TraitData::Const { value: Some(v), .. } => matches!(v.kind, 0x08 | 0x16 | 0x17 | 0x18 | 0x19 | 0x1a | 0x05),
        _ => false,
    }
}

/// `Trait.getModifiers`.
fn modifiers(ctx: &Ctx, t: &Trait, is_static: bool, inside_interface: bool, class: i32, w: &mut Writer) {
    let abc = ctx.abc;
    let names = ctx.names();
    if t.attrs & trait_attr::FINAL != 0 && !is_static {
        w.append_no_hilight("final ");
    }
    if t.attrs & trait_attr::OVERRIDE != 0 {
        w.append_no_hilight("override ");
    }
    if t.name != 0 {
        let dc = custom_ns_of(ctx, t.name);
        let nsname = dc.as_ref().map(|d| d.last().to_string());
        let mut kind = names.simple_ns_kind(t.name);
        if inside_interface {
        } else if kind == ns_kind::NAMESPACE && nsname.is_none() {
            w.append("\u{a7}\u{a7}namespace(\"");
            w.append(&crate::abc::names::escape_as(&names.simple_ns_name(t.name).unwrap_or_default().raw()));
            w.append("\") ");
        } else if let (Some(_), Some(n)) = (&dc, &nsname) {
            let id = ctx.ids.print(n);
            if !id.is_empty() {
                w.special(&id).append_no_hilight(" ");
            }
        } else if kind != 0 {
            if kind == ns_kind::PRIVATE {
                let this_ns = match abc.constants.multinames.get(t.name) {
                    Some(Multiname::QName { ns, .. }) => *ns,
                    _ => 0,
                };
                if class == -1 {
                    kind = ns_kind::PACKAGE_INTERNAL;
                } else {
                    let cn = abc.instances[class as usize].name;
                    let class_ns = match abc.constants.multinames.get(cn) {
                        Some(Multiname::QName { ns, .. }) => *ns,
                        _ => 0,
                    };
                    if class_ns == this_ns {
                        kind = ns_kind::PACKAGE_INTERNAL;
                    }
                }
            }
            if !(class == -1 && kind == ns_kind::PACKAGE_INTERNAL) {
                let p = ns_prefix(kind);
                if !p.is_empty() {
                    w.append_no_hilight(&p).append_no_hilight(" ");
                }
            }
        }
    }
    if is_static && class > -1 && !is_namespace_value(t) {
        w.append_no_hilight("static ");
    }
}

/// `Trait.getMetaData`.
fn metadata(ctx: &Ctx, t: &Trait, w: &mut Writer) {
    let abc = ctx.abc;
    for &m in &t.metadata {
        let Some(md) = abc.metadata.get(m) else { continue };
        let name = abc.str(md.name);
        let keys: Vec<&str> = md.keys.iter().map(|&k| abc.str(k)).collect();
        if classify_metadata(name, &keys) == MetadataKind::CompilerLocation {
            continue;
        }
        w.append("[").append(&ctx.ids.print(name));
        if !md.keys.is_empty() {
            w.append("(");
            let mut seen: Vec<String> = Vec::new();
            let mut pairs: Vec<(String, String)> = Vec::new();
            for (k, v) in md.keys.iter().zip(md.values.iter()) {
                let key = abc.str(*k).to_string();
                let val = abc.str(*v).to_string();
                match seen.iter().position(|x| *x == key) {
                    Some(p) => pairs[p].1 = val,
                    None => {
                        seen.push(key.clone());
                        pairs.push((key, val));
                    }
                }
            }
            for (i, (k, v)) in pairs.iter().enumerate() {
                if i > 0 {
                    w.append(",");
                }
                if !k.is_empty() {
                    w.append(&ctx.ids.print(k)).append("=");
                }
                w.append("\"").append(&crate::abc::names::escape_as(v)).append("\"");
            }
            w.append(")");
        }
        w.append("]");
        w.new_line();
    }
}

fn value_str_len(t: &Trait) -> Option<crate::abc::ValueKind> {
    match t.data {
        TraitData::Slot { value, .. } | TraitData::Const { value, .. } => value.filter(|v| v.kind != 0),
        _ => None,
    }
}

/// `TraitSlotConst.toString`.
#[allow(clippy::too_many_arguments)]
fn slot_to_string(ctx: &Ctx, cd: &ConvertData, t: &Trait, is_static: bool, class: i32, w: &mut Writer, fqn: &[Dotted], inside_interface: bool) {
    let abc = ctx.abc;
    let names = ctx.names();
    metadata(ctx, t, w);
    let mut show = true;
    if class == -1 && t.name != 0 {
        match abc.constants.multinames.get(t.name) {
            Some(Multiname::QName { ns, .. }) if *ns != 0 => {
                if !is_package_kind(names.ns_kind(*ns)) {
                    show = false;
                }
            }
            _ => show = false,
        }
    }
    if show {
        modifiers(ctx, t, is_static, inside_interface, class, w);
    }
    let assigned = cd.get(t).cloned();
    let value_ld = |method: usize| {
        let mut ld = LocalData::new(ctx);
        ld.fqn = fqn.to_vec();
        ld.class_index = class;
        ld.call_stack = vec![method];
        ld.instance_initializer = !is_static && class >= 0;
        ld
    };
    if let Some(a) = &assigned {
        if is::new_function(&a.value) {
            super::print::ts(&a.value, w, &value_ld(a.method));
            return;
        }
    }
    let (type_name, is_const) = match t.data {
        TraitData::Slot { type_name, .. } => (type_name, false),
        TraitData::Const { type_name, .. } => (type_name, true),
        _ => (0, false),
    };
    let mut type_str = if type_name > 0 { names.name(type_name, fqn, false, true) } else { "*".into() };
    type_str = format!(":{type_str}");
    let mut kw = if is_const { "const" } else { "var" };
    if value_str_len(t).is_some() && type_name == 0 && is_namespace_value(t) {
        kw = "namespace";
        type_str = String::new();
    }
    w.special(&format!("{kw} "));
    w.special(&names.name(t.name, &[], false, true));
    w.special(&type_str);
    let has_value = assigned.is_some()
        || match value_str_len(t) {
            Some(v) if v.kind == 0x08 => abc.constants.namespaces.get(v.index).is_none_or(|n| n.kind != ns_kind::PACKAGE_INTERNAL),
            Some(_) => true,
            None => false,
        };
    if has_value {
        w.append_no_hilight(" = ");
        match &assigned {
            Some(a) => super::print::ts(&a.value, w, &value_ld(a.method)),
            None => {
                if let Some(v) = value_str_len(t) {
                    w.special(&method::value_kind_str(ctx, &v));
                }
            }
        }
    }
    w.append_no_hilight(";").new_line();
}

/// `TraitSlotConstAVM2Item.appendTo`: a slot assigned in an initializer, printed as its declaration.
pub fn print_trait_slot_const(it: &It, w: &mut Writer, ld: &LocalData) {
    let (script, class, ti, is_static, initializer, method, value) = match &it.borrow().k {
        K::TraitSlotConst { script, class, trait_index, is_static, initializer, method, value } => (*script, *class, *trait_index, *is_static, *initializer, *method, value.clone()),
        _ => return,
    };
    let abc = ld.ctx.abc;
    let traits: Option<&Vec<Trait>> = if class < 0 {
        abc.scripts.get(script.max(0) as usize).map(|s| &s.traits)
    } else if is_static {
        abc.classes.get(class.max(0) as usize).map(|c| &c.traits)
    } else {
        abc.instances.get(class.max(0) as usize).map(|c| &c.traits)
    };
    let Some(t) = traits.and_then(|ts| ts.get(ti.max(0) as usize)) else { return };
    let Some(value) = value else { return };
    let mut cd = ConvertData::default();
    cd.assigned.push((t as *const Trait, method::Assigned { command: None, value, initializer, method }));
    let inside_interface = class > -1 && abc.instances.get(class as usize).is_some_and(|i| i.flags & instance_flags::INTERFACE != 0);
    slot_to_string(ld.ctx, &cd, t, is_static, class, w, &ld.fqn, inside_interface);
}

#[cfg(test)]
mod fallback_tests {
    use super::*;
    use crate::abc::decomp::ctx::Config;
    use crate::abc::{MethodBody, MethodInfo};

    fn add_method(abc: &mut Abc) -> usize {
        let m = abc.methods.len();
        abc.methods.push(MethodInfo { param_types: vec![], return_type: 0, name: 0, flags: 0, optional: vec![], param_names: vec![] });
        let b = abc.bodies.len();
        abc.bodies.push(MethodBody { method: m, max_stack: 3, max_regs: 2, init_scope_depth: 0, max_scope_depth: 1, code: vec![0x47], exceptions: vec![], traits: vec![] });
        abc.body_of.push(Some(b));
        m
    }

    fn assemble(abc: &mut Abc, m: usize, code: &str) {
        let text = crate::abc::pcode::method_pcode(abc, m);
        let start = text.find("      code\n").unwrap() + "      code\n".len();
        let end = text.find("      end ; code").unwrap();
        let text = format!("{}{code}\n{}", &text[..start], &text[end..]);
        crate::abc::asm::assemble_method(abc, m, None, &text).unwrap();
    }

    /// One script-level function whose body stores a closure; the script has a second method too.
    fn function_with_closure() -> (Abc, usize, usize) {
        let mut abc = Abc::parse(&Abc::empty().to_bytes()).unwrap();
        let f = add_method(&mut abc);
        let g = add_method(&mut abc);
        assemble(&mut abc, f, r#"getlocal0
pushscope
getlocal0
newfunction 1
setproperty QName(PackageNamespace(""),"h")
returnvoid"#);
        assemble(&mut abc, g, "getlocal0\npushscope\nreturnvoid");
        let ns = crate::abc::pool::ns(&mut abc, ns_kind::PACKAGE, "");
        let name = crate::abc::pool::qname(&mut abc, ns, "fn");
        abc.scripts.push(crate::abc::Script { init: f, traits: vec![Trait { name, attrs: 0, data: TraitData::Function { slot_id: 0, method: f }, metadata: vec![] }] });
        (abc, f, g)
    }

    /// `print_body` converts a body that the conversion pass skipped, into a null writer. In
    /// opt-in mode that null writer reports the closures of the converted body, so a fallback
    /// conversion (here forced by starting at `append_pack` with an empty `convs`) is not lost.
    /// Production pre-converts every root, so this path is defensive; the test pins that it keeps
    /// the hook contract if it ever runs.
    #[test]
    fn fallback_conversion_reports_its_closures() {
        let (abc, f, g) = function_with_closure();
        let ctx = Ctx::new(&abc, Config::default());
        let pack = Pack { script: 0, traits: vec![0], is_simple: false };
        let mut sp = Sp { ctx: &ctx, cd: ConvertData::default(), convs: FxHashMap::default(), class_init_empty: FxHashMap::default(), script_init_empty: true, fla_ignored: FxHashMap::default(), inspect: true, declaration_initializers: DeclarationInitializerLog::default() };
        assert!(sp.convs.is_empty(), "the conversion pass is deliberately skipped");
        let collector = ClosureCollector::start();
        sp.append_pack(&pack, &mut Writer::nul());
        let closures = collector.drain();
        assert!(matches!(sp.convs.get(&f), Some(Ok(_))), "print_body converted the skipped body");
        assert_eq!(closures.len(), 1, "the fallback conversion reported its closure: {closures_len}", closures_len = closures.len());
        assert_eq!(closures[0].method, g);
        assert_eq!(closures[0].root, f);
        assert_eq!(closures[0].parent, None);
        assert!(sp.inspect, "the opt-in flag is still the caller's to clear");
    }

    /// With a collector active, default printing must still report nothing: it never asks for a
    /// closure scope and never records a declaration initializer.
    #[test]
    fn default_printing_reports_nothing() {
        let (abc, _, _) = function_with_closure();
        let ctx = Ctx::new(&abc, Config::default());
        let pack = Pack { script: 0, traits: vec![0], is_simple: false };
        let mut sp = Sp { ctx: &ctx, cd: ConvertData::default(), convs: FxHashMap::default(), class_init_empty: FxHashMap::default(), script_init_empty: true, fla_ignored: FxHashMap::default(), inspect: false, declaration_initializers: DeclarationInitializerLog::default() };
        let collector = ClosureCollector::start();
        sp.convert_pack(&pack);
        sp.append_pack(&pack, &mut Writer::nul());
        let closures = collector.drain();
        assert!(closures.is_empty(), "default printing must not report closures");
        assert!(sp.declaration_initializers.values.is_empty(), "default printing must not record declaration initializers");
    }

    /// A script whose initializer assigns each package slot a scalar through `setslot` on the
    /// global object: the same shape `initializer_slots` moves out of the converted list.
    fn scalar_slot_script(count: usize) -> (Abc, usize) {
        let mut abc = Abc::parse(&Abc::empty().to_bytes()).unwrap();
        let init = add_method(&mut abc);
        let mut code = String::from("getlocal0\npushscope\n");
        for i in 0..count {
            code.push_str(&format!("getglobalscope\npushbyte {}\nsetslot {}\n", i + 1, i));
        }
        code.push_str("returnvoid");
        assemble(&mut abc, init, &code);
        let kinds = [ns_kind::PACKAGE, ns_kind::PACKAGE_INTERNAL];
        let mut traits = Vec::new();
        for i in 0..count {
            let ns = crate::abc::pool::ns(&mut abc, kinds[i], &format!("pkg{i}"));
            let name = crate::abc::pool::qname(&mut abc, ns, &format!("slot{i}"));
            traits.push(Trait { name, attrs: 0, data: TraitData::Slot { slot_id: i, type_name: 0, value: None }, metadata: vec![] });
        }
        abc.scripts.push(crate::abc::Script { init, traits });
        (abc, init)
    }

    /// In a multi-definition script the initializer converts in the trailing pack with no traits,
    /// so no declaration of that pack reaches `trait_to_string`; the extraction must still report
    /// the moved scalar values, and their borrowed values must be the extracted expressions.
    #[test]
    fn trailing_pack_reports_moved_scalar_declaration_initializers() {
        let (abc, init) = scalar_slot_script(2);
        let ctx = Ctx::new(&abc, Config::default());
        let pack = packs(&ctx, 0).into_iter().find(|p| p.traits.is_empty()).expect("the trailing script pack");
        let reported: Vec<(usize, i32, bool, Dotted, usize, bool)> = inspect_pack(&ctx, &pack, |ast| {
            ast.declaration_initializers().map(|d| (d.script, d.class, d.is_static, d.name.clone(), d.method, is::new_function(d.value))).collect()
        });
        assert_eq!(reported.len(), 2, "both moved package slot values: {reported:?}");
        assert_eq!(reported[0], (0, -1, false, Dotted::new(&["pkg0", "slot0"]), init, false));
        assert_eq!(reported[1], (0, -1, false, Dotted::new(&["pkg1", "slot1"]), init, false), "assignment order");
    }

    /// A single-definition script also renders the declaration; extraction and rendering must
    /// collapse to one record for one extracted assignment.
    #[test]
    fn declaration_initializer_is_reported_once_per_extracted_value() {
        let (abc, init) = scalar_slot_script(1);
        let ctx = Ctx::new(&abc, Config::default());
        let pack = packs(&ctx, 0).into_iter().find(|p| p.is_simple).expect("the simple script pack");
        assert_eq!(pack.traits, vec![0]);
        let reported: Vec<(i32, Dotted, usize, bool)> = inspect_pack(&ctx, &pack, |ast| {
            ast.declaration_initializers().map(|d| (d.class, d.name.clone(), d.method, is::new_function(d.value))).collect()
        });
        assert_eq!(reported, vec![(-1, Dotted::new(&["pkg0", "slot0"]), init, false)], "extraction and declaration rendering deduplicate");
    }

    /// A declaration value can print even when its initializer's conversion failed and left only
    /// a partial extraction record behind. The opt-in declaration fallback records it and prints
    /// it into an inspecting writer, so the closure is still reported under the initializer root.
    #[test]
    fn failed_initializer_declaration_still_reports_its_closures() {
        let (abc, init) = scalar_slot_script(1);
        let ctx = Ctx::new(&abc, Config::default());
        let mut sp = Sp { ctx: &ctx, cd: ConvertData::default(), convs: FxHashMap::default(), class_init_empty: FxHashMap::default(), script_init_empty: true, fla_ignored: FxHashMap::default(), inspect: true, declaration_initializers: DeclarationInitializerLog::default() };
        sp.convs.insert(init, Err("simulated conversion failure".into()));
        let value = bare(
            K::NewFunction { name: "f".into(), path: "f".into(), is_static: false, script: 0, class: -1, method: init, scope: Vec::new() },
            prec::PRIMARY,
        );
        let trait_ptr = &abc.scripts[0].traits[0] as *const Trait;
        sp.cd.assigned.push((trait_ptr, method::Assigned { command: None, value, initializer: TRAIT_SCRIPT_INITIALIZER, method: init }));
        let collector = ClosureCollector::start();
        sp.record_declaration_initializer(&abc.scripts[0].traits[0], false, 0, -1, &[]);
        let closures = collector.drain();
        assert_eq!(sp.declaration_initializers.values.len(), 1, "the partial extraction value is still observed");
        assert_eq!(closures.len(), 1, "the declaration print converted the moved closure: {closures_len}", closures_len = closures.len());
        assert_eq!(closures[0].method, init);
        assert_eq!(closures[0].root, init);
    }

    /// `scalar_slot_script` whose first slot gets a closure reading an embed-form name: printing
    /// that closure body is what allocates in the identifier pool during the probe.
    fn closure_slot_script() -> (Abc, usize, usize) {
        let mut abc = Abc::parse(&Abc::empty().to_bytes()).unwrap();
        let init = add_method(&mut abc);
        let g = add_method(&mut abc);
        assemble(&mut abc, init, "getlocal0\npushscope\ngetglobalscope\nnewfunction 1\nsetslot 1\ngetglobalscope\npushbyte 0\nsetslot 2\nreturnvoid");
        assemble(&mut abc, g, "getlocal0\npushscope\ngetlocal0\ngetproperty QName(PackageNamespace(\"\"),\"Embed$9-1\")\nreturnvalue");
        let pkg = crate::abc::pool::ns(&mut abc, ns_kind::PACKAGE, "");
        let mut traits = Vec::new();
        for i in 0..2 {
            let name = crate::abc::pool::qname(&mut abc, pkg, &format!("slot{i}"));
            traits.push(Trait { name, attrs: 0, data: TraitData::Slot { slot_id: i, type_name: 0, value: None }, metadata: vec![] });
        }
        abc.scripts.push(crate::abc::Script { init, traits });
        (abc, init, g)
    }

    /// The probe print of a moved initializer value runs on a throwaway writer, but printing
    /// still resolves names through the shared `ctx.ids`. The probe must leave the pool exactly
    /// as it found it: an embed identifier allocated here would reorder later allocations, so
    /// pack paths computed after this pack would diverge from the mainline output.
    #[test]
    fn probe_print_of_moved_value_leaves_the_ident_pool_unchanged() {
        let (abc, init, g) = closure_slot_script();
        let ctx = Ctx::new(&abc, Config::default());
        let before = ctx.ids.renamed();
        assert!(before.is_empty());
        let pack = packs(&ctx, 0).into_iter().find(|p| p.traits.is_empty()).expect("the trailing script pack");
        let (closures, moved) = inspect_pack(&ctx, &pack, |ast| {
            let summaries: Vec<(usize, usize)> = ast.closures().iter().map(|c| (c.method, c.root)).collect();
            (summaries, ast.declaration_initializers().count())
        });
        assert_eq!(moved, 1, "the closure-holding slot value is reported as a moved declaration initializer");
        assert_eq!(closures.len(), 1, "the probe converted the moved closure");
        assert_eq!(closures[0], (g, init), "the closure is reported under the initializer root");
        assert_eq!(ctx.ids.renamed(), before, "the probe print must not allocate pooled identifiers");
    }

    /// Only the affected conversion changes state, and the diagnostic is emitted once.
    #[test]
    fn body_states_reports_print_panic_for_a_panicked_root_print() {
        let ok = crate::abc::decomp::item::empty_list();
        let instance = |method: usize, result: Result<Converted, String>, events: Vec<inspection::PassEvent>| BodyInstance {
            id: 0,
            owner: Owner::Script { script: 0 },
            method,
            result: Some(result),
            events,
        };
        // One conversion of a shared method panicked during printing.
        let panicked = instance(7, Ok(Converted { items: ok.clone(), local_reg_names: Default::default() }), vec![]);
        let healthy = BodyInstance { id: 1, owner: Owner::Script { script: 1 }, ..panicked.clone() };
        let ast = PackAst {
            convs: &FxHashMap::default(),
            order: Vec::new(),
            class_init_empty: &FxHashMap::default(),
            script_init_empty: false,
            closures: &[],
            counts: Default::default(),
            bodies: &[panicked, healthy],
            events: &[],
            print_panics: &[7],
            root_print_panics: &[0],
            cd: &ConvertData::default(),
            declaration_initializers: &[],
            absence_trustworthy: true,
            ctx: None,
        };
        assert!(matches!(ast.body_states().next().expect("the instance").1, BodyState::PrintPanic), "a root print panic is visible as PrintPanic, not Ok");
        assert_eq!(ast.body_states().nth(1).unwrap().1, BodyState::Ok);
        assert_eq!(ast.diagnostics().iter().filter(|d| d.method == 7 && d.kind == DiagnosticKind::PrintPanic).count(), 1);
    }

    /// Degradation outranks the print panic, and a failed conversion is untouched: the panic
    /// only reclassifies a clean `Ok` instance.
    #[test]
    fn body_states_keeps_degradation_and_failure_over_print_panic() {
        let ok = crate::abc::decomp::item::empty_list();
        let degraded = BodyInstance { id: 1, owner: Owner::Script { script: 0 }, method: 8, result: Some(Ok(Converted { items: ok, local_reg_names: Default::default() })), events: vec![inspection::PassEvent::CfgFallbackEmpty { method: 8 }] };
        let failed = BodyInstance { id: 2, owner: Owner::Script { script: 0 }, method: 9, result: Some(Err("decompilation failed".into())), events: vec![] };
        let ast = PackAst {
            convs: &FxHashMap::default(),
            order: Vec::new(),
            class_init_empty: &FxHashMap::default(),
            script_init_empty: false,
            closures: &[],
            counts: Default::default(),
            bodies: &[degraded, failed],
            events: &[],
            print_panics: &[8, 9],
            root_print_panics: &[1, 2],
            cd: &ConvertData::default(),
            declaration_initializers: &[],
            absence_trustworthy: true,
            ctx: None,
        };
        let states: Vec<(usize, BodyState)> = ast.body_states().map(|(b, s)| (b.method, s)).collect();
        assert!(matches!(states.iter().find(|(m, _)| *m == 8).map(|(_, s)| s), Some(BodyState::CfgFallbackEmpty)), "degradation outranks the print panic: {states:?}");
        assert!(matches!(states.iter().find(|(m, _)| *m == 9).map(|(_, s)| s), Some(BodyState::Failed { timeout: false })), "a failed conversion is not reclassified by its print panic: {states:?}");
    }
}
