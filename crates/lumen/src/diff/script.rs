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
use super::line_diff::{diff_lines, diff_lines_by_key};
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

/// The stable pairing identity of a registration. Generated `frame<N>` handlers are renamed
/// whenever their frame moves (`frame30` -> `frame64`), so they pair by body fingerprint;
/// every other handler pairs by its unchanged method name, which keeps a rename of a
/// custom handler a semantic difference rather than a shift.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum FrameIdentity {
    Body([u8; 32]),
    Named(String),
}

impl FrameIdentity {
    fn of(registration: &script_index::FrameRegistration) -> Self {
        match (generated_frame_method(&registration.method), registration.body_hash) {
            (true, Some(hash)) => Self::Body(hash),
            _ => Self::Named(registration.method.clone()),
        }
    }
}

/// `frame` followed by at least one ASCII digit: the handler name Flash generates for a
/// timeline frame script, which a rebuild renumbers when the frame moves.
fn generated_frame_method(name: &str) -> bool {
    name.strip_prefix("frame")
        .is_some_and(|digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()))
}

/// Pairs the frame-event registrations of two readable packs: a handler with the same
/// identity on both sides whose one-based frame index moved becomes a shift; handlers added
/// or removed, ambiguous repeated registrations, or a degraded side (`FrameEvents::None`)
/// produce nothing. Pure and symmetric: swapping the sides mirrors every shift. `old_rate`/
/// `new_rate` are the two sides' root frame rates in 8.8 fixed point.
fn frame_event_shifts(
    old: Option<&script_index::Registrations>,
    new: Option<&script_index::Registrations>,
    old_rate: u16,
    new_rate: u16,
) -> Vec<super::FrameEventShift> {
    let (Some(old), Some(new)) = (old, new) else {
        return Vec::new();
    };
    let rate = (old_rate != 0 && old_rate == new_rate).then_some(old_rate);
    let mut shifts = Vec::new();
    for (prefix, old_class) in old {
        let Some(new_class) = new.get(prefix) else {
            continue;
        };
        let old_groups = group_by_identity(&old_class.registrations);
        let new_groups = group_by_identity(&new_class.registrations);
        for (identity, old_registrations) in &old_groups {
            let Some(new_registrations) = new_groups.get(identity) else {
                continue;
            };
            // Strict one-to-one pairing: a repeated registration on either side is
            // ambiguous (two handlers may share one body), so it asserts nothing.
            if old_registrations.len() != 1 || new_registrations.len() != 1 {
                continue;
            }
            let (a, b) = (old_registrations[0], new_registrations[0]);
            if a.frame == b.frame {
                continue;
            }
            shifts.push(super::FrameEventShift {
                class: old_class.name.clone(),
                method: display_label(a, b),
                old_frame: a.frame,
                new_frame: b.frame,
                root_frame_rate: rate,
            });
        }
    }
    shifts.sort();
    shifts
}

fn group_by_identity(registrations: &[script_index::FrameRegistration]) -> BTreeMap<FrameIdentity, Vec<&script_index::FrameRegistration>> {
    let mut groups: BTreeMap<FrameIdentity, Vec<&script_index::FrameRegistration>> = BTreeMap::new();
    for registration in registrations {
        groups.entry(FrameIdentity::of(registration)).or_default().push(registration);
    }
    groups
}

/// The name shown for a shift: the shared event label when the two handler bodies name the
/// same event, the unchanged handler name when it survived the rebuild, or the old -> new
/// handler names when the rebuild renamed it.
fn display_label(a: &script_index::FrameRegistration, b: &script_index::FrameRegistration) -> String {
    if let (Some(left), Some(right)) = (&a.event_label, &b.event_label) {
        if left == right {
            return left.clone();
        }
    }
    if a.method == b.method {
        return a.method.clone();
    }
    format!("{} -> {}", a.method, b.method)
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
        // An added or removed script is reported as one `ScriptChange::Added`/`Removed` entry
        // whose body is only ever rendered into that entry's hunks. Without hunks the request
        // buys nothing, so the pack is not decompiled or disassembled at all.
        if !opts.include_hunks && matches!(pair, AlignedAs3::Added(_) | AlignedAs3::Removed(_)) {
            continue;
        }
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
        structure_cosmetic: usize,
        units: Vec<(Option<UnitOwned>, Option<UnitOwned>, BodyChange)>,
        frame_shifts: Vec<super::FrameEventShift>,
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
        let (structure, structure_cosmetic) = structure_changes(a_pack, b_pack, opts);
        // A renamed pack participates: the pairing keys on class and handler local names,
        // which a rebuild keeps stable across a rename of the script key itself. Only a
        // fully readable pair of frame-event maps asserts shifts; the root frame rates
        // (8.8 fixed point) decide whether the shift lines carry the approximate-seconds
        // note.
        let shifts = frame_event_shifts(
            a_pack.map(|p| &p.frame_events).and_then(|e| e.registrations()),
            b_pack.map(|p| &p.frame_events).and_then(|e| e.registrations()),
            old.frame_rate_8_8(),
            new.frame_rate_8_8(),
        );
        tasks.push(PairTask { pair, structure, structure_cosmetic, units, frame_shifts: shifts });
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
        let structure_cosmetic = task.structure_cosmetic;
        let frame_shifts = task.frame_shifts;
        let change = match task.pair {
            AlignedAs3::SamePair(_)
                if structure.is_empty()
                    && units.is_empty()
                    && frame_shifts.is_empty()
                    && (structure_cosmetic == 0 || !opts.show_cosmetic) =>
            {
                return PairOutcome {
                    diff: None,
                    cosmetic_suppressed: cosmetic_suppressed + structure_cosmetic,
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
            cosmetic_suppressed: cosmetic_suppressed + structure_cosmetic,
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
            record(sd.key, sd.language, sd.change, sd.frame_event_shifts, report);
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
    /// (`is_compiler_position_metadata_drift`); folded unless `--strict` reports it raw.
    metadata_drift: bool,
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
            body.metadata_drift = !opts.strict && is_compiler_position_metadata_drift(&a.metadata, &b.metadata);
            let declaration_changed = a.signature != b.signature
                || (a.metadata != b.metadata && !body.metadata_drift)
                || a.has_body != b.has_body;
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
            if !declaration_changed && (!body.raw || body.normalized == Some(false)) && !body.metadata_drift {
                plan.cosmetic += usize::from(body.raw);
                continue;
            }
        }
        plan.units.push(PlannedUnit { key: key.clone(), body });
    }
    plan
}

/// One parsed `{name} keys=[..] values=[..]` entry of the rendered trait metadata text.
#[derive(Debug, PartialEq, Eq)]
struct MetadataEntry<'a> {
    name: &'a str,
    keys: Vec<&'a str>,
    values: Vec<&'a str>,
}

/// Splits the rendered metadata text (joined entries of `{name} keys={keys:?} values={values:?}`)
/// into entries. List items are rendered pool strings (an escaped quoted literal, `null`, or
/// `UnknownString(N)`). Anything that does not fit that shape parses as `None`, and every
/// caller treats unparsable text as semantic.
fn parse_metadata_entries(text: &str) -> Option<Vec<MetadataEntry<'_>>> {
    let mut entries = Vec::new();
    let mut rest = text;
    while !rest.is_empty() {
        let (name, after) = rest.split_once(" keys=[")?;
        let (keys, after) = scan_string_list(after)?;
        let after = after.strip_prefix(" values=[")?;
        let (values, after) = scan_string_list(after)?;
        entries.push(MetadataEntry { name, keys, values });
        rest = if after.is_empty() { after } else { after.strip_prefix(' ')? };
    }
    Some(entries)
}

/// Scans one rendered `Debug` string list *after its opening bracket*, returning the raw item
/// tokens and the remainder. Tokens are compared verbatim by the caller: the rendering is
/// injective (each token kind and escape is unambiguous), so raw token equality is exactly
/// parsed-value equality.
fn scan_string_list(mut rest: &str) -> Option<(Vec<&str>, &str)> {
    let mut items = Vec::new();
    if let Some(after) = rest.strip_prefix(']') {
        return Some((items, after));
    }
    loop {
        let (item, after) = scan_pool_text(rest)?;
        items.push(item);
        if let Some(next) = after.strip_prefix(',') {
            rest = next.strip_prefix(' ')?;
        } else {
            return Some((items, after.strip_prefix(']')?));
        }
    }
}

/// Scans one rendered pool-string token: a quoted `escape_as` literal (escapes are ASCII, so
/// a byte scan cannot split a multi-byte character or miss the closing quote), the implicit
/// `null`, or `UnknownString(N)` for an out-of-bounds index.
fn scan_pool_text(rest: &str) -> Option<(&str, &str)> {
    if let Some(after) = rest.strip_prefix('"') {
        let bytes = after.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            match bytes[i] {
                b'\\' => i += 2,
                b'"' => return Some((&rest[..i + 2], &after[i + 1..])),
                _ => i += 1,
            }
        }
        None
    } else if let Some(after) = rest.strip_prefix("null") {
        Some((&rest[..4], after))
    } else if let Some(after) = rest.strip_prefix("UnknownString(") {
        let end = after.find(')')? + 1;
        Some((&rest[..rest.len() - after.len() + end], &after[end..]))
    } else {
        None
    }
}

/// Resolves one rendered pool-string token back to its text. The rendering is two layers:
/// `escape_as` quotes every pool string (and escapes `\` and `"` inside), and the key/value
/// lists wrap those literals in `Debug` quotes. `null` decodes to the empty text. `None`
/// means the token could not be cleanly decoded, which every caller treats as semantic.
fn unquote_pool_text(token: &str) -> Option<String> {
    if token == "null" {
        return Some(String::new());
    }
    let body = token.strip_prefix('"')?.strip_suffix('"')?;
    // A Debug-wrapped literal starts and ends with an escaped quote; the bare escape_as
    // rendering used for the entry name does not.
    let inner = if body.starts_with("\\\"") && body.ends_with("\\\"") {
        body.strip_prefix("\\\"")?.strip_suffix("\\\"")?
    } else {
        body
    };
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => match chars.next()? {
                '\\' => out.push('\\'),
                '"' => out.push('"'),
                // Any other escape cannot be inverted cheaply here.
                _ => return None,
            },
            '"' => return None,
            c => out.push(c),
        }
    }
    Some(out)
}

/// Whether two rendered trait-metadata texts differ only by compiler position noise: both
/// sides hold the same compiler-location entries (`classify_metadata`), under the same name
/// and keys, and only the value strings differ. Entry adds/removes, other names or keys,
/// mixed metadata, and unparsable text stay fully semantic. The check is a pure equality
/// comparison, so old/new results mirror.
pub(super) fn is_compiler_position_metadata_drift(old: &str, new: &str) -> bool {
    let (Some(old), Some(new)) = (parse_metadata_entries(old), parse_metadata_entries(new)) else {
        return false;
    };
    if old.len() != new.len() {
        return false;
    }
    let mut drifted = false;
    for (a, b) in old.iter().zip(&new) {
        if a.name != b.name || a.keys != b.keys {
            return false;
        }
        // Both sides agree here, so one decode per field suffices; an undecodable name or
        // key leaves the entry semantic.
        let Some(name) = unquote_pool_text(a.name) else {
            return false;
        };
        let keys: Option<Vec<String>> = a.keys.iter().map(|k| unquote_pool_text(k)).collect();
        let Some(keys) = keys else {
            return false;
        };
        let key_refs: Vec<&str> = keys.iter().map(String::as_str).collect();
        if !crate::abc::metadata::classify_metadata(&name, &key_refs).is_compiler_location() {
            return false;
        }
        drifted |= a.values != b.values;
    }
    drifted
}

fn structure_changes(
    a: Option<&PackEntry>,
    b: Option<&PackEntry>,
    opts: &DiffOptions,
) -> (Vec<FieldChange>, usize) {
    let a_map = a.map(|pack| &pack.structure);
    let b_map = b.map(|pack| &pack.structure);
    let keys: BTreeSet<_> = a_map.into_iter().chain(b_map).flat_map(BTreeMap::keys).collect();
    let mut fields = Vec::new();
    let mut cosmetic = 0usize;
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
        // Cosmetic structure drift is folded per mode: dropped (counted cosmetic) by default,
        // kept annotated under --show-cosmetic, verbatim under --strict. One-sided entries
        // (added/removed metadata or a field appearing on one side only) never match.
        let is_cosmetic = old.zip(new).is_some_and(|(o, n)| is_cosmetic_structure_change(key, o, n, a, b));
        if is_cosmetic {
            if opts.strict {
                fields.push(field(key));
            } else if opts.show_cosmetic {
                fields.push(field(&format!("{key} (cosmetic)")));
            } else {
                cosmetic += 1;
            }
        } else {
            fields.push(field(key));
        }
    }
    (fields, cosmetic)
}

/// Whether a one-sided-matched structure pair is layout noise: compiler position metadata
/// drift, an instance slot id that merely moved with the declaration order, or the same
/// exact integer default spelled in another number domain.
fn is_cosmetic_structure_change(
    key: &str,
    old: &str,
    new: &str,
    a: Option<&PackEntry>,
    b: Option<&PackEntry>,
) -> bool {
    if key.ends_with(" metadata") && is_compiler_position_metadata_drift(old, new) {
        return true;
    }
    let is_instance_slot = a.is_some_and(|pack| pack.instance_slot_keys.contains(key))
        && b.is_some_and(|pack| pack.instance_slot_keys.contains(key));
    if is_instance_slot && is_slot_renumber_only(old, new) {
        return true;
    }
    is_numeric_default_equiv(old, new, is_instance_slot)
}

/// Two rendered slot/const diagnostics whose initializer is the same integer value written
/// in two number domains (`double(<bits>)` vs `Integer(...)`/`UInteger(...)`), with an
/// identical declared type. A non-integral, negative zero, NaN, or inexact `double` never
/// matches, so a real default change still surfaces. `allow_slot_renumber` lets an instance
/// field whose automatic id moved in the same edit still fold; a missing id on either side,
/// or a static/script slot (where the id is part of the layout contract), never does.
fn is_numeric_default_equiv(old: &str, new: &str, allow_slot_renumber: bool) -> bool {
    let (Some((old_prefix, old_value)), Some((new_prefix, new_value))) =
        (old.rsplit_once(" = "), new.rsplit_once(" = "))
    else {
        return false;
    };
    if old_prefix != new_prefix {
        return false;
    }
    let (old_token, old_slot) = split_slot_suffix(old_value);
    let (new_token, new_slot) = split_slot_suffix(new_value);
    if old_slot != new_slot {
        let both_carry_ids = old_slot.is_some() && new_slot.is_some();
        if !(allow_slot_renumber && both_carry_ids) {
            return false;
        }
    }
    match (integer_value(old_token), integer_value(new_token)) {
        (Some(a), Some(b)) => a == b,
        _ => false,
    }
}

fn split_slot_suffix(value: &str) -> (&str, Option<&str>) {
    match value.rsplit_once(" [slot ") {
        Some((head, tail))
            if tail
                .strip_suffix(']')
                .is_some_and(|digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())) =>
        {
            (head, Some(tail))
        }
        _ => (value, None),
    }
}

/// The exact integer a rendered default token denotes, when it denotes one: integer-pool
/// literals directly, and finite integral `double` bit patterns that round-trip through f64.
fn integer_value(token: &str) -> Option<i128> {
    if let Some(inner) = token.strip_prefix("Integer(").and_then(|rest| rest.strip_suffix(')')) {
        return inner.parse::<i64>().ok().map(i128::from);
    }
    if let Some(inner) = token.strip_prefix("UInteger(").and_then(|rest| rest.strip_suffix(')')) {
        return inner.parse::<u64>().ok().map(i128::from);
    }
    let inner = token.strip_prefix("double(")?.strip_suffix(')')?;
    let bits = u64::from_str_radix(inner, 16).ok()?;
    let value = f64::from_bits(bits);
    if !value.is_finite() || value.fract() != 0.0 || (value == 0.0 && value.is_sign_negative()) {
        return None;
    }
    if value < i64::MIN as f64 || value > i64::MAX as f64 {
        return None;
    }
    let exact = value as i128;
    ((exact as f64) == value).then_some(exact)
}

/// Two rendered slot diagnostics that differ only by their trailing ` [slot N]` id: the
/// surrounding type/default text is identical and both sides carry an id, but the ids
/// differ. A missing id (one side has no `[slot ...]` suffix) is a real layout difference.
fn is_slot_renumber_only(old: &str, new: &str) -> bool {
    let (old_prefix, Some(old_id)) = split_slot_suffix(old) else {
        return false;
    };
    let (new_prefix, Some(new_id)) = split_slot_suffix(new) else {
        return false;
    };
    old_prefix == new_prefix && old_id != new_id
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
            let metadata = a.metadata != b.metadata && !change.metadata_drift;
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
            } else if change.metadata_drift && !opts.strict {
                // Pure compiler position metadata drift on an otherwise identical unit.
                if !opts.show_cosmetic {
                    *cosmetic_suppressed += 1;
                    return None;
                }
                SemanticVerdict::CosmeticOnly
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
            .is_some_and(|(a, b)| a.source(true) == b.source(true) && change.raw && !change.metadata_drift);
    let semantic_pcode_only = !opts.strict
        && body_changed
        && old
            .zip(new)
            .is_some_and(|(a, b)| a.source(false) == b.source(false));
    let kinds: Vec<CodeViewKind> = if opts.script_mode == ScriptMode::Auto && cosmetic && degradation.is_none() && change.metadata_drift {
        // Position metadata drift shows in the declaration line itself; a p-code view of an
        // identical body would render an empty hunk.
        vec![CodeViewKind::As]
    } else {
        match opts.script_mode {
            ScriptMode::As => vec![CodeViewKind::As],
            ScriptMode::Pcode => vec![pcode],
            ScriptMode::Both => vec![CodeViewKind::As, pcode],
            ScriptMode::Auto if degradation.is_some() || needs_raw_view => vec![pcode],
            ScriptMode::Auto if semantic_pcode_only => vec![CodeViewKind::NormalizedPcode],
            ScriptMode::Auto => vec![CodeViewKind::As],
        }
    };
    let fallback = if opts.script_mode == ScriptMode::Auto && cosmetic && degradation.is_none() && change.metadata_drift {
        None
    } else if opts.script_mode == ScriptMode::Auto {
        match kinds.first() {
            Some(CodeViewKind::As) => None,
            _ => degradation,
        }
    } else {
        None
    };
    *fallback_to_pcode += usize::from(fallback.is_some());
    if !opts.include_hunks {
        // Verdict-only run (`--format stat` / `json-stat`): the counts and the flow above are
        // untouched, but no source text is rendered or diffed.
        return Some(UnitDiff { name, verdict, views: Vec::new() });
    }
    let views = kinds
        .into_iter()
        .map(|kind| {
            let raw_source = opts.strict || cosmetic;
            let a = old.map_or_else(Vec::new, |unit| unit.lines(kind, raw_source));
            let b = new.map_or_else(Vec::new, |unit| unit.lines(kind, raw_source));
            // The default semantic view folds the same `this.` receiver and standalone update
            // spellings the verdict already ignores, so a hunk inside a method that also has
            // a real change shows only the real change. Strict/cosmetic modes and p-code
            // views keep the raw lines.
            let fold = (kind == CodeViewKind::As
                && !opts.strict
                && !opts.semantic_strict
                && !opts.show_cosmetic
                && !a.is_empty()
                && !b.is_empty())
                .then(|| {
                    let mut shadowed = old.map_or_else(BTreeSet::new, |unit| declared_identifiers(unit.signature, &a));
                    if let Some(unit) = new {
                        shadowed.extend(declared_identifiers(unit.signature, &b));
                    }
                    (canonical_lines(&a, &shadowed), canonical_lines(&b, &shadowed))
                });
            let (sim_a, sim_b): (&Vec<String>, &Vec<String>) = match fold.as_ref() {
                Some((old_keys, new_keys)) => (old_keys, new_keys),
                None => (&a, &b),
            };
            let pcode_similarity_bps = if kind == CodeViewKind::As && sim_a != sim_b && !sim_a.is_empty() && !sim_b.is_empty() {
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
            let mut hunks = match fold.as_ref() {
                Some((old_keys, new_keys)) => {
                    diff_lines_by_key(&a, &b, old_keys, new_keys, opts.context_lines, None)
                }
                None => diff_lines(&a, &b, opts.context_lines, None),
            };
            if fold.is_some() && hunks.is_empty() && a != b {
                // The keys folded every line while the text still differs (for example two
                // spellings of one update): never hide that, fall back to the raw alignment.
                hunks = diff_lines(&a, &b, opts.context_lines, None);
            }
            CodeViewDiff {
                kind,
                fallback,
                pcode_similarity_bps,
                hunks,
            }
        })
        .collect();
    Some(UnitDiff { name, verdict, views })
}

fn pack_hunks(structure: Vec<FieldChange>, units: Vec<UnitDiff>, added: bool, opts: &DiffOptions) -> Vec<TextHunk> {
    if !opts.include_hunks {
        return Vec::new();
    }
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

fn record(key: String, language: ScriptLanguage, change: ScriptChange, frame_event_shifts: Vec<super::FrameEventShift>, report: &mut DiffReport) {
    match &change {
        ScriptChange::Added { .. } => report.summary.added += 1,
        ScriptChange::Removed { .. } => report.summary.removed += 1,
        ScriptChange::Modified { .. } => report.summary.modified += 1,
        ScriptChange::Renamed { .. } => report.summary.renamed += 1,
    }
    report.scripts.push(ScriptDiff { key, language, change, frame_event_shifts });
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
        let body = BodyChange {
            raw: ae.zip(be).is_some_and(|(a, b)| a.digest != b.digest),
            normalized: None,
            metadata_drift: false,
        };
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
                // AS2 frame events live in the timeline, not in `addFrameScript` calls.
                frame_event_shifts: Vec::new(),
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
            // AS2 frame events live in the timeline, not in `addFrameScript` calls, so
            // there is never anything to pair.
            record(sd.key, sd.language, sd.change, Vec::new(), report);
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
    if !ast_healthy
        || (a.source(false) != b.source(false)
            && !as_lines_eq_ignoring_this(
                a.signature,
                b.signature,
                a.source(false),
                b.source(false),
            ))
    {
        return false;
    }
    structural_eq(&a.code.normalized, &b.code.normalized)
}

/// Identifiers a method body declares locally: `var` bindings and every quoted parameter
/// name of the rendered signature (`("a": QName(...), "state": QName(...))`). Locals the
/// decompiler generates are `local<N>` and `param<N>`; the stripper keeps those names
/// untouched without listing them here.
fn declared_identifiers(signature: &str, lines: &[String]) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    // Parameter names are every `"<ident>":` in the signature (after the first one, the
    // following parameters are preceded by `, ` rather than `(`, so the scan is quote-based).
    let mut offset = 0;
    while let Some(index) = signature[offset..].find('"') {
        let start = offset + index;
        let after = &signature[start + 1..];
        let Some(end) = after.find('"') else {
            break;
        };
        let ident = &after[..end];
        let tail = after[end + 1..].trim_start();
        if tail.starts_with(':') && is_plain_identifier(ident) {
            names.insert(ident.to_owned());
        }
        offset = start + 1;
    }
    for line in lines {
        let mut rest = line.as_str();
        let mut previous: Option<char> = None;
        while let Some(ch) = rest.chars().next() {
            if rest.starts_with("//") || rest.starts_with("/*") {
                break;
            }
            if matches!(ch, '\'' | '"' | '§') {
                let mut escaped = false;
                let len = rest
                    .char_indices()
                    .skip(1)
                    .find_map(|(index, c)| {
                        let end = !escaped && c == ch;
                        escaped = !escaped && c == '\\';
                        end.then_some(index + c.len_utf8())
                    })
                    .unwrap_or(rest.len());
                rest = &rest[len..];
                previous = Some(ch);
                continue;
            }
            if ch.is_alphanumeric() || matches!(ch, '_' | '$') {
                let len = identifier_prefix(rest).len();
                let word = &rest[..len];
                let after = &rest[len..];
                let starts_token =
                    previous.is_none_or(|c| !(c.is_alphanumeric() || matches!(c, '_' | '$')));
                if word == "var" && starts_token {
                    let ident = identifier_prefix(after.trim_start());
                    if !ident.is_empty() {
                        names.insert(ident.to_owned());
                    }
                }
                rest = after;
                previous = word.chars().last();
                continue;
            }
            rest = &rest[ch.len_utf8()..];
            if !ch.is_whitespace() {
                previous = Some(ch);
            }
        }
    }
    names
}

fn identifier_prefix(text: &str) -> &str {
    text.find(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '$')))
        .map_or(text, |index| &text[..index])
}

fn is_plain_identifier(text: &str) -> bool {
    !text.is_empty() && text.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '$'))
}

fn is_generated_local(name: &str) -> bool {
    let digits = |suffix: &str| !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit());
    ["local", "param"]
        .iter()
        .any(|prefix| name.strip_prefix(prefix).is_some_and(digits))
}

/// Rewrites one rendered AS3 line for the implicit receiver: `this.<member>` becomes
/// `<member>` when the member is not a declared local or parameter (a shadowed name would
/// change meaning). String literals, comments, and `obj.this` are untouched, so the rewrite
/// stays textual, symmetric, and blind to formatting.
fn strip_implicit_this(line: &str, shadowed: &BTreeSet<String>) -> String {
    let mut out = String::with_capacity(line.len());
    let mut rest = line;
    let mut previous: Option<char> = None;
    let mut block_comment = false;
    while let Some(ch) = rest.chars().next() {
        if block_comment {
            let len = rest.find("*/").map_or(rest.len(), |index| index + 2);
            out.push_str(&rest[..len]);
            block_comment = len == rest.len();
            rest = &rest[len..];
            continue;
        }
        if rest.starts_with("//") {
            out.push_str(rest);
            break;
        }
        if rest.starts_with("/*") {
            out.push_str("/*");
            rest = &rest[2..];
            block_comment = true;
            continue;
        }
        if matches!(ch, '\'' | '"' | '§') {
            let mut escaped = false;
            let len = rest
                .char_indices()
                .skip(1)
                .find_map(|(index, c)| {
                    let end = !escaped && c == ch;
                    escaped = !escaped && c == '\\';
                    end.then_some(index + c.len_utf8())
                })
                .unwrap_or(rest.len());
            out.push_str(&rest[..len]);
            rest = &rest[len..];
            previous = Some(ch);
            continue;
        }
        if ch.is_alphanumeric() || matches!(ch, '_' | '$') {
            let len = identifier_prefix(rest).len();
            let word = &rest[..len];
            let after = &rest[len..];
            if word == "this" && previous != Some('.') {
                if let Some(after_dot) = after.strip_prefix('.') {
                    let ident_len = identifier_prefix(after_dot).len();
                    let ident = &after_dot[..ident_len];
                    if !ident.is_empty() && !is_generated_local(ident) && !shadowed.contains(ident) {
                        out.push_str(ident);
                        rest = &after_dot[ident_len..];
                        previous = ident.chars().last();
                        continue;
                    }
                }
            }
            out.push_str(word);
            rest = after;
            previous = word.chars().last().or(Some(ch));
            continue;
        }
        out.push(ch);
        rest = &rest[ch.len_utf8()..];
        if !ch.is_whitespace() {
            previous = Some(ch);
        }
    }
    out
}

/// The comparison keys of one rendered view: the implicit receiver folded and every
/// standalone update spelled as its canonical marker. Used only as alignment keys, never as
/// output text.
fn canonical_lines(lines: &[String], shadowed: &BTreeSet<String>) -> Vec<String> {
    lines
        .iter()
        .map(|line| canonicalize_update(&strip_implicit_this(line, shadowed)))
        .collect()
}

/// Symmetric AST-text equality modulo the implicit receiver. Declared locals/parameters are
/// collected from both signatures and both bodies, so a name that is shadowed anywhere is
/// never stripped.
///
/// Standalone `++x`/`x++`/`--x`/`x--`/`x += 1`/`x = x + 1` statements are canonicalized so
/// their prefix/postfix/compound spellings compare equal **at the same position**. The
/// comparison stays positional: that is what proves the bytecode order is unchanged (a
/// statement moved across a branch is a real difference, not cosmetic noise).
fn as_lines_eq_ignoring_this(a_signature: &str, b_signature: &str, a: &[String], b: &[String]) -> bool {
    if a.len() != b.len() || a.is_empty() {
        return false;
    }
    let mut shadowed = declared_identifiers(a_signature, a);
    shadowed.extend(declared_identifiers(b_signature, b));
    a.iter().zip(b).all(|(left, right)| {
        canonicalize_update(&strip_implicit_this(left, &shadowed))
            == canonicalize_update(&strip_implicit_this(right, &shadowed))
    })
}

/// Rewrites a standalone update statement to an order-independent marker:
/// `++x;`, `x++;`, `x += 1;`, `x = x + 1;` -> `inc(x)`; the decrement forms -> `dec(x)`.
/// Every other line is returned unchanged (including `y = x++;`, `if (x--)`, and indexed or
/// called l-values), so a value-consuming update is never folded.
fn canonicalize_update(line: &str) -> String {
    const MARK: char = '\u{1}';
    let indent_len = line.len() - line.trim_start().len();
    let indent = &line[..indent_len];
    let Some(inner) = line.trim_start().strip_suffix(';') else {
        return line.to_owned();
    };
    let inner = inner.trim();
    let marker = |kind: &str, lhs: &str| format!("{indent}{MARK}{kind}({lhs});");
    let inc = |lhs: &str| pure_lvalue(lhs).then(|| marker("inc", lhs));
    let dec = |lhs: &str| pure_lvalue(lhs).then(|| marker("dec", lhs));
    if let Some(lhs) = inner.strip_prefix("--").map(str::trim) {
        if let Some(canonical) = dec(lhs) {
            return canonical;
        }
    }
    if let Some(lhs) = inner.strip_suffix("--").map(str::trim) {
        if let Some(canonical) = dec(lhs) {
            return canonical;
        }
    }
    if let Some(lhs) = inner.strip_prefix("++").map(str::trim) {
        if let Some(canonical) = inc(lhs) {
            return canonical;
        }
    }
    if let Some(lhs) = inner.strip_suffix("++").map(str::trim) {
        if let Some(canonical) = inc(lhs) {
            return canonical;
        }
    }
    if let Some(lhs) = inner.strip_suffix("-= 1").map(str::trim) {
        if let Some(canonical) = dec(lhs) {
            return canonical;
        }
    }
    if let Some(lhs) = inner.strip_suffix("+= 1").map(str::trim) {
        if let Some(canonical) = inc(lhs) {
            return canonical;
        }
    }
    if let Some((left, right)) = inner.split_once(" = ") {
        let left = left.trim();
        if !pure_lvalue(left) {
            return line.to_owned();
        }
        let right = right.trim();
        if right.strip_suffix(" - 1").map(str::trim) == Some(left) {
            return marker("dec", left);
        }
        if right.strip_suffix(" + 1").map(str::trim) == Some(left) {
            return marker("inc", left);
        }
    }
    line.to_owned()
}

/// A plain member chain (`x`, `this.x`, `a.b.c`) that can be updated without a call or an
/// index expression: the only shapes whose prefix/postfix/compound spellings are the same
/// operation.
fn pure_lvalue(text: &str) -> bool {
    !text.is_empty()
        && text.split('.').all(|part| {
            let mut chars = part.chars();
            let starts = chars
                .next()
                .is_some_and(|c| c.is_alphabetic() || matches!(c, '_' | '$'));
            starts && chars.all(|c| c.is_alphanumeric() || matches!(c, '_' | '$'))
        })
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

#[cfg(test)]
mod frame_event_tests {
    use super::frame_event_shifts;
    use crate::diff::index::scripts::{FrameClassEvents, FrameRegistration, Registrations};
    use std::collections::BTreeMap;

    fn regs(pairs: &[(i32, &str)]) -> Registrations {
        let mut map: Registrations = BTreeMap::new();
        for (frame, class) in pairs {
            let entry = map.entry((*class).to_owned()).or_insert_with(|| FrameClassEvents {
                name: (*class).to_owned(),
                registrations: Vec::new(),
            });
            entry.registrations.push(FrameRegistration {
                frame: *frame,
                method: "onEnter".into(),
                body_hash: None,
                event_label: None,
            });
        }
        for class in map.values_mut() {
            class.registrations.sort();
        }
        map
    }

    fn generated(frame: i32, method: &str, hash: [u8; 32], label: Option<&str>) -> FrameRegistration {
        FrameRegistration {
            frame,
            method: method.into(),
            body_hash: Some(hash),
            event_label: label.map(str::to_owned),
        }
    }

    fn class(name: &str, registrations: Vec<FrameRegistration>) -> Registrations {
        let mut map: Registrations = BTreeMap::new();
        map.insert(String::new(), FrameClassEvents { name: name.into(), registrations });
        map
    }

    #[test]
    fn same_frame_registration_produces_no_shift() {
        let old = regs(&[(5, "Hero")]);
        let new = regs(&[(5, "Hero")]);
        assert!(frame_event_shifts(Some(&old), Some(&new), 6144, 6144).is_empty());
        assert!(frame_event_shifts(Some(&old), None, 6144, 6144).is_empty());
        assert!(frame_event_shifts(None, Some(&new), 6144, 6144).is_empty());
    }

    #[test]
    fn moved_frame_of_same_handler_is_a_shift() {
        let old = regs(&[(2, "Hero")]);
        let new = regs(&[(7, "Hero")]);
        assert_eq!(
            frame_event_shifts(Some(&old), Some(&new), 6144, 6144),
            vec![super::super::FrameEventShift { class: "Hero".into(), method: "onEnter".into(), old_frame: 2, new_frame: 7, root_frame_rate: Some(6144) }]
        );
    }

    #[test]
    fn shifts_mirror_when_sides_swap() {
        let old = regs(&[(2, "Hero"), (9, "Villain")]);
        let new = regs(&[(6, "Hero"), (1, "Villain")]);
        let forward = frame_event_shifts(Some(&old), Some(&new), 6144, 6144);
        let reverse = frame_event_shifts(Some(&new), Some(&old), 6144, 6144);
        assert_eq!(forward.len(), 2, "{forward:?}");
        assert_eq!(reverse.len(), 2, "{reverse:?}");
        for shift in &forward {
            assert!(
                reverse.iter().any(|r| r.class == shift.class && r.method == shift.method && r.old_frame == shift.new_frame && r.new_frame == shift.old_frame),
                "mirror of {shift:?} missing in {reverse:?}"
            );
        }
    }

    #[test]
    fn added_or_removed_handlers_produce_no_shift() {
        let old = regs(&[(2, "Hero")]);
        // The handler is only on the new side: an added registration, not a shift.
        let new = regs(&[(3, "Hero"), (8, "Extra")]);
        let shifts = frame_event_shifts(Some(&old), Some(&new), 6144, 6144);
        assert!(shifts.iter().all(|s| s.method == "onEnter" && s.class == "Hero"), "{shifts:?}");
    }

    #[test]
    fn duplicate_registrations_do_not_assert() {
        let old = regs(&[(2, "Hero"), (2, "Hero")]);
        let new = regs(&[(4, "Hero"), (4, "Hero")]);
        let shifts = frame_event_shifts(Some(&old), Some(&new), 6144, 6144);
        assert!(shifts.is_empty(), "a repeated registration is ambiguous: {shifts:?}");
    }

    #[test]
    fn generated_handlers_pair_by_body_across_a_rename() {
        // A rebuild that renumbers both the frames and the generated handler names: the
        // bodies are unchanged, so each handler pairs and its event label is shown.
        let old = class(
            "D_fla.attack_40",
            vec![
                generated(30, "frame30", [0x11; 32], Some("ATTACK_HIT")),
                generated(59, "frame59", [0x22; 32], Some("ATTACK_END")),
            ],
        );
        let new = class(
            "D奥古斯特_fla.元件1副本11_130",
            vec![
                generated(64, "frame64", [0x11; 32], Some("ATTACK_HIT")),
                generated(134, "frame134", [0x22; 32], Some("ATTACK_END")),
            ],
        );
        let shifts = frame_event_shifts(Some(&old), Some(&new), 6144, 6144);
        assert_eq!(shifts.len(), 2, "{shifts:?}");
        assert_eq!(shifts[0].class, "D_fla.attack_40", "the old side names the class");
        let hit = shifts.iter().find(|s| s.method == "ATTACK_HIT").expect("ATTACK_HIT shift");
        assert_eq!((hit.old_frame, hit.new_frame), (30, 64), "{shifts:?}");
        let end = shifts.iter().find(|s| s.method == "ATTACK_END").expect("ATTACK_END shift");
        assert_eq!((end.old_frame, end.new_frame), (59, 134), "{shifts:?}");
        let reverse = frame_event_shifts(Some(&new), Some(&old), 6144, 6144);
        assert_eq!(reverse.len(), 2, "{reverse:?}");
        assert_eq!(reverse[0].class, "D奥古斯特_fla.元件1副本11_130", "{reverse:?}");
        let hit = reverse.iter().find(|s| s.method == "ATTACK_HIT").expect("ATTACK_HIT shift");
        assert_eq!((hit.old_frame, hit.new_frame), (64, 30), "{reverse:?}");
    }

    #[test]
    fn generated_handlers_without_a_body_do_not_pair_across_a_rename() {
        let old = class("D_fla.attack_40", vec![FrameRegistration { frame: 30, method: "frame30".into(), body_hash: None, event_label: None }]);
        let new = class("D奥古斯特_fla.元件1副本11_130", vec![FrameRegistration { frame: 64, method: "frame64".into(), body_hash: None, event_label: None }]);
        let shifts = frame_event_shifts(Some(&old), Some(&new), 6144, 6144);
        assert!(shifts.is_empty(), "without a body fingerprint a renamed handler asserts nothing: {shifts:?}");
    }

    #[test]
    fn unequal_or_zero_rates_store_no_rate() {
        let old = regs(&[(2, "Hero")]);
        let new = regs(&[(7, "Hero")]);
        assert_eq!(frame_event_shifts(Some(&old), Some(&new), 6144, 8192)[0].root_frame_rate, None, "different rates carry no seconds figure");
        assert_eq!(frame_event_shifts(Some(&old), Some(&new), 0, 0)[0].root_frame_rate, None, "a zero rate cannot divide");
        assert_eq!(frame_event_shifts(Some(&old), Some(&new), 6144, 6144)[0].root_frame_rate, Some(6144));
    }

    #[test]
    fn per_class_keys_never_cross_match() {
        let old = regs(&[(2, "Hero")]);
        let new = regs(&[(4, "Villain")]);
        assert!(frame_event_shifts(Some(&old), Some(&new), 6144, 6144).is_empty(), "different classes must not pair: the same method name on another class is a different handler");
    }
}

#[cfg(test)]
mod cosmetic_tests {
    use std::collections::BTreeSet;

    use super::{as_lines_eq_ignoring_this, canonical_lines, diff_lines_by_key, is_slot_renumber_only};
    use crate::diff::DiffLine;

    fn lines(values: &[&str]) -> Vec<String> {
        values.iter().copied().map(str::to_owned).collect()
    }

    fn eq(one: &[&str], two: &[&str]) -> bool {
        as_lines_eq_ignoring_this("", "", &lines(one), &lines(two))
    }

    fn eq_sig(signature: &str, one: &[&str], two: &[&str]) -> bool {
        as_lines_eq_ignoring_this(signature, signature, &lines(one), &lines(two))
    }

    #[test]
    fn implicit_and_explicit_receivers_compare_equal() {
        assert!(eq(&["return audioPlayer;"], &["return this.audioPlayer;"]));
        assert!(eq(
            &["this._state = CombatStates.WAITING_CALL;"],
            &["_state = CombatStates.WAITING_CALL;"],
        ));
        assert!(eq(
            &["this._openCombatData.handler.call(this.resultInfo.finished);"],
            &["_openCombatData.handler.call(resultInfo.finished);"],
        ));
    }

    #[test]
    fn receiver_rewrite_is_symmetric() {
        let explicit = ["this.cache.put(this.key, this.value);"];
        let implicit = ["cache.put(key, value);"];
        assert!(eq(&explicit, &implicit));
        assert!(eq(&implicit, &explicit));
        assert!(!eq(&explicit, &["cache.put(otherKey, value);"]));
    }

    #[test]
    fn shadowed_or_generated_names_keep_the_receiver() {
        // A parameter named like the field: `this.state` means the field and `state` the
        // parameter, so the receiver must not be stripped.
        let single =
            "method [attributes 0] \"demo:Demo/run\" (\"state\": QName(PackageNamespace(\"\"),\"String\")) -> * [flags 08]";
        assert!(!eq_sig(single, &["return this.state;"], &["return state;"]), "a shadowed field name cannot be folded");

        // Every parameter in a multi-parameter signature shadows, not just the first.
        let multi = "method [attributes 0] \"demo:Demo/run\" (\"a\": QName(PackageNamespace(\"\"),\"int\"), \"state\": QName(PackageNamespace(\"\"),\"String\")) -> * [flags 08]";
        assert!(!eq_sig(multi, &["return this.state;"], &["return state;"]), "the second parameter must shadow too");
        // A member no parameter names still folds.
        assert!(eq_sig(multi, &["return this.alpha;"], &["return alpha;"]));

        // Generated locals are always local<N>; keep them as written.
        assert!(!eq(&["return this.local0;"], &["return local0;"]));
    }

    #[test]
    fn strings_comments_and_member_chains_are_untouched() {
        assert!(!eq(&["trace(\"this.value\");"], &["trace(\"value\");"]));
        assert!(!eq(&["// this.value stays"], &["// value stays"]));
        assert!(!eq(&["obj.this.value;"], &["obj.value;"]));
    }

    #[test]
    fn var_declarations_shadow_members_with_token_boundaries() {
        assert!(!eq(
            &["var state:String;", "return this.state;"],
            &["var state:String;", "return state;"],
        ));
        // `myvar` is not a `var` declaration; it must not shadow the field.
        assert!(eq(&["myvar(state);", "return this.state;"], &["myvar(state);", "return state;"]));
        // A `var` inside a string is not a declaration either.
        assert!(eq(
            &["trace(\"var state\");", "return this.state;"],
            &["trace(\"var state\");", "return state;"],
        ));
    }

    #[test]
    fn different_line_counts_are_not_equivalent() {
        assert!(!eq(&["return this.a;"], &["return a;", "return b;"]));
        assert!(!eq(&[], &[]));
    }

    #[test]
    fn slot_renumbering_is_layout_noise_only() {
        assert!(is_slot_renumber_only(
            "QName(PrivateNamespace(null,\"4\"),\"_combatData\") slot [attributes 0] QName(...CombatData) [slot 10]",
            "QName(PrivateNamespace(null,\"4\"),\"_combatData\") slot [attributes 0] QName(...CombatData) [slot 13]",
        ));
        // Same id is not a renumbering (and would have compared equal already).
        assert!(!is_slot_renumber_only("QName(Pkg,\"Object\") [slot 10]", "QName(Pkg,\"Object\") [slot 10]"));
        // Different payload text is a real change, even if both carry ids.
        assert!(!is_slot_renumber_only(
            "QName(PackageNamespace(\"\"),\"Object\") [slot 7]",
            "QName(PackageNamespace(\"\"),\"String\") [slot 9]",
        ));
        // A missing id on either side is a real layout difference.
        assert!(!is_slot_renumber_only("no layout", "[slot 9]"));
        assert!(!is_slot_renumber_only("[slot 7]", "no layout"));
    }

    #[test]
    fn canonical_keys_fold_in_hunk_noise_but_keep_real_edits() {
        let old = lines(&["  if (x.id == _data.id) {", "    effectnm = effectnm - 1;", "  }"]);
        let new = lines(&[
            "  if (x.id == this._data.id) {",
            "    --this.effectnm;",
            "    trace(1);",
            "  }",
        ]);
        let shadowed = BTreeSet::new();
        let old_keys = canonical_lines(&old, &shadowed);
        let new_keys = canonical_lines(&new, &shadowed);
        let hunks = diff_lines_by_key(&old, &new, &old_keys, &new_keys, 0, None);
        let shown: Vec<_> = hunks.iter().flat_map(|hunk| &hunk.lines).collect();
        // Only the inserted statement survives; the receiver and update spellings are context.
        assert_eq!(shown.len(), 1, "{hunks:?}");
        assert!(
            matches!(shown[0], DiffLine::Insert(text) if text.contains("trace(1)")),
            "{hunks:?}"
        );
    }
}

#[cfg(test)]
mod numeric_and_update_tests {
    use super::{as_lines_eq_ignoring_this, canonicalize_update, is_numeric_default_equiv};

    fn lines(values: &[&str]) -> Vec<String> {
        values.iter().copied().map(str::to_owned).collect()
    }

    #[test]
    fn standalone_updates_fold_at_the_same_position_and_reject_reordering() {
        let eq = |one: &[&str], two: &[&str]| {
            as_lines_eq_ignoring_this("", "", &lines(one), &lines(two))
        };
        // Same statement position, different update spelling: the bytecode order is unchanged.
        assert!(eq(
            &["effectnm = effectnm - 1;", "if(this.effectnm <= 0)"],
            &["--this.effectnm;", "if(this.effectnm <= 0)"],
        ));
        assert!(eq(
            &["   this.totalCount = this.totalCount - 1;", "if(this.totalCount == 0)"],
            &["   --this.totalCount;", "if(this.totalCount == 0)"],
        ));
        // A moved update changes execution order: it stays a real difference.
        assert!(!eq(&["--x;", "if(x <= 0)"], &["if(x <= 0)", "--x;"]));
        // A different target, a different magnitude, or an added update stays real.
        assert!(!eq(&["x = x - 1;"], &["--y;"]));
        assert!(!eq(&["x = x - 2;"], &["--x;"]));
        assert!(!eq(&["--x;", "return;"], &["return;"]));
        // Value-consuming updates are not standalone statements.
        assert!(!eq(&["if(--x <= 0)"], &["if(x-- <= 0)"]));
        assert!(!eq(&["y = x++;"], &["y = ++x;"]));
        assert!(!eq(&["arr[i]++;", "return;"], &["--arr[i];", "return;"]));
    }

    #[test]
    fn update_spellings_canonicalize_to_the_same_marker() {
        for spelling in ["--this.effectnm;", "this.effectnm--;", "this.effectnm -= 1;", "this.effectnm = this.effectnm - 1;"] {
            assert_eq!(
                canonicalize_update(&super::strip_implicit_this(spelling, &Default::default())),
                "\u{1}dec(effectnm);",
                "{spelling}"
            );
        }
        for spelling in ["++this.totalCount;", "this.totalCount++;", "this.totalCount += 1;", "this.totalCount = this.totalCount + 1;"] {
            assert_eq!(
                canonicalize_update(&super::strip_implicit_this(spelling, &Default::default())),
                "\u{1}inc(totalCount);",
                "{spelling}"
            );
        }
        assert_eq!(canonicalize_update("x = y - 1;"), "x = y - 1;");
        assert_eq!(canonicalize_update("x = x - 1"), "x = x - 1");
    }

    #[test]
    fn exact_integral_double_matches_the_integer_pool() {
        let prefix = "QName(PrivateNamespace(null,\"4\"),\"ballId\") slot [attributes 0] QName(PackageNamespace(\"\"),\"int\")";
        let as_double = format!("{prefix} = double({:016x}) [slot 5]", 17039362.0f64.to_bits());
        let as_int = format!("{prefix} = Integer(17039362) [slot 5]");
        assert!(is_numeric_default_equiv(&as_double, &as_int, false));
        assert!(is_numeric_default_equiv(&as_int, &as_double, false));

        let non_integral = format!("{prefix} = double({:016x}) [slot 5]", 1.5f64.to_bits());
        assert!(!is_numeric_default_equiv(&non_integral, &as_int, false));
        let negative_zero = format!("{prefix} = double({:016x}) [slot 5]", (-0.0f64).to_bits());
        let zero = format!("{prefix} = Integer(0) [slot 5]");
        assert!(!is_numeric_default_equiv(&negative_zero, &zero, false));
        // A different declared type (even with the same value) is a real layout change.
        let other_type = "QName(PrivateNamespace(null,\"4\"),\"ballId\") slot [attributes 0] QName(PackageNamespace(\"\"),\"Number\")";
        let as_number = format!("{other_type} = Integer(17039362) [slot 5]");
        assert!(!is_numeric_default_equiv(&as_number, &as_int, false));
        // Different slot ids alone are not folded unless the caller allows an instance renumber.
        let other_slot = format!("{prefix} = Integer(17039362) [slot 6]");
        assert!(!is_numeric_default_equiv(&other_slot, &as_int, false));
        assert!(is_numeric_default_equiv(&other_slot, &as_int, true), "combined instance renumber");
        // A missing id on either side is a real layout difference, even for an instance slot.
        let no_slot = format!("{prefix} = Integer(17039362)");
        assert!(!is_numeric_default_equiv(&no_slot, &as_int, true));
        // Different values stay real.
        let other_value = format!("{prefix} = Integer(17039363) [slot 5]");
        assert!(!is_numeric_default_equiv(&other_value, &as_int, false));
    }
}
