use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

use rustc_hash::FxHashMap;

use crate::abc::names::escape_pcode;
use crate::action::pcode::{action_source, format_address, value_to_string};
use crate::action::{Action, ActionList, DefineFunction2, Op, Value};

/// How a jump's original (pre-`fix_action_list`) target relates to the action record.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RawTarget {
    /// A decoded action start: a legal label.
    Boundary,
    /// At or past the end of the action record.
    OutOfBounds,
    /// Negative: before the start of the record.
    Negative,
    /// Inside the record but not on any decoded action boundary.
    MidInstruction,
    /// The raw bytes do not cover the action's operand (truncated or synthesized action);
    /// fall back to the fixed-up target.
    Unreadable,
}

/// Renders decoded actions with stable targets and a separate register scope per function.
///
/// `raw` is the untouched action-record slice the list was decoded from (the SWF tag body
/// restricted to the record's `[start..end]`); decoded `Jump`/`If` actions keep their
/// original `file_offset`, so the *original* branch target — the one `fix_action_list`
/// clamps to the list end when illegal — is recoverable from it. Passing the slice lets the
/// rendering distinguish legal targets from targets that were out of bounds, negative, or
/// pointing into the middle of another action in the file as shipped; `None` (synthetic
/// lists) keeps the fixed-up target as the only truth.
pub(in crate::diff) fn format_as2_pcode(
    list: &ActionList,
    strict: bool,
    raw: Option<(usize, &[u8])>,
) -> Vec<String> {
    let end = list
        .actions
        .last()
        .map_or(0, |a| a.address.saturating_add(a.total_len()));
    let raw_boundaries = raw.map(|(_, raw)| wire_boundaries(raw));
    let targets = resolve_action_targets(list, raw, raw_boundaries.as_ref());
    // Label set over every reachable target address; damaged addresses live in a dedicated
    // high range that cannot collide with real list addresses.
    let labels = build_action_labels(list, &targets, end, strict);

    // Strict output shows the attached pools as-is; normalized output only resolves a Push's
    // constant index when every reachable path agrees on the pool.
    let resolved_pools = if strict { Vec::new() } else { resolve_pools(list) };
    let preserve_pools = !strict && has_unresolved_constants(list, &resolved_pools);
    let mut lines = Vec::new();
    let mut scopes = vec![Registers::default()];
    let mut closes: Vec<BlockEnd> = Vec::new();
    for (i, (a, target)) in list.actions.iter().zip(targets).enumerate() {
        while closes
            .last()
            .is_some_and(|block| block.address <= a.address)
        {
            close(&mut closes, &mut scopes, &mut lines);
        }
        if let Some(label) = labels.get(&a.address) {
            lines.push(format!("{label}:"));
        }
        if !strict {
            let pool = matches!(a.op, Op::ConstantPool(_));
            if (pool && !preserve_pools) || (a.ignored && !pool && !matches!(a.op, Op::End | Op::Unknown(_))) {
                continue;
            }
        }
        let regs = scopes.last_mut().expect("the root scope stays open");
        let text = if strict {
            format_strict_action(a, target)
        } else {
            normalized(
                a,
                target.and_then(|t| labels.get(&t).map(String::as_str)),
                regs,
                resolved_pools.get(i).copied().flatten(),
            )
        };
        lines.push(text);
        push_container_ends(a, &mut closes, &mut scopes);
    }
    while !closes.is_empty() {
        close(&mut closes, &mut scopes, &mut lines);
    }
    if let Some(label) = labels.get(&end) {
        lines.push(format!("{label}:"));
    }
    lines
}

/// Per action: `Some(classification, original record-space target)` for jumps, `None` for
/// everything else. Legal targets translate into list addresses so they share the label set
/// with the fixed-up store targets; damaged ones keep a classified marker.
fn resolve_action_targets(
    list: &ActionList,
    raw: Option<(usize, &[u8])>,
    raw_boundaries: Option<&BTreeSet<usize>>,
) -> Vec<Option<u64>> {
    let start = raw.map_or(0, |(start, _)| start);
    let end = list
        .actions
        .last()
        .map_or(0, |a| a.address.saturating_add(a.total_len()));
    let offset_to_addr: FxHashMap<i64, u64> = list
        .actions
        .iter()
        .map(|x| (x.file_offset, x.address))
        .collect();
    let classified: Vec<Option<(RawTarget, u64)>> = list
        .actions
        .iter()
        .map(|a| classify_target(a, raw, raw_boundaries))
        .collect();
    list.actions
        .iter()
        .enumerate()
        .map(|(i, a)| match classified[i] {
            Some((RawTarget::Boundary, target)) => offset_to_addr
                .get(&(start as i64 + target as i64))
                .copied()
                .or_else(|| a.target()),
            // An unreadable raw record falls back to the fixed-up target; the store form
            // (`store_size`) is the second choice for an action with no target at all.
            Some((RawTarget::Unreadable, _)) | None => a.target().or_else(|| {
                let target = i.checked_add(a.store_size()?)?.checked_add(1)?;
                if target == list.actions.len() {
                    Some(end)
                } else {
                    list.actions.get(target).map(|x| x.address)
                }
            }),
            // Damaged raw targets keep their distinct classification; the fixed-up address
            // would silently legalize them.
            Some((kind, target)) => Some(damaged_target_address(kind, target)),
        })
        .collect()
}

/// Label text for every reachable target address.
fn build_action_labels(
    list: &ActionList,
    targets: &[Option<u64>],
    end: u64,
    strict: bool,
) -> BTreeMap<u64, String> {
    let offsets: BTreeSet<_> = targets.iter().flatten().copied().collect();
    offsets
        .into_iter()
        .enumerate()
        .map(|(id, address)| {
            let label = if strict {
                format!("loc{}", format_address(address))
            } else if let Some(text) = damaged_target_text(address) {
                text
            } else if address == end || list.index_of_address(address).is_some() {
                format!("L{id}")
            } else {
                format!("invalid-loc{}", format_address(address))
            };
            (address, label)
        })
        .collect()
}

/// Whether any `Push` carries a constant index the pool dataflow could not resolve, in which
/// case the attached `ConstantPool` actions must stay visible.
fn has_unresolved_constants(list: &ActionList, resolved_pools: &[Option<&[String]>]) -> bool {
    list.actions.iter().enumerate().any(|(i, action)| {
        let Op::Push { values, .. } = &action.op else {
            return false;
        };
        !action.ignored
            && values.iter().any(|value| match value {
                Value::Constant(index) => resolved_pools
                    .get(i)
                    .copied()
                    .flatten()
                    .and_then(|pool| pool.get(*index as usize))
                    .is_none(),
                _ => false,
            })
    })
}

/// Strict rendering: every action keeps its raw address, and a damaged jump target shows as a
/// classified marker rather than the silently legalized fixed-up address.
fn format_strict_action(a: &Action, target: Option<u64>) -> String {
    let source = match target.and_then(damaged_target_text) {
        Some(label) if matches!(a.op, Op::Jump { .. } | Op::If { .. }) => {
            let opcode = if matches!(a.op, Op::Jump { .. }) { "Jump" } else { "If" };
            format!("{opcode} {label}")
        }
        _ => action_source(a),
    };
    format!("loc{} {source}", format_address(a.address))
}

/// Push the block ends of a container action, innermost first, and open a fresh register
/// scope when the container is a function body.
fn push_container_ends(a: &Action, closes: &mut Vec<BlockEnd>, scopes: &mut Vec<Registers>) {
    let Some(sizes) = a.container_sizes() else {
        return;
    };
    let mut sections = Vec::new();
    if let Op::Try(t) = &a.op {
        if t.catch_flag {
            sections.push(Some("Catch"));
        }
        if t.finally_flag {
            sections.push(Some("Finally"));
        }
    }
    sections.push(None);
    let function = matches!(a.op, Op::DefineFunction { .. } | Op::DefineFunction2(_));
    if function {
        scopes.push(Registers::for_function(a));
    }
    let mut address = a.address.saturating_add(a.total_len());
    let ends: Vec<_> = sizes
        .into_iter()
        .zip(sections)
        .map(|(size, next)| {
            address = address.saturating_add(size);
            BlockEnd {
                address,
                next,
                function,
            }
        })
        .collect();
    closes.extend(ends.into_iter().rev());
}

/// High-range address reserved for a damaged raw target, so it can join the label map
/// without colliding with any real (addressed-from-0) list address. The offset is embedded
/// in the low bits and recovered by `damaged_target_text`.
fn damaged_target_address(kind: RawTarget, target: u64) -> u64 {
    const BASE: u64 = 1 << 62;
    let tag = match kind {
        RawTarget::OutOfBounds => 1,
        RawTarget::Negative => 2,
        RawTarget::MidInstruction => 3,
        _ => 0,
    };
    BASE + (tag << 32) + (target & 0xffff_ffff)
}

/// The rendering of a reserved damaged-target address, or `None` for real addresses.
fn damaged_target_text(address: u64) -> Option<String> {
    const BASE: u64 = 1 << 62;
    let rest = address.checked_sub(BASE)?;
    let (tag, target) = (rest >> 32, rest & 0xffff_ffff);
    Some(match tag {
        1 => format!("invalid-ofs{:04x}", target),
        // Negative targets are stored as their magnitude below the record start.
        2 => format!("invalid-neg-{:04x}", target),
        3 => format!("invalid-mid{:04x}", target),
        _ => return None,
    })
}

/// The constant pool in effect at one point, as far as the conservative dataflow can prove.
#[derive(Clone, Copy, PartialEq, Eq)]
enum PoolFlow {
    /// No `ConstantPool` action has run on any of the reachable paths.
    NoPool,
    /// Every reachable path agrees on one interned pool.
    One(usize),
    /// Paths disagree, or an action may change the pool in a way the analysis cannot follow.
    Ambiguous,
}

fn join_pool(a: PoolFlow, b: PoolFlow) -> PoolFlow {
    if a == b { a } else { PoolFlow::Ambiguous }
}

/// Conservative constant-pool dataflow over one action list's control-flow graph.
///
/// A `Push` may resolve its constant indices to strings only when every reachable path into
/// the action carries the same pool; a merge of different pools, an unreadable path, or an
/// `Unknown` action abstains (returns `None`). `ConstantPool` replaces the state on all
/// incoming edges. Container bodies are separate regions entered with the state at their
/// container, so pool changes inside a function do not leak back; try/catch/finally catch
/// entries are treated as uncertain because an exception can fire after any try action.
///
/// Jump/store targets are the fixed-up ones already in the action list.
fn resolve_pools(list: &ActionList) -> Vec<Option<&[String]>> {
    let actions = &list.actions;
    if actions.is_empty() || !actions.iter().any(|a| matches!(a.op, Op::ConstantPool(_))) {
        return Vec::new();
    }
    let n = actions.len();
    let mut addr_to_index: FxHashMap<u64, usize> =
        FxHashMap::with_capacity_and_hasher(n, Default::default());
    for (i, a) in actions.iter().enumerate() {
        addr_to_index.entry(a.address).or_insert(i);
    }
    let (pools, pool_of_action) = intern_action_pools(actions);

    // Innermost region each action belongs to: fallthrough stops at a region end instead of
    // stepping into a sibling block or the action after a container.
    let mut region_end = vec![0u64; n];
    let list_end = actions.last().map_or(0, |a| a.address.saturating_add(a.total_len()));
    fill_region_ends(actions, 0, list_end, &mut region_end);

    let mut incoming: Vec<Option<PoolFlow>> = vec![None; n];
    let mut work: VecDeque<usize> = VecDeque::new();
    incoming[0] = Some(PoolFlow::NoPool);
    work.push_back(0);
    while let Some(i) = work.pop_front() {
        let entry = incoming[i].expect("queued actions have a state");
        let out = match &actions[i].op {
            Op::ConstantPool(_) => pool_of_action[i].map_or(PoolFlow::Ambiguous, PoolFlow::One),
            // Unknown control flow can re-enter any region, even a previously processed block.
            Op::Unknown(_) => return Vec::new(),
            _ => entry,
        };
        for (j, state) in pool_successors(actions, i, out, &region_end, &addr_to_index) {
            let merged = match incoming[j] {
                None => state,
                Some(current) => join_pool(current, state),
            };
            if incoming[j] != Some(merged) {
                incoming[j] = Some(merged);
                work.push_back(j);
            }
        }
    }
    incoming
        .into_iter()
        .map(|state| match state {
            Some(PoolFlow::One(id)) => pools.get(id).copied(),
            _ => None,
        })
        .collect()
}

/// Intern every `ConstantPool` payload by content, so pools with equal contents resolve
/// identical indices.
fn intern_action_pools(actions: &[Action]) -> (Vec<&[String]>, Vec<Option<usize>>) {
    // The strings come from the SWF, so use the random-keyed standard map rather than a
    // fixed-seed hasher.
    let mut pools: Vec<&[String]> = Vec::new();
    let mut pool_of_action: Vec<Option<usize>> = vec![None; actions.len()];
    let mut by_content: HashMap<&[String], usize> = HashMap::new();
    for (i, a) in actions.iter().enumerate() {
        let Op::ConstantPool(c) = &a.op else { continue };
        let id = *by_content.entry(c.as_slice()).or_insert_with(|| {
            let id = pools.len();
            pools.push(c.as_slice());
            id
        });
        pool_of_action[i] = Some(id);
    }
    (pools, pool_of_action)
}

/// The control-flow successors of one action under the pool dataflow, each with the state it
/// carries. Fallthrough stops at the region end, and catch/finally entries abstain because an
/// exception can fire after any try action.
fn pool_successors(
    actions: &[Action],
    i: usize,
    out: PoolFlow,
    region_end: &[u64],
    addr_to_index: &FxHashMap<u64, usize>,
) -> Vec<(usize, PoolFlow)> {
    let action = &actions[i];
    let fallthrough = action.address.saturating_add(action.total_len());
    let mut edges: Vec<(usize, PoolFlow)> = Vec::with_capacity(4);
    let fallthrough_edge = |edges: &mut Vec<(usize, PoolFlow)>| {
        if fallthrough < region_end[i] {
            if let Some(&j) = addr_to_index.get(&fallthrough) {
                edges.push((j, out));
            }
        }
    };
    match &action.op {
        Op::End => {}
        Op::Jump { .. } => {
            if let Some(&j) = action.target().and_then(|t| addr_to_index.get(&t)) {
                edges.push((j, out));
            }
        }
        Op::If { .. } => {
            fallthrough_edge(&mut edges);
            if let Some(&j) = action.target().and_then(|t| addr_to_index.get(&t)) {
                edges.push((j, out));
            }
        }
        Op::WaitForFrame { skip, .. } | Op::WaitForFrame2 { skip } => {
            fallthrough_edge(&mut edges);
            // The skip store counts actions; `fix_action_list` already rewrote it.
            if let Some(j) = i.checked_add(*skip).and_then(|j| j.checked_add(1)) {
                if j < actions.len() {
                    edges.push((j, out));
                }
            }
        }
        _ if action.is_exit() => {}
        _ => {
            if let Some(sizes) = action.container_sizes() {
                let is_try = matches!(action.op, Op::Try(_));
                let mut cursor = fallthrough;
                for (section, size) in sizes.into_iter().enumerate() {
                    if size != 0 {
                        if let Some(&j) = addr_to_index.get(&cursor) {
                            // Exception edges can enter catch/finally after any pool change
                            // inside the try body, so those entries abstain.
                            let state = if is_try && section > 0 {
                                PoolFlow::Ambiguous
                            } else {
                                out
                            };
                            edges.push((j, state));
                        }
                    }
                    cursor = cursor.saturating_add(size);
                }
                // Execution resumes after the whole container. A `Try` block's handlers and
                // a `With` body may have changed the pool by then, so abstain unless the
                // block is empty; a function body runs later and does not affect this flow.
                if let Some(&j) = addr_to_index.get(&cursor) {
                    let inline = matches!(action.op, Op::Try(_) | Op::With { .. });
                    let state = if inline && cursor > fallthrough {
                        PoolFlow::Ambiguous
                    } else {
                        out
                    };
                    edges.push((j, state));
                }
            } else {
                fallthrough_edge(&mut edges);
            }
        }
    }
    edges
}

/// Marks the innermost region end of every action. Container sections start at the header's
/// end and are contiguous; nested containers push their own sections onto the work stack
/// instead of recursing, so a deeply nested record cannot exhaust the thread stack.
fn fill_region_ends(actions: &[Action], start: usize, end: u64, region_end: &mut [u64]) {
    let mut ranges = vec![(start, end)];
    while let Some((start, end)) = ranges.pop() {
        let mut i = start;
        while i < actions.len() && actions[i].address < end {
            region_end[i] = end;
            let Some(sizes) = actions[i].container_sizes() else {
                i += 1;
                continue;
            };
            let mut cursor = actions[i].address.saturating_add(actions[i].total_len());
            for size in sizes {
                let section_end = cursor.saturating_add(size);
                if size != 0 {
                    let first = actions.partition_point(|a| a.address < cursor);
                    if first < actions.len() && actions[first].address < section_end {
                        ranges.push((first, section_end));
                    }
                }
                cursor = section_end;
            }
            i = actions.partition_point(|a| a.address < cursor);
        }
    }
}

// A branch-directed decode can itself start in an operand. Walk record headers in
// wire order so a successfully decoded byte at such a target is still distinguished.
fn wire_boundaries(raw: &[u8]) -> BTreeSet<usize> {
    let mut boundaries = BTreeSet::new();
    let mut pos = 0;
    while let Some(&opcode) = raw.get(pos) {
        boundaries.insert(pos);
        if opcode < 0x80 {
            pos += 1;
        } else {
            let Some(length) = raw.get(pos + 1..pos + 3) else { break };
            pos += 3 + usize::from(u16::from_le_bytes([length[0], length[1]]));
        }
    }
    boundaries
}

/// Classifies one action's original branch target from the raw record bytes.
fn classify_target(a: &Action, raw: Option<(usize, &[u8])>, boundaries: Option<&BTreeSet<usize>>) -> Option<(RawTarget, u64)> {
    if !matches!(a.op, Op::Jump { .. } | Op::If { .. }) || a.ignored {
        return None;
    }
    let (start, raw) = raw?;
    // A negative file_offset marks a jump synthesized by the reader (deobfuscation glue);
    // it has no original bytes, and its fixed-up target is always legal by construction.
    let fo = usize::try_from(a.file_offset).ok()?.checked_sub(start)?;
    let bytes = raw.get(fo..)?.get(..5)?;
    if bytes[0] != a.code {
        return Some((RawTarget::Unreadable, 0));
    }
    // Wire layout: code(1) + u16 length(2) + i16 offset(2).
    let offset = i16::from_le_bytes([bytes[3], bytes[4]]) as i64;
    let target = fo as i64 + 5 + offset;
    if target < 0 {
        return Some((RawTarget::Negative, target.unsigned_abs()));
    }
    let target = target as u64;
    if target >= raw.len() as u64 {
        return Some((RawTarget::OutOfBounds, target));
    }
    if !boundaries?.contains(&(target as usize)) {
        return Some((RawTarget::MidInstruction, target));
    }
    Some((RawTarget::Boundary, target))
}

struct BlockEnd {
    address: u64,
    next: Option<&'static str>,
    function: bool,
}

fn close(closes: &mut Vec<BlockEnd>, scopes: &mut Vec<Registers>, lines: &mut Vec<String>) {
    let block = closes.pop().expect("an open block");
    lines.push("}".into());
    if let Some(next) = block.next {
        lines.push(format!("{next} {{"));
    }
    if block.function {
        scopes.pop();
    }
}

#[derive(Default)]
struct Registers {
    fixed: BTreeMap<u8, String>,
    temps: BTreeMap<u8, usize>,
}

impl Registers {
    fn for_function(a: &Action) -> Self {
        let mut regs = Self::default();
        if let Op::DefineFunction2(f) = &a.op {
            let preloads = [
                (f.preload_this, "this"),
                (f.preload_arguments, "arguments"),
                (f.preload_super, "super"),
                (f.preload_root, "root"),
                (f.preload_parent, "parent"),
                (f.preload_global, "global"),
            ];
            for (_, name) in preloads.into_iter().filter(|(on, _)| *on) {
                regs.fixed.insert(regs.fixed.len() as u8 + 1, name.into());
            }
            for (i, (reg, _)) in f.params.iter().enumerate() {
                if *reg != 0 {
                    regs.fixed.insert(*reg, format!("p{}", i + 1));
                }
            }
        }
        regs
    }

    fn name(&mut self, reg: u8) -> String {
        if let Some(name) = self.fixed.get(&reg) {
            return name.clone();
        }
        let next = self.temps.len();
        format!("r{}", self.temps.entry(reg).or_insert(next))
    }
}

fn normalized(a: &Action, label: Option<&str>, regs: &mut Registers, pool: Option<&[String]>) -> String {
    match &a.op {
        Op::Jump { .. } => format!("Jump {}", label.unwrap_or("invalid-target")),
        Op::If { .. } => format!("If {}", label.unwrap_or("invalid-target")),
        Op::WaitForFrame { frame, skip } => label.map_or_else(
            || format!("WaitForFrame {frame}, skip {skip}"),
            |l| format!("WaitForFrame {frame}, {l}"),
        ),
        Op::WaitForFrame2 { skip } => label.map_or_else(
            || format!("WaitForFrame2 skip {skip}"),
            |l| format!("WaitForFrame2 {l}"),
        ),
        Op::StoreRegister(reg) => format!("StoreRegister {}", regs.name(*reg)),
        Op::Push { values, .. } => {
            let values = values
                .iter()
                .map(|value| match value {
                    Value::Register(reg) => regs.name(*reg),
                    Value::Double(d) if *d == 0.0 && d.is_sign_negative() => "-0.0".into(),
                    Value::Float(f) if *f == 0.0 && f.is_sign_negative() => "-0.0f".into(),
                    _ => value_to_string(value, pool),
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!("Push {values}")
        }
        Op::DefineFunction2(f) => format_define_function2(f),
        Op::Try(t) if t.catch_flag && t.catch_in_register => {
            format!("Try {} {{", regs.name(t.catch_register))
        }
        _ => action_source(a),
    }
}

/// The header line of a `DefineFunction2` body: name, per-register parameter labels, and the
/// enabled preload/suppress flags.
fn format_define_function2(f: &DefineFunction2) -> String {
    let params = f
        .params
        .iter()
        .enumerate()
        .map(|(i, (reg, name))| {
            let register = if *reg == 0 {
                "local".into()
            } else {
                format!("p{}", i + 1)
            };
            format!("{register}:\"{}\"", escape_pcode(name))
        })
        .collect::<Vec<_>>()
        .join(", ");
    let flags = [
        (f.preload_this, "preload this"),
        (f.suppress_this, "suppress this"),
        (f.preload_arguments, "preload arguments"),
        (f.suppress_arguments, "suppress arguments"),
        (f.preload_super, "preload super"),
        (f.suppress_super, "suppress super"),
        (f.preload_root, "preload root"),
        (f.preload_parent, "preload parent"),
        (f.preload_global, "preload global"),
    ];
    let flags = flags
        .into_iter()
        .filter_map(|(on, name)| on.then_some(name))
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "DefineFunction2 \"{}\"({params}) [{flags}] {{",
        escape_pcode(&f.name)
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::action::read_action_list;

    /// A source part: labels carry no bytes, jumps get their fixed offsets in a second pass.
    enum Part<'a> {
        Label(&'a str),
        Jump(&'a str),
        If(&'a str),
        Raw(Vec<u8>),
    }

    fn assemble(parts: &[Part<'_>]) -> Vec<u8> {
        let mut labels: HashMap<&str, u64> = HashMap::new();
        let mut address = 0u64;
        for part in parts {
            match part {
                Part::Label(name) => {
                    labels.insert(*name, address);
                }
                Part::Jump(_) | Part::If(_) => address += 5,
                Part::Raw(bytes) => address += bytes.len() as u64,
            }
        }
        let mut out = Vec::new();
        for part in parts {
            match part {
                Part::Label(_) => {}
                Part::Jump(target) | Part::If(target) => {
                    let target = *target;
                    let offset = labels[target] as i64 - out.len() as i64 - 5;
                    let code = if matches!(part, Part::Jump(_)) { 0x99 } else { 0x9d };
                    out.extend_from_slice(&[code, 0x02, 0x00]);
                    out.extend_from_slice(&(offset as i16).to_le_bytes());
                }
                Part::Raw(bytes) => out.extend_from_slice(bytes),
            }
        }
        out
    }

    fn cpool_bytes(strings: &[&str]) -> Vec<u8> {
        let mut content = Vec::new();
        content.extend_from_slice(&(strings.len() as u16).to_le_bytes());
        for s in strings {
            content.extend_from_slice(s.as_bytes());
            content.push(0);
        }
        let mut out = vec![0x88];
        out.extend_from_slice(&(content.len() as u16).to_le_bytes());
        out.extend_from_slice(&content);
        out
    }

    fn push_const_bytes(indices: &[u8]) -> Vec<u8> {
        let mut content = Vec::new();
        for &i in indices {
            content.push(8);
            content.push(i);
        }
        let mut out = vec![0x96];
        out.extend_from_slice(&(content.len() as u16).to_le_bytes());
        out.extend_from_slice(&content);
        out
    }

    fn define_function_bytes(name: &str, body_size: u16) -> Vec<u8> {
        let mut content = Vec::new();
        content.extend_from_slice(name.as_bytes());
        content.push(0);
        content.extend_from_slice(&0u16.to_le_bytes());
        content.extend_from_slice(&body_size.to_le_bytes());
        let mut out = vec![0x9b];
        out.extend_from_slice(&(content.len() as u16).to_le_bytes());
        out.extend_from_slice(&content);
        out
    }

    fn normalized_lines(bytes: &[u8]) -> Vec<String> {
        let list = read_action_list(bytes, 0, bytes.len(), 6);
        format_as2_pcode(&list, false, None)
    }

    #[test]
    fn same_pool_on_every_path_resolves_the_literal() {
        // Both the taken and the fallthrough edge reach the one `ConstantPool`.
        let bytes = assemble(&[
            Part::If("pool"),
            Part::Jump("pool"),
            Part::Label("pool"),
            Part::Raw(cpool_bytes(&["alpha"])),
            Part::Raw(push_const_bytes(&[0])),
            Part::Raw(vec![0x00]),
        ]);
        let lines = normalized_lines(&bytes);
        assert!(lines.iter().any(|l| l == "Push \"alpha\""), "{lines:?}");
    }

    #[test]
    fn differing_pools_at_a_merge_keep_the_index() {
        // Taken edge reaches pool ["beta"], fallthrough reaches ["alpha"], then both merge.
        let bytes = assemble(&[
            Part::If("beta"),
            Part::Raw(cpool_bytes(&["alpha"])),
            Part::Jump("merge"),
            Part::Label("beta"),
            Part::Raw(cpool_bytes(&["beta"])),
            Part::Label("merge"),
            Part::Raw(push_const_bytes(&[0])),
            Part::Raw(vec![0x00]),
        ]);
        let lines = normalized_lines(&bytes);
        assert!(lines.iter().any(|l| l == "Push constant0"), "{lines:?}");
        assert!(
            !lines.iter().any(|l| l.starts_with("Push \"")),
            "an ambiguous merge must not pick a pool: {lines:?}"
        );
        for value in ["alpha", "beta"] {
            assert!(lines.iter().any(|l| l.starts_with("ConstantPool ") && l.contains(value)), "{lines:?}");
        }
    }

    #[test]
    fn branchless_pool_reorder_with_synced_indices_stays_equivalent() {
        let make = |pool: &[&str], indices: &[u8]| {
            assemble(&[
                Part::Raw(cpool_bytes(pool)),
                Part::Raw(push_const_bytes(indices)),
                Part::Raw(vec![0x17, 0x17, 0x00]),
            ])
        };
        let old = make(&["alpha", "beta"], &[0, 1]);
        let new = make(&["beta", "alpha"], &[1, 0]);
        let a = normalized_lines(&old);
        let b = normalized_lines(&new);
        assert_eq!(a, b, "{a:?} != {b:?}");
        assert!(a.iter().any(|l| l == "Push \"alpha\", \"beta\""), "{a:?}");
    }

    #[test]
    fn function_body_inherits_its_definition_pool_without_leaks() {
        let body_pool = cpool_bytes(&["inner"]);
        let body_push = push_const_bytes(&[0]);
        let body_size = (body_pool.len() + body_push.len() + 1) as u16;
        let bytes = assemble(&[
            Part::Raw(cpool_bytes(&["outer"])),
            Part::Raw(push_const_bytes(&[0])),
            Part::Raw(define_function_bytes("f", body_size)),
            Part::Raw(body_pool),
            Part::Raw(body_push),
            Part::Raw(vec![0x00]),
            Part::Raw(cpool_bytes(&["after"])),
            Part::Raw(push_const_bytes(&[0])),
            Part::Raw(vec![0x00]),
        ]);
        let lines = normalized_lines(&bytes);
        assert_eq!(lines.iter().filter(|l| l.as_str() == "Push \"outer\"").count(), 1, "{lines:?}");
        assert_eq!(lines.iter().filter(|l| l.as_str() == "Push \"inner\"").count(), 1, "{lines:?}");
        assert_eq!(lines.iter().filter(|l| l.as_str() == "Push \"after\"").count(), 1, "{lines:?}");
    }

    #[test]
    fn unknown_action_abstains_downstream() {
        // 0x82 is not a decoded action: its pool effect and control flow are unknown.
        let bytes = assemble(&[
            Part::Raw(cpool_bytes(&["alpha"])),
            Part::Raw(vec![0x82, 0x01, 0x00, 0xff]),
            Part::Raw(push_const_bytes(&[0])),
            Part::Raw(vec![0x00]),
        ]);
        let lines = normalized_lines(&bytes);
        assert!(lines.iter().any(|l| l == "Push constant0"), "{lines:?}");
        assert!(lines.iter().any(|l| l.starts_with("ConstantPool ") && l.contains("alpha")), "{lines:?}");
    }
}
