use std::collections::{BTreeMap, BTreeSet};

use crate::abc::names::escape_pcode;
use crate::action::pcode::{action_source, format_address, value_to_string};
use crate::action::{Action, ActionList, Op, Value};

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
    let start = raw.map_or(0, |(start, _)| start);
    let end = list
        .actions
        .last()
        .map_or(0, |a| a.address.saturating_add(a.total_len()));
    // Per action: `Some(classification, original record-space target)` for jumps, `None`
    // for everything else. Legal targets translate into list addresses so they share the
    // label set with the fixed-up store targets; damaged ones render a classified marker.
    let raw_boundaries = raw.map(|(_, raw)| wire_boundaries(raw));
    let classified: Vec<Option<(RawTarget, u64)>> = list
        .actions
        .iter()
        .map(|a| classify_target(a, raw, raw_boundaries.as_ref()))
        .collect();
    let targets: Vec<Option<u64>> = list
        .actions
        .iter()
        .enumerate()
        .map(|(i, a)| match classified[i] {
            Some((RawTarget::Boundary, target)) => list
                .actions
                .iter()
                .find(|x| x.file_offset == start as i64 + target as i64)
                .map(|x| x.address).or_else(|| a.target()),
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
        .collect();
    // Label set over every reachable target address; damaged addresses live in a dedicated
    // high range that cannot collide with real list addresses.
    let offsets: BTreeSet<_> = targets.iter().flatten().copied().collect();
    let labels: BTreeMap<_, _> = offsets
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
        .collect();

    let mut lines = Vec::new();
    let mut scopes = vec![Registers::default()];
    let mut closes: Vec<BlockEnd> = Vec::new();
    for (a, target) in list.actions.iter().zip(targets) {
        while closes
            .last()
            .is_some_and(|block| block.address <= a.address)
        {
            close(&mut closes, &mut scopes, &mut lines);
        }
        if let Some(label) = labels.get(&a.address) {
            lines.push(format!("{label}:"));
        }
        if a.ignored && !strict && !matches!(a.op, Op::End | Op::Unknown(_)) {
            continue;
        }
        let regs = scopes.last_mut().expect("the root scope stays open");
        let text = if strict {
            let source = match target.and_then(damaged_target_text) {
                Some(label) if matches!(a.op, Op::Jump { .. } | Op::If { .. }) => {
                    let opcode = if matches!(a.op, Op::Jump { .. }) { "Jump" } else { "If" };
                    format!("{opcode} {label}")
                }
                _ => action_source(a),
            };
            format!("loc{} {source}", format_address(a.address))
        } else {
            normalized(
                a,
                target.and_then(|t| labels.get(&t).map(String::as_str)),
                regs,
            )
        };
        lines.push(text);
        if let Some(sizes) = a.container_sizes() {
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
    }
    while !closes.is_empty() {
        close(&mut closes, &mut scopes, &mut lines);
    }
    if let Some(label) = labels.get(&end) {
        lines.push(format!("{label}:"));
    }
    lines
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

fn normalized(a: &Action, label: Option<&str>, regs: &mut Registers) -> String {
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
        Op::Push { values, pool } => {
            let pool = pool.as_deref().map(Vec::as_slice);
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
        Op::DefineFunction2(f) => {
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
        Op::Try(t) if t.catch_flag && t.catch_in_register => {
            format!("Try {} {{", regs.name(t.catch_register))
        }
        _ => action_source(a),
    }
}
