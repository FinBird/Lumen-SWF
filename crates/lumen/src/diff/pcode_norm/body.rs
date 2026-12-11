use std::borrow::Cow;

use std::collections::HashMap;

use crate::abc::names::NameCache;
use crate::abc::opcodes::{target_i64, DisasmItem, Disassembly, Instruction, Operand};
use crate::abc::{method_flags, Abc, MethodBody};

use super::events::{Argument, CanonEncoder, CanonEvent, Register, Target};
use super::slots::{activation_slot_map, MembersById, SlotSource, SlotTracker};
use super::{string_ref, AbcFastPools, MethodIds, CANON_NAN32, CANON_NAN64};

#[derive(Default)]
struct Labels {
    aliases: Vec<(usize, u64)>,
    offsets: Vec<usize>,
}

impl Labels {
    fn of(body: &MethodBody, items: &[DisasmItem]) -> Self {
        let end = body.code.len();
        let mut targets: Vec<usize> = items
            .iter()
            .filter_map(DisasmItem::as_instruction)
            .flat_map(|ins| {
                (0..ins.operands.len())
                    .filter_map(move |i| target_i64(ins, i).and_then(|t| usize::try_from(t).ok()))
            })
            .chain(body.exceptions.iter().flat_map(|e| {
                [
                    boundary(items, end, e.start),
                    boundary(items, end, e.end),
                    e.target,
                ]
            }))
            .collect();
        if targets.is_empty() {
            return Self::default();
        }
        targets.sort_unstable();
        targets.dedup();
        let displayed: Vec<_> = items
            .iter()
            .filter(|item| is_displayed(item, false))
            .map(DisasmItem::offset)
            .collect();
        let mut labels = Self::default();
        for addr in targets {
            if addr != end
                && items
                    .binary_search_by_key(&addr, DisasmItem::offset)
                    .is_err()
            {
                continue;
            }
            let index = displayed.partition_point(|&offset| offset < addr);
            let offset = displayed.get(index).copied().unwrap_or(end);
            if labels.offsets.last() != Some(&offset) {
                labels.offsets.push(offset);
            }
            labels
                .aliases
                .push((addr, (labels.offsets.len() - 1) as u64));
        }
        labels
    }

    fn target(&self, offset: usize, strict: bool) -> Target {
        if strict {
            Target::Offset(offset as u64)
        } else if let Ok(index) = self
            .aliases
            .binary_search_by_key(&offset, |&(addr, _)| addr)
        {
            Target::Label(self.aliases[index].1)
        } else {
            Target::Invalid(offset as u64)
        }
    }

    fn signed_target(&self, offset: i64, strict: bool) -> Target {
        if offset < 0 {
            Target::Negative(offset.unsigned_abs())
        } else if let Ok(offset) = usize::try_from(offset) {
            self.target(offset, strict)
        } else {
            Target::Invalid(offset as u64)
        }
    }
}

fn boundary(items: &[DisasmItem], end: usize, offset: usize) -> usize {
    if offset > end {
        return offset;
    }
    let index = items.partition_point(|item| item.offset() < offset);
    items.get(index).map_or(end, DisasmItem::offset)
}

pub(super) fn erased(code: u8) -> bool {
    matches!(code, 0x01 | 0x02 | 0xef | 0xf0 | 0xf1 | 0xf2 | 0xf3)
}

fn is_displayed(item: &DisasmItem, strict: bool) -> bool {
    strict || item.as_instruction().is_none_or(|ins| !erased(ins.code))
}

struct Registers {
    parameters: i64,
    implicit: Option<bool>,
    dense: [u32; 256],
    sparse: HashMap<i64, u32>,
    next: u32,
}

impl Registers {
    fn new(abc: &Abc, method: usize) -> Self {
        let info = abc.methods.get(method);
        let parameters = info.map_or(0, |m| m.param_types.len()) as i64;
        let implicit = info.and_then(|m| {
            if m.flags & method_flags::NEED_ARGUMENTS != 0 {
                Some(true)
            } else if m.flags & method_flags::NEED_REST != 0 {
                Some(false)
            } else {
                None
            }
        });
        Self {
            parameters,
            implicit,
            dense: [u32::MAX; 256],
            sparse: HashMap::new(),
            next: 0,
        }
    }

    fn normalize(&mut self, raw: i64, strict: bool) -> Register {
        if strict || raw < 0 {
            return Register::Raw(raw);
        }
        if raw == 0 {
            return Register::This;
        }
        if raw <= self.parameters {
            return Register::Parameter(raw as u64);
        }
        if let Some(implicit) = self.implicit.filter(|_| raw == self.parameters + 1) {
            return if implicit {
                Register::Arguments
            } else {
                Register::Rest
            };
        }
        let slot = if (0..256).contains(&raw) {
            &mut self.dense[raw as usize]
        } else {
            self.sparse.entry(raw).or_insert(u32::MAX)
        };
        if *slot == u32::MAX {
            *slot = self.next;
            self.next += 1;
        }
        Register::Local(*slot)
    }
}

pub(super) fn canonical_opcode(code: u8) -> u8 {
    match code {
        0xd0..=0xd3 => 0x62,
        0xd4..=0xd7 => 0x63,
        0x24 | 0x25 => 0x2d,
        0x28 => 0x2f,
        _ => code,
    }
}

struct Normalize<'a> {
    abc: &'a Abc,
    pools: &'a AbcFastPools,
    names: &'a NameCache,
    body: &'a MethodBody,
    strict: bool,
    labels: Labels,
    registers: Registers,
    tracker: SlotTracker,
    activation_slots: MembersById,
}

impl<'a> Normalize<'a> {
    fn new(
        abc: &'a Abc,
        pools: &'a AbcFastPools,
        body: &'a MethodBody,
        disasm: &Disassembly,
        strict: bool,
    ) -> Self {
        let names = if strict { &pools.raw_names } else { &pools.norm_names };
        Self {
            abc,
            pools,
            names,
            body,
            strict,
            labels: if strict {
                Labels::default()
            } else {
                Labels::of(body, &disasm.items)
            },
            registers: Registers::new(abc, body.method),
            tracker: SlotTracker::default(),
            activation_slots: if strict {
                MembersById::default()
            } else {
                activation_slot_map(abc, body, names, true)
            },
        }
    }

    /// Rewrite the short `getlocal`/`setlocal`/`pushshort`/`pushdouble` opcodes to their long
    /// form with the constant they imply, before any operand is resolved. Returns the
    /// `(opcode, name)` the caller reports, or `None` for every other instruction.
    fn canonical_short_op(
        &mut self,
        ins: &Instruction,
        into: &mut Vec<Argument<'a>>,
    ) -> Option<(u8, &'static str)> {
        match ins.code {
            0xd0..=0xd7 => {
                into.push(Argument::Register(
                    self.registers
                        .normalize(i64::from((ins.code - 0xd0) & 3), false),
                ));
                let opcode = canonical_opcode(ins.code);
                Some((
                    opcode,
                    if opcode == 0x62 {
                        "getlocal"
                    } else {
                        "setlocal"
                    },
                ))
            }
            0x24 | 0x25 => {
                into.push(Argument::Int(
                    ins.operands.first().copied().unwrap_or(0) as i32
                ));
                Some((0x2d, "pushint"))
            }
            0x28 => {
                into.push(Argument::Double(CANON_NAN64));
                Some((0x2f, "pushdouble"))
            }
            _ => None,
        }
    }

    fn arguments(
        &mut self,
        ins: &Instruction,
        ids: &mut MethodIds,
        into: &mut Vec<Argument<'a>>,
    ) -> (u8, &'static str) {
        into.clear();
        let strict = self.strict;
        let source = if strict {
            SlotSource::Other
        } else {
            self.tracker.step(ins.code, &ins.operands)
        };
        if !strict {
            if let Some(canonical) = self.canonical_short_op(ins, into) {
                return canonical;
            }
        }

        let abc = self.abc;
        let pools = self.pools;
        let c = &abc.constants;
        for (i, (&kind, &raw)) in ins.kinds.iter().zip(&ins.operands).enumerate() {
            let idx = raw as usize;
            let unknown = || Argument::Text(format!("Unknown({idx})").into());
            let value = match kind {
                Operand::OptCaseOffsets => {
                    let targets = (i + 1..ins.operands.len())
                        .map(|i| {
                            self.labels
                                .signed_target(target_i64(ins, i).unwrap_or(0), strict)
                        })
                        .collect();
                    into.push(Argument::Cases(targets));
                    break;
                }
                Operand::Offset | Operand::CaseBaseoffset => Argument::Target(
                    self.labels
                        .signed_target(target_i64(ins, i).unwrap_or(0), strict),
                ),
                Operand::NamespaceIndex => {
                    Argument::Text(if idx < c.namespaces.len().max(1) {
                        Cow::Borrowed(self.names.ns(idx))
                    } else {
                        format!("UnknownNamespace({idx})").into()
                    })
                }
                Operand::MultinameIndex => Argument::Text(pools.multiname(abc, idx, strict)),
                Operand::StringIndex => Argument::String(string_ref(abc, idx)),
                Operand::IntIndex if idx == 0 => Argument::Int(0),
                Operand::IntIndex => c.ints.get(idx).map_or_else(unknown, |&n| Argument::Int(n)),
                Operand::UintIndex if idx == 0 => Argument::Uint(0),
                Operand::UintIndex => c
                    .uints
                    .get(idx)
                    .map_or_else(unknown, |&n| Argument::Uint(n)),
                Operand::DoubleIndex if idx == 0 => Argument::Double(CANON_NAN64),
                Operand::DoubleIndex => c.doubles.get(idx).map_or_else(unknown, |&n| {
                    Argument::Double(if !strict && n.is_nan() {
                        CANON_NAN64
                    } else {
                        n.to_bits()
                    })
                }),
                Operand::FloatIndex if idx == 0 => Argument::Float(CANON_NAN32),
                Operand::FloatIndex => c.floats.get(idx).map_or_else(unknown, |&n| {
                    Argument::Float(if !strict && n.is_nan() {
                        CANON_NAN32
                    } else {
                        n.to_bits()
                    })
                }),
                Operand::DecimalIndex => {
                    c.decimals.get(idx).map_or_else(unknown, Argument::Decimal)
                }
                Operand::Float4Index => Argument::Text(format!("float4({idx})").into()),
                Operand::MethodIndex => method_argument(ins.code, abc, pools, idx, strict, ids),
                Operand::ClassIndex => class_argument(abc, pools, idx, strict),
                Operand::ExceptionIndex => Argument::Text(format!("exception({idx})").into()),
                Operand::RegisterIndex | Operand::LocalRegIndex => {
                    Argument::Register(self.registers.normalize(raw, strict))
                }
                Operand::ScopeIndex => Argument::Text(format!("scope{idx}").into()),
                Operand::SlotIndex => slot_argument(
                    pools,
                    ins.code,
                    idx,
                    source,
                    self.body.method,
                    &self.activation_slots,
                    strict,
                ),
                Operand::DispatchId => {
                    disp_argument(pools, idx, raw, source, self.body.method, strict)
                }
                _ => Argument::Number(raw),
            };
            into.push(value);
        }
        (ins.code, ins.name)
    }
}

/// A `newfunction` (`0x44` is `callstatic`) or plain method reference: strict output keeps the
/// raw index, normalized output names the static target or the closure identity.
fn method_argument<'a>(
    code: u8,
    abc: &Abc,
    pools: &'a AbcFastPools,
    idx: usize,
    strict: bool,
    ids: &mut MethodIds,
) -> Argument<'a> {
    if code == 0x44 {
        let target = pools.static_method(abc, idx);
        return Argument::Text(if strict {
            format!("m{idx} {target}").into()
        } else {
            target
        });
    }
    if strict {
        return Argument::Text(format!("m{idx}").into());
    }
    Argument::Text(ids.format_newfunction(idx, abc.methods.len()).into())
}

/// A class reference: strict output keeps the raw index, normalized output the canonical name.
fn class_argument<'a>(
    abc: &Abc,
    pools: &'a AbcFastPools,
    idx: usize,
    strict: bool,
) -> Argument<'a> {
    let name: Cow<'a, str> = abc.instances.get(idx).map_or_else(
        || format!("missing-class#{idx}").into(),
        |class| {
            let name = pools.multiname(abc, class.name, strict);
            if strict {
                format!("c{idx} {name}").into()
            } else {
                name
            }
        },
    );
    Argument::Text(name)
}

/// A `getslot`/`setslot` id resolved through the tracker's proven receiver, or the raw id.
fn slot_argument<'a>(
    pools: &'a AbcFastPools,
    code: u8,
    idx: usize,
    source: SlotSource,
    method: usize,
    activation_slots: &MembersById,
    strict: bool,
) -> Argument<'a> {
    let resolved = if strict {
        None
    } else {
        let recv = if matches!(code, 0x6e | 0x6f) {
            SlotSource::Global
        } else {
            source
        };
        pools
            .norm_resolver
            .resolve_slot(recv, idx, method, activation_slots)
    };
    Argument::Text(
        resolved
            .map_or_else(|| format!("slot{idx}"), |(_, name)| format!("slot<{name}>"))
            .into(),
    )
}

/// A dispatch id resolved through the tracker's proven receiver, or the raw id.
fn disp_argument<'a>(
    pools: &AbcFastPools,
    idx: usize,
    raw: i64,
    source: SlotSource,
    method: usize,
    strict: bool,
) -> Argument<'a> {
    let resolved = if strict {
        None
    } else {
        pools.norm_resolver.resolve_disp(source, idx, method)
    };
    Argument::Text(
        resolved
            .map_or_else(|| raw.to_string(), |(_, name)| format!("disp<{name}>"))
            .into(),
    )
}

fn visit_body<'a>(
    abc: &'a Abc,
    pools: &'a AbcFastPools,
    body: &'a MethodBody,
    disasm: &Disassembly,
    strict: bool,
    ids: &mut MethodIds,
    mut emit: impl for<'s> FnMut(CanonEvent<'s, 'a>),
) -> u64 {
    let mut count = 0;
    macro_rules! emit {
        ($event:expr) => {{
            count += 1;
            emit($event);
        }};
    }
    if strict {
        emit!(CanonEvent::Limits(
            body.max_stack as u64,
            body.max_regs as u64
        ));
    }
    emit!(CanonEvent::Scope(
        body.init_scope_depth as u64,
        body.max_scope_depth as u64
    ));
    if disasm.has_failures {
        emit!(CanonEvent::DecodeFailure);
    }
    let mut norm = Normalize::new(abc, pools, body, disasm, strict);
    if !strict {
        norm.tracker.start();
    }
    let mut arguments = Vec::new();
    let mut next_label = 0;
    for item in disasm
        .items
        .iter()
        .filter(|item| is_displayed(item, strict))
    {
        let offset = item.offset();
        if norm.labels.offsets.get(next_label) == Some(&offset) {
            emit!(CanonEvent::Label(next_label as u64));
            next_label += 1;
            norm.tracker.reset();
        }
        let offset = strict.then_some(offset as u64);
        match item {
            DisasmItem::RawByte { byte, .. } => {
                norm.tracker.reset();
                emit!(CanonEvent::RawByte(offset, *byte));
            }
            DisasmItem::Decoded(ins) => {
                let (opcode, name) = norm.arguments(ins, ids, &mut arguments);
                emit!(CanonEvent::Instruction {
                    offset,
                    opcode,
                    name,
                    arguments: &arguments
                });
            }
        }
    }
    let end = body.code.len();
    if norm.labels.offsets.get(next_label) == Some(&end) {
        emit!(CanonEvent::Label(next_label as u64));
    }
    count += emit_exceptions(abc, pools, body, disasm, &norm.labels, strict, &mut emit);
    count
}

/// Emit the `catch` events of one body's exception table and return how many were emitted.
/// `legacy` SWFs (`<= 46.15`) carry a string pool index where newer ones carry a multiname;
/// the span endpoints snap to the nearest displayed instruction unless `strict`.
fn emit_exceptions<'a>(
    abc: &'a Abc,
    pools: &'a AbcFastPools,
    body: &MethodBody,
    disasm: &Disassembly,
    labels: &Labels,
    strict: bool,
    emit: &mut impl for<'s> FnMut(CanonEvent<'s, 'a>),
) -> u64 {
    let end = body.code.len();
    let name = |index| {
        if index == 0 {
            Cow::Borrowed("*")
        } else {
            pools.multiname(abc, index, strict)
        }
    };
    let legacy = (abc.major, abc.minor) <= (46, 15);
    let span = |offset| {
        if strict {
            offset
        } else {
            boundary(&disasm.items, end, offset)
        }
    };
    let mut count = 0;
    for e in &body.exceptions {
        let kind = if legacy && e.type_name != 0 {
            Argument::String(string_ref(abc, e.type_name))
        } else {
            Argument::Text(name(e.type_name))
        };
        emit(CanonEvent::Catch {
            kind,
            name: name(e.var_name),
            from: labels.target(span(e.start), strict),
            to: labels.target(span(e.end), strict),
            handler: labels.target(e.target, strict),
        });
        count += 1;
    }
    count
}

pub(in crate::diff) fn encode_body(
    out: &mut CanonEncoder<'_>,
    abc: &Abc,
    pools: &AbcFastPools,
    body: &MethodBody,
    disasm: &Disassembly,
    strict: bool,
    ids: &mut MethodIds,
) {
    out.byte(u8::from(disasm.has_failures));
    out.u64(body.exceptions.len() as u64);
    out.sequence(|out| {
        visit_body(abc, pools, body, disasm, strict, ids, |event| {
            event.encode(out)
        })
    });
}

pub(in crate::diff) fn render_body(
    lines: &mut Vec<String>,
    abc: &Abc,
    pools: &AbcFastPools,
    body: &MethodBody,
    disasm: &Disassembly,
    strict: bool,
    ids: &mut MethodIds,
) {
    visit_body(abc, pools, body, disasm, strict, ids, |event| {
        lines.push(event.render(strict))
    });
}

#[cfg(test)]
mod tests {
    use super::Labels;
    use crate::abc::opcodes::{disassemble_checked_raw, Dialect};
    use crate::abc::MethodBody;

    #[test]
    fn labels_keep_the_exact_target_order_in_large_tables() {
        let label_count = 16_384;
        let mut code = Vec::with_capacity(label_count * 4 + 1);
        for _ in 0..label_count {
            code.extend([0x10, 0, 0, 0]);
        }
        code.push(0x47);
        let disasm = disassemble_checked_raw(&code, &[], Dialect::default());
        let body = MethodBody {
            method: 0,
            max_stack: 0,
            max_regs: 1,
            init_scope_depth: 0,
            max_scope_depth: 0,
            code,
            exceptions: Vec::new(),
            traits: Vec::new(),
        };
        let labels = Labels::of(&body, &disasm.items);
        assert_eq!(labels.offsets.len(), label_count);
        assert!(labels
            .aliases
            .iter()
            .enumerate()
            .all(|(i, &(offset, id))| offset == 4 * (i + 1) && id == i as u64));
    }
}
