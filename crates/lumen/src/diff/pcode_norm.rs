//! Normalized p-code text and fingerprints for script diffing.
//!
//! Unlike [`crate::abc::pcode`] and [`crate::action::pcode`] (raw inventory listings), this
//! module renders p-code for *comparison*: constant-pool indices are resolved to values,
//! branch targets become stable labels, and (unless `strict`) register numbers are canonical
//! and debug instructions are erased, so that semantically equal code produces equal text.
//! Damaged bytecode is kept visible instead of silently normalizing to `nop`.

mod avm1;

pub(super) use avm1::format_as2_pcode;

use std::collections::{BTreeMap, BTreeSet};

use crate::abc::names::ecma_number;
use crate::abc::opcodes::{self, disassemble_checked, Dialect, Instruction, Operand};
use crate::abc::{Abc, MethodBody};
use crate::action::{Action, ActionList, Op, Value};

// ---------------------------------------------------------------------------
// AS3
// ---------------------------------------------------------------------------

#[derive(Default)]
struct Labels {
    aliases: BTreeMap<usize, usize>,
    by_offset: BTreeMap<usize, usize>,
}

impl Labels {
    fn of(body: &MethodBody, code: &[Instruction], displayed: &[&Instruction]) -> Self {
        let end = body.code.len();
        let addresses: BTreeSet<_> = code.iter().map(|i| i.offset).chain([end]).collect();
        let targets = code
            .iter()
            .flat_map(Instruction::targets)
            .chain(body.exceptions.iter().flat_map(|e| [e.start, e.end, e.target]));
        let aliases: BTreeMap<_, _> = targets
            .filter(|addr| addresses.contains(addr))
            .map(|addr| {
                let i = displayed.partition_point(|ins| ins.offset < addr);
                (addr, displayed.get(i).map_or(end, |ins| ins.offset))
            })
            .collect();
        let distinct: BTreeSet<_> = aliases.values().copied().collect();
        let by_offset = distinct.into_iter().enumerate().map(|(id, offset)| (offset, id)).collect();
        Self { aliases, by_offset }
    }

    fn target(&self, offset: usize) -> String {
        self.aliases.get(&offset).map_or_else(
            || format!("invalid-ofs{offset:04x}"),
            |actual| format!("L{}", self.by_offset[actual]),
        )
    }
}

struct Norm {
    labels: Labels,
    temporaries: BTreeMap<i64, usize>,
    methods: BTreeMap<usize, usize>,
    parameters: i64,
    implicit: Option<&'static str>,
}

impl Norm {
    fn new(abc: &Abc, body: &MethodBody, labels: Labels) -> Self {
        use crate::abc::method_flags::{NEED_ARGUMENTS, NEED_REST};
        let method = abc.methods.get(body.method);
        let parameters = method.map_or(0, |m| m.param_types.len()) as i64;
        let implicit = method.and_then(|m| {
            if m.flags & NEED_ARGUMENTS != 0 {
                Some("arguments")
            } else if m.flags & NEED_REST != 0 {
                Some("rest")
            } else {
                None
            }
        });
        Self {
            labels,
            temporaries: BTreeMap::new(),
            methods: BTreeMap::new(),
            parameters,
            implicit,
        }
    }

    fn reg(&mut self, raw: i64) -> String {
        if raw == 0 {
            return "this".into();
        }
        if raw <= self.parameters {
            return format!("p{raw}");
        }
        if let Some(name) = self.implicit.filter(|_| raw == self.parameters + 1) {
            return name.into();
        }
        let next = self.temporaries.len();
        format!("r{}", self.temporaries.entry(raw).or_insert(next))
    }
}

/// Whether the instruction is erased from normalized output: real `nop`s and the debug
/// bookkeeping family (`debug`, `debugline`, `debugfile`, `bkptline`).
fn erased_normalized(ins: &Instruction) -> bool {
    matches!(ins.code, 0x02 | 0xef | 0xf0 | 0xf1 | 0xf2)
}

/// Name of a short local-register instruction in canonical (long) form, so that
/// `getlocal1` and `getlocal 1` compare equal after normalization.
fn canonical_name(ins: &Instruction) -> &'static str {
    match ins.code {
        0xd0..=0xd3 => "getlocal",
        0xd4..=0xd7 => "setlocal",
        _ => ins.name,
    }
}

/// The implicit register operand of a short local instruction (`None` for others).
fn short_local_reg(ins: &Instruction) -> Option<i64> {
    match ins.code {
        0xd0..=0xd3 => Some((ins.code - 0xd0) as i64),
        0xd4..=0xd7 => Some((ins.code - 0xd4) as i64),
        _ => None,
    }
}

/// Exact text of a double constant: distinguishes -0.0 and keeps full precision via bits.
fn double_text(n: &f64) -> String {
    if *n == 0.0 && n.is_sign_negative() {
        "-0.0".to_owned()
    } else {
        ecma_number(*n)
    }
}

/// Exact text of a decimal128 constant, as raw hex bytes.
fn decimal_text(bytes: &[u8; 16]) -> String {
    format!("decimal({:02x?})", bytes)
}

/// Normalized text of one AS3 instruction.
fn instruction_norm(abc: &Abc, ins: &Instruction, norm: &mut Norm, strict: bool) -> String {
    let c = &abc.constants;
    let mut s = if strict { ins.name } else { canonical_name(ins) }.to_owned();
    // Short local instructions carry their register implicitly; surface it as a normal
    // operand so both encodings normalize to the same text.
    let mut ops: Vec<(Operand, i64)> = ins.kinds.iter().copied().zip(ins.operands.iter().copied()).collect();
    if !strict {
        if let Some(reg) = short_local_reg(ins) {
            ops = vec![(Operand::LocalRegIndex, reg)];
        }
    }
    let mut i = 0;
    while i < ops.len() {
        let (kind, v) = ops[i];
        if matches!(kind, Operand::OptCaseOffsets) {
            // Case offsets follow the base offset operand; render them as a label list.
            let cases = &ins.operands[i + 1..];
            s.push_str(" [");
            for (n, &v) in cases.iter().enumerate() {
                if n > 0 {
                    s.push_str(", ");
                }
                if strict {
                    s.push_str(&format!("ofs{:04x}", (ins.offset as i64 + v) as usize));
                } else {
                    s.push_str(&norm.labels.target((ins.offset as i64 + v) as usize));
                }
            }
            s.push(']');
            break;
        }
        let idx = v as usize;
        let text = match kind {
            Operand::NamespaceIndex => {
                if idx == 0 {
                    "null".into()
                } else {
                    abc.ns_pcode(idx)
                }
            }
            Operand::MultinameIndex => {
                if idx == 0 {
                    "null".into()
                } else {
                    abc.multiname_pcode(idx)
                }
            }
            Operand::StringIndex => match c.strings.get(idx) {
                Some(st) => format!("\"{}\"", crate::abc::names::escape_as(st)),
                None => "null".into(),
            },
            Operand::IntIndex => {
                if idx == 0 {
                    "null".into()
                } else {
                    c.ints.get(idx).map_or_else(|| format!("Unknown({idx})"), |&n| n.to_string())
                }
            }
            Operand::UintIndex => {
                if idx == 0 {
                    "null".into()
                } else {
                    c.uints.get(idx).map_or_else(|| format!("Unknown({idx})"), |&n| n.to_string())
                }
            }
            Operand::DoubleIndex => {
                if idx == 0 {
                    "null".into()
                } else {
                    c.doubles.get(idx).map_or_else(|| format!("Unknown({idx})"), double_text)
                }
            }
            Operand::FloatIndex => {
                if idx == 0 {
                    "null".into()
                } else {
                    c.floats.get(idx).map_or_else(
                        || format!("Unknown({idx})"),
                        |&n| {
                            if n as f64 == 0.0 && (n as f64).is_sign_negative() {
                                "-0.0f".to_owned()
                            } else {
                                format!("{}f", ecma_number(n as f64))
                            }
                        },
                    )
                }
            }
            Operand::DecimalIndex => c.decimals.get(idx).map_or_else(|| format!("Unknown({idx})"), decimal_text),
            Operand::Float4Index => format!("float4({idx})"),
            Operand::MethodIndex => {
                if strict {
                    format!("m{idx}")
                } else if idx >= abc.methods.len() {
                    format!("missing-method#{idx}")
                } else {
                    let next = norm.methods.len();
                    format!("method#{}", norm.methods.entry(idx).or_insert(next))
                }
            }
            Operand::ClassIndex => abc.instances.get(idx).map_or_else(
                || format!("missing-class#{idx}"),
                |class| {
                    let name = abc.multiname_pcode(class.name);
                    if strict {
                        format!("c{idx} {name}")
                    } else {
                        name
                    }
                },
            ),
            Operand::ExceptionIndex => format!("exception({idx})"),
            Operand::RegisterIndex | Operand::LocalRegIndex => {
                if strict {
                    format!("r{v}")
                } else {
                    norm.reg(v)
                }
            }
            Operand::ScopeIndex => format!("scope{idx}"),
            Operand::SlotIndex => format!("slot{idx}"),
            Operand::Offset => {
                // Branch targets: labels when normalized, raw byte offsets when strict.
                let target = (ins.offset as i64 + ins.len as i64 + v) as usize;
                if strict {
                    format!("ofs{target:04x}")
                } else {
                    norm.labels.target(target)
                }
            }
            Operand::CaseBaseoffset => {
                let target = (ins.offset as i64 + v) as usize;
                if strict {
                    format!("ofs{target:04x}")
                } else {
                    norm.labels.target(target)
                }
            }
            _ => v.to_string(),
        };
        s.push(' ');
        s.push_str(&text);
        i += 1;
    }
    s
}

/// Normalized p-code lines of one AS3 method body, or an empty list when the method has no
/// body (`method_idx` out of range or trait-only method).
pub(super) fn format_as3_method_pcode(abc: &Abc, method_idx: usize, strict: bool) -> Vec<String> {
    let Some(body) = abc.body(method_idx) else {
        return Vec::new();
    };
    let dialect = Dialect::of(abc.major, abc.minor);
    let handlers: Vec<usize> = body.exceptions.iter().map(|e| e.target).collect();
    let (code, damaged) = disassemble_checked(&body.code, &handlers, dialect);
    format_as3_body(abc, body, &code, damaged, strict)
}

/// Renders one method body from a pre-computed disassembly.
fn format_as3_body(abc: &Abc, body: &MethodBody, code: &[Instruction], damaged: bool, strict: bool) -> Vec<String> {
    let mut lines = Vec::new();
    if strict {
        lines.push(format!(
            "body max_stack={} locals={} scope={}..{}",
            body.max_stack, body.max_regs, body.init_scope_depth, body.max_scope_depth
        ));
    }
    if damaged {
        lines.push("; undecoded bytecode follows".to_owned());
    }
    // A decoded nop and a synthesized byte-fill from decoder recovery must remain distinct.
    let undecoded = |ins: &Instruction| ins.code == opcodes::NOP && ins.len == 1 && body.code.get(ins.offset) != Some(&opcodes::NOP);
    let displayed: Vec<_> = code
        .iter()
        .filter(|ins| strict || !erased_normalized(ins) || undecoded(ins))
        .collect();
    let labels = if strict {
        Labels::default()
    } else {
        Labels::of(body, code, &displayed)
    };
    let mut norm = Norm::new(abc, body, labels);
    for ins in displayed {
        if let Some(id) = norm.labels.by_offset.get(&ins.offset) {
            lines.push(format!("L{id}:"));
        }
        let text = if undecoded(ins) {
            format!("Unknown(0x{:02x})", body.code.get(ins.offset).copied().unwrap_or_default())
        } else {
            instruction_norm(abc, ins, &mut norm, strict)
        };
        lines.push(if strict { format!("ofs{:04x} {text}", ins.offset) } else { text });
    }
    if let Some(id) = norm.labels.by_offset.get(&body.code.len()) {
        lines.push(format!("L{id}:"));
    }
    let target = |offset| {
        if strict {
            format!("ofs{offset:04x}")
        } else {
            norm.labels.target(offset)
        }
    };
    let name = |index| {
        if index == 0 {
            "*".into()
        } else {
            abc.multiname_pcode(index)
        }
    };
    for e in &body.exceptions {
        lines.push(format!(
            "catch {} {} from {} to {} in {}",
            name(e.type_name),
            name(e.var_name),
            target(e.start),
            target(e.end),
            target(e.target)
        ));
    }
    lines
}

// ---------------------------------------------------------------------------
// Fingerprints and similarity
// ---------------------------------------------------------------------------

/// Accumulates the opcode histogram and resolved constant set of exactly one AS3 method
/// (no closure recursion: the caller's method graph drives traversal with a visited set),
/// for fuzzy rename matching.
pub(super) fn as3_method_fingerprint(
    abc: &Abc,
    method_idx: usize,
    opcodes: &mut BTreeMap<String, usize>,
    constants: &mut BTreeSet<String>,
) {
    let Some(body) = abc.body(method_idx) else {
        return;
    };
    let dialect = Dialect::of(abc.major, abc.minor);
    let handlers: Vec<usize> = body.exceptions.iter().map(|e| e.target).collect();
    let (code, _) = disassemble_checked(&body.code, &handlers, dialect);
    for ins in &code {
        // Normalizable bookkeeping says nothing about program identity.
        if erased_normalized(ins) {
            continue;
        }
        *opcodes.entry(canonical_name(ins).to_owned()).or_insert(0) += 1;
        for (kind, &v) in ins.kinds.iter().zip(&ins.operands) {
            collect_constant(abc, *kind, v, constants);
        }
    }
}

/// Resolves one constant-pool operand into the fingerprint's constant set.
fn collect_constant(abc: &Abc, kind: Operand, v: i64, constants: &mut BTreeSet<String>) {
    let c = &abc.constants;
    let idx = v as usize;
    match kind {
        Operand::StringIndex => {
            if let Some(s) = c.strings.get(idx) {
                constants.insert(format!("s:{s}"));
            }
        }
        Operand::IntIndex if idx != 0 => {
            if let Some(&n) = c.ints.get(idx) {
                constants.insert(format!("i:{n}"));
            }
        }
        Operand::UintIndex if idx != 0 => {
            if let Some(&n) = c.uints.get(idx) {
                constants.insert(format!("u:{n}"));
            }
        }
        Operand::DoubleIndex if idx != 0 => {
            if let Some(&n) = c.doubles.get(idx) {
                constants.insert(format!("d:{}", n.to_bits()));
            }
        }
        Operand::MultinameIndex if idx != 0 => {
            constants.insert(format!("m:{}", abc.multiname_pcode(idx)));
        }
        Operand::NamespaceIndex if idx != 0 => {
            constants.insert(format!("n:{}", abc.ns_pcode(idx)));
        }
        _ => {}
    }
}

/// Accumulates the action histogram and resolved constant set of one AS1/2 action list,
/// descending into nested function/with/try blocks (their actions are part of the list).
pub(super) fn as2_fingerprint(actions: &ActionList, opcodes: &mut BTreeMap<String, usize>, constants: &mut BTreeSet<String>) {
    let pool: Option<Vec<String>> = actions.actions.iter().find_map(|a| match &a.op {
        Op::ConstantPool(c) => Some(c.clone()),
        _ => None,
    });
    for a in &actions.actions {
        if a.ignored {
            continue;
        }
        let name = action_name(a);
        *opcodes.entry(name).or_insert(0) += 1;
        match &a.op {
            Op::Push { values, .. } => {
                let p = pool.as_deref();
                for v in values {
                    if let Some(s) = constant_text(v, p) {
                        constants.insert(s);
                    }
                }
            }
            Op::GoToLabel(s) => {
                constants.insert(format!("l:{s}"));
            }
            Op::GetUrl { url, target } => {
                constants.insert(format!("u:{url}"));
                constants.insert(format!("t:{target}"));
            }
            _ => {}
        }
    }
}

/// Histogram key of one action: its p-code name without operands.
fn action_name(a: &Action) -> String {
    match &a.op {
        Op::Simple => crate::action::simple_name(a.code).unwrap_or("Unknown").to_owned(),
        Op::End => "End".to_owned(),
        Op::GotoFrame(_) => "GotoFrame".to_owned(),
        Op::GetUrl { .. } => "GetURL".to_owned(),
        Op::WaitForFrame { .. } => "WaitForFrame".to_owned(),
        Op::SetTarget(_) => "SetTarget".to_owned(),
        Op::GoToLabel(_) => "GoToLabel".to_owned(),
        Op::Push { .. } => "Push".to_owned(),
        Op::Jump { .. } => "Jump".to_owned(),
        Op::If { .. } => "If".to_owned(),
        Op::GetUrl2 { .. } => "GetURL2".to_owned(),
        Op::GotoFrame2 { .. } => "GotoFrame2".to_owned(),
        Op::WaitForFrame2 { .. } => "WaitForFrame2".to_owned(),
        Op::ConstantPool(_) => "ConstantPool".to_owned(),
        Op::DefineFunction { .. } => "DefineFunction".to_owned(),
        Op::With { .. } => "With".to_owned(),
        Op::StoreRegister(_) => "StoreRegister".to_owned(),
        Op::DefineFunction2(_) => "DefineFunction2".to_owned(),
        Op::Try(_) => "Try".to_owned(),
        Op::StrictMode(_) => "StrictMode".to_owned(),
        Op::Unknown(_) => format!("Unknown_{:02x}", a.code),
    }
}

/// Resolved constant text of a push value, or `None` for registers/implicit values.
fn constant_text(v: &Value, pool: Option<&[String]>) -> Option<String> {
    match v {
        Value::Str(s) => Some(format!("s:{s}")),
        Value::Constant(i) => pool.and_then(|p| p.get(*i as usize)).map(|s| format!("s:{s}")),
        Value::Int(i) => Some(format!("i:{i}")),
        Value::Double(d) => Some(format!("d:{}", d.to_bits())),
        Value::Float(f) => Some(format!("f:{}", f.to_bits())),
        Value::Bool(b) => Some(format!("b:{b}")),
        Value::Null => Some("null".to_owned()),
        Value::Undefined => Some("undefined".to_owned()),
        Value::Register(_) => None,
    }
}

/// Line-set similarity of two normalized p-code listings, in basis points (`0..=10_000`).
///
/// Computed as a multiset (bag) Jaccard over lines: for each distinct line, the smaller of
/// the two counts contributes to the intersection and the larger to the union. This keeps
/// the score stable under line reordering, which label renumbering can produce.
pub(super) fn pcode_similarity_bps(old_lines: &[String], new_lines: &[String]) -> u16 {
    if old_lines.is_empty() && new_lines.is_empty() {
        return 10_000;
    }
    let mut old_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for l in old_lines {
        *old_counts.entry(l.as_str()).or_insert(0) += 1;
    }
    let mut new_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for l in new_lines {
        *new_counts.entry(l.as_str()).or_insert(0) += 1;
    }
    let mut overlap = 0usize;
    let mut total = 0usize;
    for (line, &old_n) in &old_counts {
        let new_n = new_counts.get(line).copied().unwrap_or(0);
        overlap += old_n.min(new_n);
        total += old_n.max(new_n);
    }
    for (line, &new_n) in &new_counts {
        if !old_counts.contains_key(line) {
            total += new_n;
        }
    }
    if total == 0 {
        return 10_000;
    }
    ((overlap as u64 * 10_000) / total as u64).min(10_000) as u16
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abc::{Exception, MethodInfo, Multiname};
    use crate::action::Charset;

    /// A minimal ABC with one method body: getlocal1; returnvalue, plus one multiname `x`
    /// in a public namespace and one string constant.
    fn test_abc(code: Vec<u8>) -> Abc {
        let mut abc = Abc::empty();
        abc.constants.strings = vec![String::new(), "x".to_owned()];
        abc.constants.namespaces = vec![
            crate::abc::Namespace { kind: 0, name: 0 },
            crate::abc::Namespace {
                kind: crate::abc::ns_kind::PACKAGE,
                name: 0,
            },
        ];
        abc.constants.multinames = vec![Multiname::QName {
            attr: false,
            ns: 1,
            name: 1,
        }];
        abc.methods = vec![MethodInfo {
            param_types: vec![],
            return_type: 0,
            name: 0,
            flags: 0,
            optional: vec![],
            param_names: vec![],
        }];
        abc.bodies = vec![MethodBody {
            method: 0,
            max_stack: 2,
            max_regs: 2,
            init_scope_depth: 1,
            max_scope_depth: 2,
            code,
            exceptions: vec![],
            traits: vec![],
        }];
        abc.body_of = vec![Some(0)];
        abc
    }

    fn one_method(abc: &mut Abc, code: Vec<u8>) {
        abc.methods = vec![MethodInfo {
            param_types: vec![],
            return_type: 0,
            name: 0,
            flags: 0,
            optional: vec![],
            param_names: vec![],
        }];
        abc.bodies = vec![MethodBody {
            method: 0,
            max_stack: 2,
            max_regs: 4,
            init_scope_depth: 1,
            max_scope_depth: 2,
            code,
            exceptions: vec![],
            traits: vec![],
        }];
        abc.body_of = vec![Some(0)];
    }

    #[test]
    fn short_and_long_local_forms_agree() {
        // getlocal1; returnvalue  vs  getlocal 1; returnvalue
        let short = format_as3_method_pcode(&test_abc(vec![0xd1, 0x48]), 0, false);
        let long = format_as3_method_pcode(&test_abc(vec![0x62, 0x01, 0x48]), 0, false);
        assert_eq!(short, long);
        assert_eq!(short, vec!["getlocal r0", "returnvalue"]);
    }

    #[test]
    fn register_renumber_absorbs_slot_shift() {
        // Regression: getlocal1/setlocal1 rewritten to getlocal2/setlocal2 (same live slot
        // with an extra parameter) must normalize identically.
        let mut old = test_abc(vec![0xd1, 0xd5, 0x48]); // getlocal1; setlocal1; returnvalue
        let mut new = test_abc(vec![0xd2, 0xd6, 0x48]); // getlocal2; setlocal2; returnvalue
                                                        // Give the new side one parameter so its raw slot 2 corresponds to the old slot 1.
        new.methods[0].param_types = vec![0];
        one_method(&mut old, vec![0xd1, 0xd5, 0x48]);
        one_method(&mut new, vec![0xd2, 0xd6, 0x48]);
        assert_eq!(format_as3_method_pcode(&old, 0, false), format_as3_method_pcode(&new, 0, false));
        // Strict mode keeps raw register numbers, so the difference stays visible.
        assert_ne!(format_as3_method_pcode(&old, 0, true), format_as3_method_pcode(&new, 0, true));
    }

    #[test]
    fn inserted_nops_do_not_shift_labels() {
        // jump +0; returnvalue  vs  jump +0; nop; returnvalue: the jump target and the
        // returnvalue line must match after normalization.
        let old = test_abc(vec![0x10, 0x00, 0x00, 0x00, 0x48]);
        let new = test_abc(vec![0x10, 0x00, 0x00, 0x00, 0x02, 0x48]);
        assert_eq!(format_as3_method_pcode(&old, 0, false), format_as3_method_pcode(&new, 0, false));
        // Strict: offsets differ.
        assert_ne!(format_as3_method_pcode(&old, 0, true), format_as3_method_pcode(&new, 0, true));
    }

    #[test]
    fn damaged_byte_shows_as_unknown_not_nop() {
        // returnvoid; 0x7c (undefined opcode): the byte fill must surface as Unknown(0x7c),
        // not silently normalize to nop.
        let abc = test_abc(vec![0x47, 0x7c]);
        let lines = format_as3_method_pcode(&abc, 0, false);
        assert!(
            lines.iter().any(|l| l.contains("Unknown(0x7c") || l.contains("undecoded")),
            "{lines:?}"
        );
    }

    #[test]
    fn exception_line_has_type_and_bounds() {
        let mut abc = test_abc(vec![0xd1, 0x48]);
        abc.bodies[0].exceptions = vec![Exception {
            start: 0,
            end: 1,
            target: 1,
            type_name: 1,
            var_name: 1,
        }];
        let lines = format_as3_method_pcode(&abc, 0, false);
        let catch = lines.iter().find(|l| l.starts_with("catch ")).expect("catch line");
        assert!(catch.contains("from L0 to L1 in L1"), "{catch}");
    }

    #[test]
    fn negative_zero_double_is_exact() {
        let neg = double_text(&-0.0);
        assert_eq!(neg, "-0.0");
        assert_ne!(double_text(&0.0), neg);
    }

    // -- AS2 -----------------------------------------------------------------

    fn as2_list(items: Vec<(u8, Op)>) -> ActionList {
        let mut actions = Vec::new();
        let mut address = 0u64;
        for (code, op) in items {
            let mut a = Action::new(code, op);
            a.address = address;
            address += a.total_len();
            actions.push(a);
        }
        ActionList {
            actions,
            charset: Charset::Utf8,
            version: 6,
        }
    }

    #[test]
    fn as2_labels_and_push_normalize() {
        // Push "hi"; Jump to the next action; Push "lo"
        let old = as2_list(vec![
            (
                0x96,
                Op::Push {
                    values: vec![Value::Str("hi".into())],
                    pool: None,
                },
            ),
            (
                0x99,
                Op::Jump {
                    offset: 0,
                    deobfuscate: false,
                },
            ),
            (
                0x96,
                Op::Push {
                    values: vec![Value::Str("lo".into())],
                    pool: None,
                },
            ),
            (0x00, Op::End),
        ]);
        let lines = format_as2_pcode(&old, false, None);
        assert!(lines.iter().any(|l| l == "Push \"hi\""), "{lines:?}");
        assert!(lines.iter().any(|l| l == "Jump L0"), "{lines:?}");
        // Strict keeps the raw address label of the jump target.
        let strict = format_as2_pcode(&old, true, None);
        assert!(strict.iter().any(|l| l.starts_with("loc00")), "{strict:?}");
    }

    #[test]
    fn as2_nested_function_block() {
        // DefineFunction "f" (code_size covers one Push) then End.
        let list = as2_list(vec![
            (
                0x9b,
                Op::DefineFunction {
                    name: "f".into(),
                    params: vec![],
                    code_size: 8,
                },
            ),
            (
                0x96,
                Op::Push {
                    values: vec![Value::Int(1)],
                    pool: None,
                },
            ),
            (0x00, Op::End),
        ]);
        let lines = format_as2_pcode(&list, false, None);
        // The container action's own source line already ends with `{`; normalization
        // must not add a second bare brace.
        assert!(
            lines.iter().any(|l| l.starts_with("DefineFunction") && l.ends_with('{')),
            "{lines:?}"
        );
        assert!(!lines.iter().any(|l| l == "{"), "no stray bare brace: {lines:?}");
        assert!(lines.iter().filter(|l| l.as_str() == "}").count() == 1, "{lines:?}");
    }

    #[test]
    fn as2_try_catch_finally_closes_and_normalizes_registers() {
        let make = |register| {
            as2_list(vec![
                (
                    0x8f,
                    Op::Try(Box::new(crate::action::Try {
                        catch_in_register: true,
                        finally_flag: true,
                        catch_flag: true,
                        catch_name: None,
                        catch_register: register,
                        try_size: 1,
                        catch_size: 1,
                        finally_size: 1,
                    })),
                ),
                (0x04, Op::Simple),
                (0x05, Op::Simple),
                (0x06, Op::Simple),
                (0x87, Op::StoreRegister(register)),
                (0x00, Op::End),
            ])
        };
        let a = make(3);
        let b = make(8);
        let lines = format_as2_pcode(&a, false, None);
        assert_eq!(
            lines,
            [
                "Try r0 {",
                "NextFrame",
                "}",
                "Catch {",
                "PrevFrame",
                "}",
                "Finally {",
                "Play",
                "}",
                "StoreRegister r0",
                "End"
            ]
        );
        assert_eq!(lines, format_as2_pcode(&b, false, None));
        assert_ne!(format_as2_pcode(&a, true, None), format_as2_pcode(&b, true, None));
    }

    #[test]
    fn as2_fingerprint_resolves_constants() {
        let list = as2_list(vec![
            (0x88, Op::ConstantPool(vec!["alpha".into()])),
            (
                0x96,
                Op::Push {
                    values: vec![Value::Constant(0), Value::Register(1)],
                    pool: None,
                },
            ),
            (0x00, Op::End),
        ]);
        let mut opcodes = BTreeMap::new();
        let mut constants = BTreeSet::new();
        as2_fingerprint(&list, &mut opcodes, &mut constants);
        assert_eq!(opcodes.get("ConstantPool"), Some(&1));
        assert_eq!(opcodes.get("Push"), Some(&1));
        assert!(constants.contains("s:alpha"), "{constants:?}");
        assert!(!constants.iter().any(|c| c.starts_with("r")), "registers are not constants");
    }

    #[test]
    fn as3_fingerprint_counts_one_method_canonically() {
        // Method 0 uses the short getlocal1 form; method 1 uses the long form with the
        // same slot. Both histograms count `getlocal` once (no recursion into other
        // methods: the caller's graph traversal handles that).
        let mut abc = test_abc(vec![0xd1, 0x48]); // getlocal1; returnvalue
        abc.methods.push(MethodInfo {
            param_types: vec![],
            return_type: 0,
            name: 0,
            flags: 0,
            optional: vec![],
            param_names: vec![],
        });
        abc.bodies.push(MethodBody {
            method: 1,
            max_stack: 1,
            max_regs: 1,
            init_scope_depth: 1,
            max_scope_depth: 2,
            code: vec![0x62, 0x01, 0x48],
            exceptions: vec![],
            traits: vec![],
        });
        abc.body_of.push(Some(1));
        let mut opcodes = BTreeMap::new();
        let mut constants = BTreeSet::new();
        as3_method_fingerprint(&abc, 0, &mut opcodes, &mut constants);
        assert_eq!(opcodes.get("getlocal"), Some(&1));
        assert_eq!(opcodes.get("returnvalue"), Some(&1));
        let mut long = BTreeMap::new();
        let mut long_constants = BTreeSet::new();
        as3_method_fingerprint(&abc, 1, &mut long, &mut long_constants);
        assert_eq!(long, opcodes);
    }

    #[test]
    fn similarity_bps_basics() {
        assert_eq!(pcode_similarity_bps(&[], &[]), 10_000);
        let a = vec!["getlocal p1".to_owned(), "returnvalue".to_owned()];
        assert_eq!(pcode_similarity_bps(&a, &a), 10_000);
        let b = vec!["getlocal p1".to_owned(), "kill r0".to_owned(), "returnvalue".to_owned()];
        let score = pcode_similarity_bps(&a, &b);
        assert!(score > 5000 && score < 10_000, "{score}");
        assert_eq!(pcode_similarity_bps(&a, &["x".to_owned()]), 0);
    }

    #[test]
    fn similarity_ignores_line_order() {
        let a = vec!["a".to_owned(), "b".to_owned()];
        let b = vec!["b".to_owned(), "a".to_owned()];
        assert_eq!(pcode_similarity_bps(&a, &b), 10_000);
    }
}
