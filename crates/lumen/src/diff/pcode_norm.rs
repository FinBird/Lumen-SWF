//! Normalized p-code text and fingerprints for script diffing.
//!
//! Unlike [`crate::abc::pcode`] and [`crate::action::pcode`] (raw inventory listings), this
//! module renders p-code for *comparison*: constant-pool indices are resolved to values,
//! branch targets become stable labels, and (unless `strict`) register numbers are canonical
//! and debug instructions are erased, so that semantically equal code produces equal text.
//! Damaged bytecode is kept visible instead of silently normalizing to `nop`.

mod avm1;
mod body;
mod events;
mod method_identity;
mod slots;

use std::borrow::Cow;
use std::sync::OnceLock;

use rustc_hash::FxHashMap;

use crate::abc::names::NameCache;
use crate::abc::opcodes::{
    decode_instruction_at_in, disassemble_checked_raw, target_i64, Dialect, DisasmItem, Disassembly,
    Instruction, Operand,
};
use crate::abc::{Abc, MethodBody};
use crate::action::{ActionList, Op, Value};

use self::events::StringRef;
use self::method_identity::MethodIdentities;

pub(super) use self::avm1::format_as2_pcode;
pub(super) use self::body::{encode_body, render_body};
pub(super) use self::events::CanonEncoder;
pub(super) use self::slots::{declared_slot, effective_slots, SlotDispResolver};

const CANON_NAN64: u64 = 0x7ff8_0000_0000_0000;
const CANON_NAN32: u32 = 0x7fc0_0000;

fn hash_tag_str(tag: u8, value: &str) -> u128 {
    let mut bytes = Vec::with_capacity(value.len() + 10);
    CanonEncoder::new(&mut bytes, tag).text(value);
    crate::digest::short(&bytes)
}

fn hash_tag_i64(tag: u8, value: i64) -> u128 {
    let mut bytes = [0; 10];
    bytes[..2].copy_from_slice(&[1, tag]);
    bytes[2..].copy_from_slice(&value.to_le_bytes());
    crate::digest::short(&bytes)
}

fn hash_tag_u32(tag: u8, value: u32) -> u128 {
    let mut bytes = [0; 6];
    bytes[..2].copy_from_slice(&[1, tag]);
    bytes[2..].copy_from_slice(&value.to_le_bytes());
    crate::digest::short(&bytes)
}

fn hash_double_bits(tag: u8, n: f64, preserve_nan_bits: bool) -> u128 {
    let bits = if n.is_nan() && !preserve_nan_bits { CANON_NAN64 } else { n.to_bits() };
    hash_tag_i64(tag, bits as i64)
}

fn hash_float_bits(tag: u8, n: f32, preserve_nan_bits: bool) -> u128 {
    let bits = if n.is_nan() && !preserve_nan_bits { CANON_NAN32 } else { n.to_bits() };
    hash_tag_u32(tag, bits)
}

/// Shared name and member caches for the two AVM2 comparison modes.
pub(super) struct AbcFastPools {
    pub raw_names: NameCache,
    pub norm_names: NameCache,
    pub norm_resolver: SlotDispResolver,
    multinames: [Vec<OnceLock<String>>; 2],
    method_identities: OnceLock<MethodIdentities>,
}

impl AbcFastPools {
    pub(super) fn new(abc: &Abc) -> Self {
        let raw_names = abc.build_name_cache(false);
        let norm_names = abc.build_name_cache(true);
        let norm_resolver = SlotDispResolver::new(abc, &norm_names, true);
        let multinames = std::array::from_fn(|_| (0..abc.constants.multinames.len()).map(|_| OnceLock::new()).collect());
        Self { raw_names, norm_names, norm_resolver, multinames, method_identities: OnceLock::new() }
    }

    fn multiname<'a>(&'a self, abc: &Abc, idx: usize, strict: bool) -> Cow<'a, str> {
        let names = if strict { &self.raw_names } else { &self.norm_names };
        if let Some(value) = self.multinames[usize::from(strict)].get(idx) {
            Cow::Borrowed(value.get_or_init(|| names.multiname(abc, idx, !strict)))
        } else {
            Cow::Owned(names.multiname(abc, idx, !strict))
        }
    }

    fn static_method<'a>(&'a self, abc: &Abc, idx: usize) -> Cow<'a, str> {
        let methods = self.method_identities.get_or_init(|| MethodIdentities::new(abc, &self.norm_names));
        methods.get(idx).map_or_else(|| format!("missing-method#{idx}").into(), Cow::Borrowed)
    }
}

pub(super) fn string_ref(abc: &Abc, idx: usize) -> StringRef<'_> {
    if idx == 0 {
        StringRef::Null
    } else if let Some(s) = abc.constants.string(idx) {
        StringRef::Value(s)
    } else {
        StringRef::Missing(idx as u64)
    }
}

pub(super) fn string_text(abc: &Abc, idx: usize) -> String {
    string_ref(abc, idx).to_string()
}

/// Use the linear decoder only if every in-body entry point hits an instruction boundary.
/// All diff consumers use the same recovery path for ambiguous or damaged bytecode.
pub(super) fn decode_body(abc: &Abc, body: &MethodBody) -> Disassembly {
    let dialect = Dialect::of(abc.major, abc.minor);
    let recover = || {
        let handlers: Vec<_> = body.exceptions.iter().map(|e| e.target).collect();
        disassemble_checked_raw(&body.code, &handlers, dialect)
    };
    let mut items = Vec::new();
    let mut ops = Vec::new();
    let mut offset = 0;
    while offset < body.code.len() {
        let Some((def, len)) = decode_instruction_at_in(&body.code, offset, dialect, &mut ops) else {
            return recover();
        };
        items.push(DisasmItem::Decoded(Instruction {
            offset, len, code: def.code, name: def.name, kinds: def.operands, operands: ops.clone(),
        }));
        offset += len;
    }
    let is_interior = |target: usize| {
        target < body.code.len() && items.binary_search_by_key(&target, DisasmItem::offset).is_err()
    };
    let mut targets = items.iter().filter_map(DisasmItem::as_instruction).flat_map(|ins| {
        (0..ins.operands.len()).filter_map(move |i| target_i64(ins, i).and_then(|t| usize::try_from(t).ok()))
    });
    if body.exceptions.iter().any(|e| is_interior(e.target)) || targets.any(is_interior) {
        return recover();
    }
    Disassembly { items, has_failures: false }
}

pub(super) struct MethodIds {
    root: usize,
    closures: FxHashMap<usize, usize>,
    next_id: usize,
}

impl MethodIds {
    pub(super) fn new(root: usize) -> Self {
        Self {
            root,
            closures: FxHashMap::default(),
            next_id: 0,
        }
    }

    pub(super) fn from_graph(iter: impl IntoIterator<Item = usize>) -> Self {
        let mut iter = iter.into_iter();
        let mut ids = Self::new(iter.next().unwrap_or(0));
        for method in iter {
            ids.closures.insert(method, ids.next_id);
            ids.next_id += 1;
        }
        ids
    }

    pub(super) fn format_newfunction(&mut self, idx: usize, len: usize) -> String {
        if idx >= len {
            return format!("missing-method#{idx}");
        }
        if idx == self.root {
            return "method#self".to_owned();
        }
        let id = if let Some(&existing) = self.closures.get(&idx) {
            existing
        } else {
            let id = self.next_id;
            self.next_id += 1;
            self.closures.insert(idx, id);
            id
        };
        format!("method#{id}")
    }
}

#[cfg(test)]
fn format_as3_method_pcode(abc: &Abc, method_idx: usize, strict: bool) -> Vec<String> {
    let Some(body) = abc.body(method_idx) else { return Vec::new(); };
    let pools = AbcFastPools::new(abc);
    let mut lines = Vec::new();
    render_body(&mut lines, abc, &pools, body, &decode_body(abc, body), strict, &mut MethodIds::new(method_idx));
    lines
}

/// Accumulates the opcode histogram and resolved constant set of exactly one AS3 method
/// (no closure recursion: the caller's method graph drives traversal with a visited set),
/// for fuzzy rename matching.
#[cfg(test)]
fn as3_method_fingerprint(abc: &Abc, pools: &AbcFastPools, method_idx: usize, opcodes: &mut FxHashMap<u16, usize>, constants: &mut Vec<u128>) {
    if let Some(body) = abc.body(method_idx) {
        as3_body_fingerprint(abc, pools, &decode_body(abc, body), opcodes, constants, &mut Vec::new());
    }
}

pub(super) fn as3_body_fingerprint(abc: &Abc, pools: &AbcFastPools, disasm: &Disassembly, opcodes: &mut FxHashMap<u16, usize>, constants: &mut Vec<u128>, immediates: &mut Vec<u128>) {
    for item in &disasm.items {
        let DisasmItem::Decoded(ins) = item else {
            continue;
        };
        if body::erased(ins.code) {
            continue;
        }
        *opcodes.entry(u16::from(body::canonical_opcode(ins.code))).or_insert(0) += 1;
        match ins.code {
            0x24 | 0x25 => immediates.push(hash_tag_i64(b'i', ins.operands.first().copied().unwrap_or(0))),
            0x28 => immediates.push(hash_double_bits(b'd', f64::NAN, false)),
            _ => {}
        }
        for (kind, &v) in ins.kinds.iter().zip(&ins.operands) {
            let idx = v as usize;
            match *kind {
                Operand::StringIndex => constants.push(hash_tag_str(b's', &string_text(abc, idx))),
                Operand::IntIndex => {
                    let h = abc.constants.ints.get(idx).map_or_else(
                        || if idx == 0 { hash_tag_i64(b'i', 0) } else { hash_tag_i64(b'?', v) },
                        |&n| hash_tag_i64(b'i', i64::from(n)),
                    );
                    constants.push(h);
                    immediates.push(h);
                }
                Operand::UintIndex => constants.push(abc.constants.uints.get(idx).map_or_else(
                    || if idx == 0 { hash_tag_u32(b'u', 0) } else { hash_tag_i64(b'?', v) },
                    |&n| hash_tag_u32(b'u', n),
                )),
                Operand::DoubleIndex => {
                    let h = abc.constants.doubles.get(idx).map_or_else(
                        || if idx == 0 { hash_double_bits(b'd', f64::NAN, false) } else { hash_tag_i64(b'?', v) },
                        |&n| hash_double_bits(b'd', n, false),
                    );
                    constants.push(h);
                    immediates.push(h);
                }
                Operand::MultinameIndex if idx != 0 => constants.push(hash_tag_str(b'm', &pools.multiname(abc, idx, false))),
                Operand::NamespaceIndex if idx != 0 => constants.push(hash_tag_str(b'n', pools.norm_names.ns(idx))),
                _ => {}
            }
        }
    }
}

/// Accumulates the action histogram and resolved constant set of one AS1/2 action list,
/// tracking sequential `ConstantPool` blocks.
pub(super) fn as2_fingerprint(actions: &ActionList, opcodes: &mut FxHashMap<u16, usize>, constants: &mut Vec<u128>) {
    let mut current_pool: Option<&[String]> = None;
    for a in &actions.actions {
        if a.ignored {
            continue;
        }
        let op_key = match &a.op {
            Op::Unknown(_) => 0x0100 | (a.code as u16),
            _ => a.code as u16,
        };
        *opcodes.entry(op_key).or_insert(0) += 1;
        match &a.op {
            Op::ConstantPool(c) => {
                current_pool = Some(c.as_slice());
            }
            Op::Push { values, pool } => {
                let p = pool.as_deref().map(Vec::as_slice).or(current_pool);
                for v in values {
                    if let Some(h) = constant_hash_as2(v, p) {
                        constants.push(h);
                    }
                }
            }
            Op::GoToLabel(s) => constants.push(hash_tag_str(b'L', s)),
            Op::GetUrl { url, target } => {
                constants.push(hash_tag_str(b'U', url));
                constants.push(hash_tag_str(b'T', target));
            }
            _ => {}
        }
    }
}

fn constant_hash_as2(v: &Value, pool: Option<&[String]>) -> Option<u128> {
    match v {
        Value::Str(s) => Some(hash_tag_str(b's', s)),
        Value::Constant(i) => pool.and_then(|p| p.get(*i as usize)).map(|s| hash_tag_str(b's', s)),
        Value::Int(i) => Some(hash_tag_i64(b'i', *i)),
        Value::Double(d) => Some(hash_double_bits(b'd', *d, true)),
        Value::Float(f) => Some(hash_float_bits(b'f', *f, true)),
        Value::Bool(b) => Some(hash_tag_u32(b'b', u32::from(*b))),
        Value::Null => Some(hash_tag_u32(b'0', 0)),
        Value::Undefined => Some(hash_tag_u32(b'0', 1)),
        Value::Register(_) => None,
    }
}

/// Line-set similarity of two normalized p-code listings, in basis points (`0..=10_000`).
pub(super) fn pcode_similarity_bps(old_lines: &[String], new_lines: &[String]) -> u16 {
    if old_lines.is_empty() && new_lines.is_empty() {
        return 10_000;
    }
    let mut old_counts: FxHashMap<&str, usize> =
        FxHashMap::with_capacity_and_hasher(old_lines.len(), Default::default());
    for l in old_lines {
        *old_counts.entry(l.as_str()).or_insert(0) += 1;
    }
    let mut new_counts: FxHashMap<&str, usize> =
        FxHashMap::with_capacity_and_hasher(new_lines.len(), Default::default());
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
    use crate::action::{Action, Charset};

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
        let short = format_as3_method_pcode(&test_abc(vec![0xd1, 0x48]), 0, false);
        let long = format_as3_method_pcode(&test_abc(vec![0x62, 0x01, 0x48]), 0, false);
        assert_eq!(short, long);
        assert_eq!(short, vec!["scope init=1 max=2", "getlocal r0", "returnvalue"]);
    }

    #[test]
    fn register_renumber_absorbs_slot_shift() {
        let mut old = test_abc(vec![0xd1, 0xd5, 0x48]);
        let mut new = test_abc(vec![0xd2, 0xd6, 0x48]);
        new.methods[0].param_types = vec![0];
        one_method(&mut old, vec![0xd1, 0xd5, 0x48]);
        one_method(&mut new, vec![0xd2, 0xd6, 0x48]);
        assert_eq!(format_as3_method_pcode(&old, 0, false), format_as3_method_pcode(&new, 0, false));
        assert_ne!(format_as3_method_pcode(&old, 0, true), format_as3_method_pcode(&new, 0, true));
    }

    #[test]
    fn inserted_nops_do_not_shift_labels() {
        let old = test_abc(vec![0x10, 0x00, 0x00, 0x00, 0x48]);
        let new = test_abc(vec![0x10, 0x00, 0x00, 0x00, 0x02, 0x48]);
        assert_eq!(format_as3_method_pcode(&old, 0, false), format_as3_method_pcode(&new, 0, false));
        assert_ne!(format_as3_method_pcode(&old, 0, true), format_as3_method_pcode(&new, 0, true));
    }

    #[test]
    fn damaged_byte_shows_as_unknown_not_nop() {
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
        let double_text = |n: &f64, strict| events::number_text(*n, n.to_bits(), 16, "", strict);
        let neg = double_text(&-0.0, false);
        assert_eq!(neg, "-0.0");
        assert_ne!(double_text(&0.0, false), neg);
        assert_eq!(double_text(&f64::NAN, false), "NaN");
        let nan1 = f64::from_bits(0x7ff8_0000_0000_0001);
        let nan2 = f64::from_bits(0x7ff8_0000_0000_0002);
        assert_eq!(double_text(&nan1, false), double_text(&nan2, false));
        assert_ne!(double_text(&nan1, true), double_text(&nan2, true));
    }

    #[test]
    fn zero_pool_indices_and_push_canonicals_match_spec() {
        // pushstring 0 -> "null"; pushint 0 -> pushint 0; pushbyte 0 -> pushint 0; pushnan -> pushdouble NaN
        let abc_a = test_abc(vec![0x2c, 0x00, 0x2d, 0x00, 0x28, 0x47]);
        let abc_b = test_abc(vec![0x2c, 0x00, 0x24, 0x00, 0x2f, 0x00, 0x47]);
        let a = format_as3_method_pcode(&abc_a, 0, false);
        let b = format_as3_method_pcode(&abc_b, 0, false);
        assert_eq!(a, b);
        assert_eq!(
            a,
            vec!["scope init=1 max=2", "pushstring null", "pushint 0", "pushdouble NaN", "returnvoid"]
        );
    }

    #[test]
    fn canonical_strings_keep_null_empty_and_bad_indices_distinct() {
        let canonical = |idx| {
            let mut abc = test_abc(vec![0x2c, idx, 0x48]);
            abc.constants.strings.push(String::new());
            let pools = AbcFastPools::new(&abc);
            let body = &abc.bodies[0];
            let mut bytes = Vec::new();
            let mut encoder = CanonEncoder::new(&mut bytes, 2);
            encode_body(&mut encoder, &abc, &pools, body, &decode_body(&abc, body), false, &mut MethodIds::new(0));
            bytes
        };
        let encodings = [canonical(0), canonical(2), canonical(3), canonical(4)];
        for (i, a) in encodings.iter().enumerate() {
            assert!(encodings[i + 1..].iter().all(|b| a != b));
        }
    }

    #[test]
    fn graph_and_render_follow_the_same_recovered_instruction_boundaries() {
        let mut abc = test_abc(vec![0x10, 1, 0, 0, 0x24, 0x40, 1, 0x47]);
        abc.methods.push(abc.methods[0].clone());
        abc.body_of.push(None);
        let pools = AbcFastPools::new(&abc);
        let graph = crate::diff::index::scripts::method_graph(&abc, &pools, 0);
        assert_eq!(graph.iter().map(|item| item.0).collect::<Vec<_>>(), [0, 1]);
        let (raw, norm) = crate::diff::index::scripts::as3_pcode_both(&abc, &pools, 0, true, true);
        assert!(raw.iter().any(|line| line.contains("newfunction m1")), "{raw:?}");
        assert!(norm.iter().any(|line| line == "newfunction method#0"), "{norm:?}");
    }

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
        let strict = format_as2_pcode(&old, true, None);
        assert!(strict.iter().any(|l| l.starts_with("loc00")), "{strict:?}");
    }

    #[test]
    fn as2_nested_function_block() {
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
        let mut opcodes = FxHashMap::default();
        let mut constants = Vec::new();
        as2_fingerprint(&list, &mut opcodes, &mut constants);
        assert_eq!(opcodes.get(&0x88), Some(&1));
        assert_eq!(opcodes.get(&0x96), Some(&1));
        assert!(constants.contains(&hash_tag_str(b's', "alpha")));
        assert_eq!(constants.len(), 1, "registers are not constants");
    }

    #[test]
    fn as3_fingerprint_counts_one_method_canonically() {
        let mut abc = test_abc(vec![0xd1, 0x48]);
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
        let pools = AbcFastPools::new(&abc);
        let mut opcodes = FxHashMap::default();
        let mut constants = Vec::new();
        as3_method_fingerprint(&abc, &pools, 0, &mut opcodes, &mut constants);
        assert_eq!(opcodes.get(&0x62), Some(&1));
        assert_eq!(opcodes.get(&0x48), Some(&1));
        let mut long = FxHashMap::default();
        let mut long_constants = Vec::new();
        as3_method_fingerprint(&abc, &pools, 1, &mut long, &mut long_constants);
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
