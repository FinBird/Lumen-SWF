//! Opcode/constant fingerprints and p-code line similarity.
//!
//! These are comparison-derived values computed from an already decoded method or action list.
//! Pool resolution, register canonicalization and method-ID numbering stay in the parent module:
//! this module only consumes their output, so both raw and normalized renderings share one
//! decoder and one naming path.

use rustc_hash::FxHashMap;

use crate::abc::opcodes::{DisasmItem, Disassembly, Operand};
use crate::abc::Abc;
use crate::action::{ActionList, Op, Value};

use super::body;
use super::events::CanonEncoder;
use super::{string_text, AbcFastPools, CANON_NAN32, CANON_NAN64};

pub(in crate::diff) fn hash_tag_str(tag: u8, value: &str) -> u128 {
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
    let bits = if n.is_nan() && !preserve_nan_bits {
        CANON_NAN64
    } else {
        n.to_bits()
    };
    hash_tag_i64(tag, bits as i64)
}

fn hash_float_bits(tag: u8, n: f32, preserve_nan_bits: bool) -> u128 {
    let bits = if n.is_nan() && !preserve_nan_bits {
        CANON_NAN32
    } else {
        n.to_bits()
    };
    hash_tag_u32(tag, bits)
}

pub(in crate::diff) fn as3_body_fingerprint(
    abc: &Abc,
    pools: &AbcFastPools,
    disasm: &Disassembly,
    opcodes: &mut FxHashMap<u16, usize>,
    constants: &mut Vec<u128>,
    immediates: &mut Vec<u128>,
) {
    for item in &disasm.items {
        let DisasmItem::Decoded(ins) = item else {
            continue;
        };
        if body::erased(ins.code) {
            continue;
        }
        *opcodes
            .entry(u16::from(body::canonical_opcode(ins.code)))
            .or_insert(0) += 1;
        match ins.code {
            0x24 | 0x25 => immediates.push(hash_tag_i64(
                b'i',
                ins.operands.first().copied().unwrap_or(0),
            )),
            0x28 => immediates.push(hash_double_bits(b'd', f64::NAN, false)),
            _ => {}
        }
        for (kind, &v) in ins.kinds.iter().zip(&ins.operands) {
            let idx = v as usize;
            match *kind {
                Operand::StringIndex => constants.push(hash_tag_str(b's', &string_text(abc, idx))),
                Operand::IntIndex => {
                    let h = abc.constants.ints.get(idx).map_or_else(
                        || {
                            if idx == 0 {
                                hash_tag_i64(b'i', 0)
                            } else {
                                hash_tag_i64(b'?', v)
                            }
                        },
                        |&n| hash_tag_i64(b'i', i64::from(n)),
                    );
                    constants.push(h);
                    immediates.push(h);
                }
                Operand::UintIndex => constants.push(abc.constants.uints.get(idx).map_or_else(
                    || {
                        if idx == 0 {
                            hash_tag_u32(b'u', 0)
                        } else {
                            hash_tag_i64(b'?', v)
                        }
                    },
                    |&n| hash_tag_u32(b'u', n),
                )),
                Operand::DoubleIndex => {
                    let h = abc.constants.doubles.get(idx).map_or_else(
                        || {
                            if idx == 0 {
                                hash_double_bits(b'd', f64::NAN, false)
                            } else {
                                hash_tag_i64(b'?', v)
                            }
                        },
                        |&n| hash_double_bits(b'd', n, false),
                    );
                    constants.push(h);
                    immediates.push(h);
                }
                Operand::MultinameIndex if idx != 0 => {
                    constants.push(hash_tag_str(b'm', &pools.multiname(abc, idx, false)))
                }
                Operand::NamespaceIndex if idx != 0 => {
                    constants.push(hash_tag_str(b'n', pools.norm_names.ns(idx)))
                }
                _ => {}
            }
        }
    }
}

/// Accumulates the opcode histogram and resolved constant set of exactly one AS3 method
/// (no closure recursion: the caller's method graph drives traversal with a visited set),
/// for fuzzy rename matching.
#[cfg(test)]
pub(in crate::diff) fn as3_method_fingerprint(
    abc: &Abc,
    pools: &AbcFastPools,
    method_idx: usize,
    opcodes: &mut FxHashMap<u16, usize>,
    constants: &mut Vec<u128>,
) {
    if let Some(body) = abc.body(method_idx) {
        as3_body_fingerprint(
            abc,
            pools,
            &super::decode_body(abc, body),
            opcodes,
            constants,
            &mut Vec::new(),
        );
    }
}

/// Accumulates the action histogram and resolved constant set of one AS1/2 action list,
/// tracking sequential `ConstantPool` blocks.
pub(in crate::diff) fn as2_fingerprint(
    actions: &ActionList,
    opcodes: &mut FxHashMap<u16, usize>,
    constants: &mut Vec<u128>,
) {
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
        Value::Constant(i) => pool
            .and_then(|p| p.get(*i as usize))
            .map(|s| hash_tag_str(b's', s)),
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
pub(in crate::diff) fn pcode_similarity_bps(old_lines: &[String], new_lines: &[String]) -> u16 {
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
