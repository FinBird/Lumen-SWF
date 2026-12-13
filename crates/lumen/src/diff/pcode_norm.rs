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
mod fingerprint;
mod format;
mod method_identity;
mod slots;

use std::borrow::Cow;
use std::sync::OnceLock;

use rustc_hash::FxHashMap;

use crate::abc::names::NameCache;
use crate::abc::opcodes::{
    decode_instruction_at_in, disassemble_checked_raw, target_i64, Dialect, DisasmItem,
    Disassembly, Instruction,
};
use crate::abc::{Abc, MethodBody};

use self::events::StringRef;
use self::method_identity::MethodIdentities;

pub(super) use self::avm1::format_as2_pcode;
pub(super) use self::body::{encode_body, render_body};
pub(super) use self::events::CanonEncoder;
pub(super) use self::fingerprint::{as2_fingerprint, as3_body_fingerprint, pcode_similarity_bps};
pub(super) use self::format::{method_signature, name, value};
pub(super) use self::slots::{declared_slot, effective_slots, SlotDispResolver};

const CANON_NAN64: u64 = 0x7ff8_0000_0000_0000;
const CANON_NAN32: u32 = 0x7fc0_0000;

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
        let multinames = std::array::from_fn(|_| {
            (0..abc.constants.multinames.len())
                .map(|_| OnceLock::new())
                .collect()
        });
        Self {
            raw_names,
            norm_names,
            norm_resolver,
            multinames,
            method_identities: OnceLock::new(),
        }
    }

    fn multiname<'a>(&'a self, abc: &Abc, idx: usize, strict: bool) -> Cow<'a, str> {
        let names = if strict {
            &self.raw_names
        } else {
            &self.norm_names
        };
        if let Some(value) = self.multinames[usize::from(strict)].get(idx) {
            Cow::Borrowed(value.get_or_init(|| names.multiname(abc, idx, !strict)))
        } else {
            Cow::Owned(names.multiname(abc, idx, !strict))
        }
    }

    fn static_method<'a>(&'a self, abc: &Abc, idx: usize) -> Cow<'a, str> {
        let methods = self
            .method_identities
            .get_or_init(|| MethodIdentities::new(abc, &self.norm_names));
        methods
            .get(idx)
            .map_or_else(|| format!("missing-method#{idx}").into(), Cow::Borrowed)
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
        let Some((def, len)) = decode_instruction_at_in(&body.code, offset, dialect, &mut ops)
        else {
            return recover();
        };
        items.push(DisasmItem::Decoded(Instruction {
            offset,
            len,
            code: def.code,
            name: def.name,
            kinds: def.operands,
            operands: ops.clone(),
        }));
        offset += len;
    }
    let is_interior = |target: usize| {
        target < body.code.len()
            && items
                .binary_search_by_key(&target, DisasmItem::offset)
                .is_err()
    };
    let mut targets = items
        .iter()
        .filter_map(DisasmItem::as_instruction)
        .flat_map(|ins| {
            (0..ins.operands.len())
                .filter_map(move |i| target_i64(ins, i).and_then(|t| usize::try_from(t).ok()))
        });
    if body.exceptions.iter().any(|e| is_interior(e.target)) || targets.any(is_interior) {
        return recover();
    }
    Disassembly {
        items,
        has_failures: false,
    }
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
