//! ActionScript 3 bytecode (ABC) as found in DoABC/DoABC2 tags.

pub mod asm;
pub mod decomp;
pub mod metadata;
pub mod names;
pub mod opcodes;
pub mod pcode;
pub mod pool;
pub mod scripts;
pub mod stats;
pub mod usages;
pub mod write;

use crate::error::{Error, Result};
use crate::io::Reader;
use crate::tags::{code::*, Tag};

pub mod ns_kind {
    pub const NAMESPACE: u8 = 0x08;
    pub const PRIVATE: u8 = 0x05;
    pub const PACKAGE: u8 = 0x16;
    pub const PACKAGE_INTERNAL: u8 = 0x17;
    pub const PROTECTED: u8 = 0x18;
    pub const EXPLICIT: u8 = 0x19;
    pub const STATIC_PROTECTED: u8 = 0x1a;
    pub const ALL: [u8; 7] = [NAMESPACE, PRIVATE, PACKAGE, PACKAGE_INTERNAL, PROTECTED, EXPLICIT, STATIC_PROTECTED];
}

pub mod mn_kind {
    pub const QNAME: u8 = 0x07;
    pub const QNAME_A: u8 = 0x0d;
    pub const RTQNAME: u8 = 0x0f;
    pub const RTQNAME_A: u8 = 0x10;
    pub const RTQNAME_L: u8 = 0x11;
    pub const RTQNAME_LA: u8 = 0x12;
    pub const MULTINAME: u8 = 0x09;
    pub const MULTINAME_A: u8 = 0x0e;
    pub const MULTINAME_L: u8 = 0x1b;
    pub const MULTINAME_LA: u8 = 0x1c;
    pub const TYPENAME: u8 = 0x1d;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Namespace {
    pub kind: u8,
    pub name: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Multiname {
    QName { attr: bool, ns: usize, name: usize },
    RtqName { attr: bool, name: usize },
    RtqNameL { attr: bool },
    Multiname { attr: bool, name: usize, ns_set: usize },
    MultinameL { attr: bool, ns_set: usize },
    TypeName { name: usize, params: Vec<usize> },
}

impl Multiname {
    pub fn kind(&self) -> u8 {
        use mn_kind::*;
        match self {
            Multiname::QName { attr, .. } => if *attr { QNAME_A } else { QNAME },
            Multiname::RtqName { attr, .. } => if *attr { RTQNAME_A } else { RTQNAME },
            Multiname::RtqNameL { attr } => if *attr { RTQNAME_LA } else { RTQNAME_L },
            Multiname::Multiname { attr, .. } => if *attr { MULTINAME_A } else { MULTINAME },
            Multiname::MultinameL { attr, .. } => if *attr { MULTINAME_LA } else { MULTINAME_L },
            Multiname::TypeName { .. } => TYPENAME,
        }
    }

    pub fn is_attribute(&self) -> bool {
        matches!(
            self,
            Multiname::QName { attr: true, .. }
                | Multiname::RtqName { attr: true, .. }
                | Multiname::RtqNameL { attr: true }
                | Multiname::Multiname { attr: true, .. }
                | Multiname::MultinameL { attr: true, .. }
        )
    }

    /// Multinames whose name or namespace is taken from the stack at runtime.
    pub fn needs_runtime_name(&self) -> bool {
        matches!(self, Multiname::RtqNameL { .. } | Multiname::MultinameL { .. })
    }

    pub fn needs_runtime_ns(&self) -> bool {
        matches!(self, Multiname::RtqName { .. } | Multiname::RtqNameL { .. })
    }
}

/// Constant pools. Index 0 of every pool is the implicit "none" entry.
#[derive(Debug, Default, Clone)]
pub struct Constants {
    pub ints: Vec<i32>,
    pub uints: Vec<u32>,
    pub doubles: Vec<f64>,
    pub decimals: Vec<[u8; 16]>,
    pub floats: Vec<f32>,
    pub strings: Vec<String>,
    pub namespaces: Vec<Namespace>,
    pub ns_sets: Vec<Vec<usize>>,
    pub multinames: Vec<Multiname>,
}

impl Constants {
    pub fn string(&self, i: usize) -> Option<&str> {
        if i == 0 { None } else { self.strings.get(i).map(String::as_str) }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ValueKind {
    pub index: usize,
    pub kind: u8,
}

pub mod method_flags {
    pub const NEED_ARGUMENTS: u8 = 0x01;
    pub const NEED_ACTIVATION: u8 = 0x02;
    pub const NEED_REST: u8 = 0x04;
    pub const HAS_OPTIONAL: u8 = 0x08;
    pub const IGNORE_REST: u8 = 0x10;
    pub const EXPLICIT: u8 = 0x20;
    pub const SET_DXNS: u8 = 0x40;
    pub const HAS_PARAM_NAMES: u8 = 0x80;
}

#[derive(Debug, Clone)]
pub struct MethodInfo {
    pub param_types: Vec<usize>,
    pub return_type: usize,
    pub name: usize,
    pub flags: u8,
    pub optional: Vec<ValueKind>,
    pub param_names: Vec<usize>,
}

#[derive(Debug, Clone)]
pub struct Metadata {
    pub name: usize,
    pub keys: Vec<usize>,
    pub values: Vec<usize>,
}

pub mod trait_attr {
    pub const FINAL: u8 = 0x1;
    pub const OVERRIDE: u8 = 0x2;
    pub const METADATA: u8 = 0x4;
}

#[derive(Debug, Clone)]
pub enum TraitData {
    Slot { slot_id: usize, type_name: usize, value: Option<ValueKind> },
    Const { slot_id: usize, type_name: usize, value: Option<ValueKind> },
    Method { disp_id: usize, method: usize },
    Getter { disp_id: usize, method: usize },
    Setter { disp_id: usize, method: usize },
    Class { slot_id: usize, class: usize },
    Function { slot_id: usize, method: usize },
}

#[derive(Debug, Clone)]
pub struct Trait {
    pub name: usize,
    /// Upper four bits of the kind byte: final, override, metadata.
    pub attrs: u8,
    pub data: TraitData,
    pub metadata: Vec<usize>,
}

impl Trait {
    /// The low nibble of the stored kind byte (the high nibble is `attrs`).
    pub fn kind(&self) -> u8 {
        match &self.data {
            TraitData::Slot { .. } => 0,
            TraitData::Method { .. } => 1,
            TraitData::Getter { .. } => 2,
            TraitData::Setter { .. } => 3,
            TraitData::Class { .. } => 4,
            TraitData::Function { .. } => 5,
            TraitData::Const { .. } => 6,
        }
    }

    pub fn kind_name(&self) -> &'static str {
        match self.data {
            TraitData::Slot { .. } => "slot",
            TraitData::Const { .. } => "const",
            TraitData::Method { .. } => "method",
            TraitData::Getter { .. } => "getter",
            TraitData::Setter { .. } => "setter",
            TraitData::Class { .. } => "class",
            TraitData::Function { .. } => "function",
        }
    }

    pub fn method(&self) -> Option<usize> {
        match self.data {
            TraitData::Method { method, .. } | TraitData::Getter { method, .. } | TraitData::Setter { method, .. } | TraitData::Function { method, .. } => Some(method),
            _ => None,
        }
    }
}

pub mod instance_flags {
    pub const SEALED: u8 = 0x01;
    pub const FINAL: u8 = 0x02;
    pub const INTERFACE: u8 = 0x04;
    pub const PROTECTED_NS: u8 = 0x08;
    pub const NON_NULLABLE: u8 = 0x10;
}

#[derive(Debug, Clone)]
pub struct Instance {
    pub name: usize,
    pub super_name: usize,
    pub flags: u8,
    pub protected_ns: usize,
    pub interfaces: Vec<usize>,
    pub iinit: usize,
    pub traits: Vec<Trait>,
}

#[derive(Debug, Clone)]
pub struct Class {
    pub cinit: usize,
    pub traits: Vec<Trait>,
}

#[derive(Debug, Clone)]
pub struct Script {
    pub init: usize,
    pub traits: Vec<Trait>,
}

#[derive(Debug, Clone)]
pub struct Exception {
    pub start: usize,
    pub end: usize,
    pub target: usize,
    pub type_name: usize,
    pub var_name: usize,
}

#[derive(Debug, Clone)]
pub struct MethodBody {
    pub method: usize,
    pub max_stack: usize,
    pub max_regs: usize,
    pub init_scope_depth: usize,
    pub max_scope_depth: usize,
    pub code: Vec<u8>,
    pub exceptions: Vec<Exception>,
    pub traits: Vec<Trait>,
}

#[derive(Debug, Clone)]
pub struct Abc {
    pub minor: u16,
    pub major: u16,
    pub constants: Constants,
    pub methods: Vec<MethodInfo>,
    pub metadata: Vec<Metadata>,
    pub instances: Vec<Instance>,
    pub classes: Vec<Class>,
    pub scripts: Vec<Script>,
    pub bodies: Vec<MethodBody>,
    /// Method index → body index.
    pub body_of: Vec<Option<usize>>,
}

/// What a raw-inventory caller needs to know about one `Abc::parse_with_notes` run: counts,
/// truncation and references the silent parse path discards. The default `Abc::parse` records
/// none of this and allocates nothing beyond what it always did.
#[derive(Debug, Default, Clone)]
pub struct ParseNotes {
    /// Minor/major version as read (0, 0) until the header parsed.
    pub version: (u16, u16),
    /// Method count declared by method_info, once that count was read.
    pub method_count: usize,
    /// Body count declared by method_body_count, once that count was read.
    pub body_count_declared: usize,
    /// Bodies actually pushed (excludes a truncated tail).
    pub body_count_parsed: usize,
    /// (body index, method index) of bodies whose method is outside `0..method_count`.
    pub method_out_of_range: Vec<(usize, usize)>,
    /// (body index, method index) of bodies for a method that already has one; parsing keeps
    /// the last of them, so earlier entries name bodies silently dropped from `body_of`.
    pub duplicate_method_bodies: Vec<(usize, usize)>,
    /// Body index where reading hit EOF, when the body section is truncated mid-body.
    pub body_truncated_at: Option<usize>,
    /// Bytes between the last parsed item and the end of the data: trailing data on success,
    /// or the unparsed remainder when the body section broke at EOF (measured from the start
    /// of the failing body, so partially consumed varints count as lost too).
    pub trailing_bytes: usize,
    /// On a parse error: the section that was being read and the reader offset where that
    /// section began (for bodies: the start of the failing body).
    pub failed: Option<(&'static str, usize)>,
    /// (pool string index, offset, byte length) of constant-pool strings whose bytes were not
    /// valid UTF-8 and went through `from_utf8_lossy`; the exact original bytes are the slice
    /// `data[offset..offset+len]` of the raw ABC this parse consumed.
    pub lossy_strings: Vec<(usize, usize, usize)>,
}

/// Variable-length unsigned integer: up to five bytes, seven bits each.
pub fn read_u32v(r: &mut Reader) -> Result<u32> {
    let mut v: u64 = 0;
    for i in 0..5 {
        let b = r.u8()?;
        v += ((b & 0x7f) as u64) << (7 * i);
        if b & 0x80 == 0 {
            break;
        }
    }
    Ok(v as u32)
}

pub fn read_u30(r: &mut Reader) -> Result<usize> {
    Ok((read_u32v(r)? & 0x3fff_ffff) as usize)
}

/// Reads an s32, including the sign handling of its fifth byte.
pub fn read_s32v(r: &mut Reader) -> Result<i32> {
    let mut v: i64 = 0;
    let mut shift = 0;
    for _ in 0..5 {
        let b = r.u8()?;
        v += (((b & 0x7f) as i32) << shift) as i64;
        shift += 7;
        if shift == 35 {
            if v >> 31 == 1 {
                v = -(v & 0x7fff_ffff);
            }
            break;
        }
        if b & 0x80 == 0 {
            break;
        }
    }
    Ok(v as i32)
}

fn traits(r: &mut Reader) -> Result<Vec<Trait>> {
    let n = read_u30(r)?;
    let mut out = Vec::with_capacity(n.min(4096));
    for _ in 0..n {
        let name = read_u30(r)?;
        let kind = r.u8()?;
        let attrs = kind >> 4;
        let slot = |r: &mut Reader| -> Result<(usize, usize, Option<ValueKind>)> {
            let slot_id = read_u30(r)?;
            let type_name = read_u30(r)?;
            let vi = read_u30(r)?;
            let value = if vi != 0 { Some(ValueKind { index: vi, kind: r.u8()? }) } else { None };
            Ok((slot_id, type_name, value))
        };
        let data = match kind & 0x0f {
            0 => {
                let (slot_id, type_name, value) = slot(r)?;
                TraitData::Slot { slot_id, type_name, value }
            }
            6 => {
                let (slot_id, type_name, value) = slot(r)?;
                TraitData::Const { slot_id, type_name, value }
            }
            k @ 1..=3 => {
                let disp_id = read_u30(r)?;
                let method = read_u30(r)?;
                match k {
                    1 => TraitData::Method { disp_id, method },
                    2 => TraitData::Getter { disp_id, method },
                    _ => TraitData::Setter { disp_id, method },
                }
            }
            4 => TraitData::Class { slot_id: read_u30(r)?, class: read_u30(r)? },
            5 => TraitData::Function { slot_id: read_u30(r)?, method: read_u30(r)? },
            k => return Err(Error::Other(format!("unknown trait kind {k}"))),
        };
        let mut metadata = Vec::new();
        if attrs & trait_attr::METADATA != 0 {
            let m = read_u30(r)?;
            for _ in 0..m {
                metadata.push(read_u30(r)?);
            }
        }
        out.push(Trait { name, attrs, data, metadata });
    }
    Ok(out)
}

fn pool<T>(r: &mut Reader, zero: T, mut item: impl FnMut(&mut Reader) -> Result<T>) -> Result<Vec<T>> {
    let n = read_u30(r)?;
    let mut v = Vec::with_capacity(n.clamp(1, 1 << 16));
    v.push(zero);
    for _ in 1..n {
        v.push(item(r)?);
    }
    Ok(v)
}

impl Abc {
    /// An ABC with no definitions, for printing items outside AS3.
    pub fn empty() -> Abc {
        Abc { minor: 16, major: 46, constants: Constants::default(), methods: vec![], metadata: vec![], instances: vec![], classes: vec![], scripts: vec![], bodies: vec![], body_of: vec![] }
    }
    /// Parses an ABC, recording nothing. Behavior and allocation are unchanged.
    pub fn parse(data: &[u8]) -> Result<Abc> {
        Self::parse_inner::<false>(data, None)
    }

    /// `parse` for raw-inventory callers: the same result plus a [`ParseNotes`] filled in as
    /// parsing went. The notes record counts, EOF points and out-of-range or duplicate
    /// method/body references that the silent path discards.
    pub fn parse_with_notes(data: &[u8]) -> (Result<Abc>, ParseNotes) {
        let mut notes = ParseNotes::default();
        let res = Self::parse_inner::<true>(data, Some(&mut notes));
        (res, notes)
    }

    fn parse_inner<const RECORD_NOTES: bool>(data: &[u8], mut notes: Option<&mut ParseNotes>) -> Result<Abc> {
        // Last section attempted and the reader offset where it began, kept in plain locals so
        // the non-instrumented path eliminates note tracking at compile time.
        let mut section = "header";
        let mut section_offset = 0usize;
        let res = (|| -> Result<Abc> {
        let mut r = Reader::new(data);
        if RECORD_NOTES {
            section_offset = r.pos();
        }
        let minor = r.u16()?;
        let major = r.u16()?;
        if RECORD_NOTES {
            if let Some(n) = notes.as_deref_mut() {
                n.version = (minor, major);
            }
        }
        let ver = (major, minor);
        if RECORD_NOTES {
            section = "constants";
            section_offset = r.pos();
        }
        let mut string_index = 0usize;
        let mut c = Constants {
            ints: pool(&mut r, 0, read_s32v)?,
            uints: pool(&mut r, 0, read_u32v)?,
            doubles: pool(&mut r, f64::NAN, |r| r.f64())?,
            ..Default::default()
        };
        if minor >= 17 {
            if RECORD_NOTES {
                section = "decimals";
                section_offset = r.pos();
            }
            c.decimals = pool(&mut r, [0; 16], |r| Ok(r.bytes(16)?.try_into().unwrap()))?;
        }
        if ver >= (47, 16) {
            if RECORD_NOTES {
                section = "floats";
                section_offset = r.pos();
            }
            c.floats = pool(&mut r, f32::NAN, |r| r.f32())?;
        }
        if RECORD_NOTES {
            section = "strings";
            section_offset = r.pos();
        }
        c.strings = pool(&mut r, String::new(), |r| {
            let n = read_u30(r)?;
            let bytes = r.bytes(n)?;
            let s = match std::str::from_utf8(bytes) {
                Ok(valid) => valid.to_owned(),
                Err(_) => {
                    if RECORD_NOTES {
                        let start = r.pos() - n;
                        if let Some(nn) = notes.as_deref_mut() {
                            nn.lossy_strings.push((string_index + 1, start, n));
                        }
                    }
                    String::from_utf8_lossy(bytes).into_owned()
                }
            };
            if RECORD_NOTES {
                string_index += 1;
            }
            Ok(s)
        })?;
        if RECORD_NOTES {
            section = "namespaces";
            section_offset = r.pos();
        }
        c.namespaces = pool(&mut r, Namespace { kind: 0, name: 0 }, |r| {
            let kind = r.u8()?;
            let name = if ns_kind::ALL.contains(&kind) { read_u30(r)? } else { 0 };
            Ok(Namespace { kind, name })
        })?;
        if RECORD_NOTES {
            section = "ns-sets";
            section_offset = r.pos();
        }
        c.ns_sets = pool(&mut r, Vec::new(), |r| {
            let n = read_u30(r)?;
            (0..n).map(|_| read_u30(r)).collect()
        })?;
        if RECORD_NOTES {
            section = "multinames";
            section_offset = r.pos();
        }
        c.multinames = pool(&mut r, Multiname::QName { attr: false, ns: 0, name: 0 }, |r| {
            use mn_kind::*;
            let kind = r.u8()?;
            Ok(match kind {
                QNAME | QNAME_A => {
                    let ns = read_u30(r)?;
                    Multiname::QName { attr: kind == QNAME_A, ns, name: read_u30(r)? }
                }
                RTQNAME | RTQNAME_A => Multiname::RtqName { attr: kind == RTQNAME_A, name: read_u30(r)? },
                RTQNAME_L | RTQNAME_LA => Multiname::RtqNameL { attr: kind == RTQNAME_LA },
                MULTINAME | MULTINAME_A => {
                    let name = read_u30(r)?;
                    Multiname::Multiname { attr: kind == MULTINAME_A, name, ns_set: read_u30(r)? }
                }
                MULTINAME_L | MULTINAME_LA => Multiname::MultinameL { attr: kind == MULTINAME_LA, ns_set: read_u30(r)? },
                TYPENAME => {
                    let name = read_u30(r)?;
                    let n = read_u30(r)?;
                    Multiname::TypeName { name, params: (0..n).map(|_| read_u30(r)).collect::<Result<_>>()? }
                }
                k => return Err(Error::Other(format!("unknown multiname kind 0x{k:x}"))),
            })
        })?;

        if RECORD_NOTES {
            section = "methods";
            section_offset = r.pos();
        }
        let n = read_u30(&mut r)?;
        if RECORD_NOTES {
            if let Some(nn) = notes.as_deref_mut() {
                nn.method_count = n;
            }
        }
        let mut methods = Vec::with_capacity(n.min(1 << 16));
        for _ in 0..n {
            let pc = read_u30(&mut r)?;
            let return_type = read_u30(&mut r)?;
            let param_types = (0..pc).map(|_| read_u30(&mut r)).collect::<Result<_>>()?;
            let name = read_u30(&mut r)?;
            let flags = r.u8()?;
            let mut optional = Vec::new();
            if flags & method_flags::HAS_OPTIONAL != 0 {
                let oc = read_u30(&mut r)?;
                for _ in 0..oc {
                    let index = read_u30(&mut r)?;
                    optional.push(ValueKind { index, kind: r.u8()? });
                }
            }
            let mut param_names = vec![0; pc];
            if flags & method_flags::HAS_PARAM_NAMES != 0 {
                for p in param_names.iter_mut() {
                    *p = read_u30(&mut r)?;
                }
            }
            methods.push(MethodInfo { param_types, return_type, name, flags, optional, param_names });
        }

        if RECORD_NOTES {
            section = "metadata";
            section_offset = r.pos();
        }
        let n = read_u30(&mut r)?;
        let mut metadata = Vec::with_capacity(n.min(1 << 16));
        for _ in 0..n {
            let name = read_u30(&mut r)?;
            let vc = read_u30(&mut r)?;
            let keys = (0..vc).map(|_| read_u30(&mut r)).collect::<Result<_>>()?;
            let values = (0..vc).map(|_| read_u30(&mut r)).collect::<Result<_>>()?;
            metadata.push(Metadata { name, keys, values });
        }

        if RECORD_NOTES {
            section = "instances";
            section_offset = r.pos();
        }
        let n = read_u30(&mut r)?;
        let mut instances = Vec::with_capacity(n.min(1 << 16));
        for _ in 0..n {
            let name = read_u30(&mut r)?;
            let super_name = read_u30(&mut r)?;
            let flags = r.u8()?;
            let protected_ns = if flags & instance_flags::PROTECTED_NS != 0 { read_u30(&mut r)? } else { 0 };
            let ic = read_u30(&mut r)?;
            let interfaces = (0..ic).map(|_| read_u30(&mut r)).collect::<Result<_>>()?;
            let iinit = read_u30(&mut r)?;
            instances.push(Instance { name, super_name, flags, protected_ns, interfaces, iinit, traits: traits(&mut r)? });
        }
        if RECORD_NOTES {
            section = "classes";
            section_offset = r.pos();
        }
        let mut classes = Vec::with_capacity(n.min(1 << 16));
        for _ in 0..n {
            let cinit = read_u30(&mut r)?;
            classes.push(Class { cinit, traits: traits(&mut r)? });
        }
        if RECORD_NOTES {
            section = "scripts";
            section_offset = r.pos();
        }
        let n = read_u30(&mut r)?;
        let mut scripts = Vec::with_capacity(n.min(1 << 16));
        for _ in 0..n {
            let init = read_u30(&mut r)?;
            scripts.push(Script { init, traits: traits(&mut r)? });
        }

        if RECORD_NOTES {
            section = "bodies";
            section_offset = r.pos();
        }
        let has_exception_names = ver > (46, 15);
        let n = read_u30(&mut r)?;
        if RECORD_NOTES {
            if let Some(nn) = notes.as_deref_mut() {
                nn.body_count_declared = n;
            }
        }
        let mut bodies = Vec::with_capacity(n.min(1 << 16));
        let mut body_of = vec![None; methods.len()];
        // Lazy duplicate tracker only for out-of-range method indices, allocated only on malformed inputs.
        let mut seen_oob: Option<rustc_hash::FxHashSet<usize>> = None;
        for body_i in 0..n {
            if RECORD_NOTES {
                section_offset = r.pos();
            }
            let body = (|| -> Result<MethodBody> {
                let method = read_u30(&mut r)?;
                let max_stack = read_u30(&mut r)?;
                let max_regs = read_u30(&mut r)?;
                let init_scope_depth = read_u30(&mut r)?;
                let max_scope_depth = read_u30(&mut r)?;
                let len = read_u30(&mut r)?;
                let code = r.bytes(len)?.to_vec();
                let ec = read_u30(&mut r)?;
                let mut exceptions = Vec::with_capacity(ec.min(1024));
                for _ in 0..ec {
                    exceptions.push(Exception {
                        start: read_u30(&mut r)?,
                        end: read_u30(&mut r)?,
                        target: read_u30(&mut r)?,
                        type_name: read_u30(&mut r)?,
                        var_name: if has_exception_names { read_u30(&mut r)? } else { 0 },
                    });
                }
                Ok(MethodBody { method, max_stack, max_regs, init_scope_depth, max_scope_depth, code, exceptions, traits: traits(&mut r)? })
            })();
            match body {
                Ok(b) => {
                    if let Some(slot) = body_of.get_mut(b.method) {
                        if RECORD_NOTES && slot.is_some() {
                            if let Some(nn) = notes.as_deref_mut() {
                                nn.duplicate_method_bodies.push((body_i, b.method));
                            }
                        }
                        *slot = Some(body_i);
                    } else if RECORD_NOTES {
                        if let Some(nn) = notes.as_deref_mut() {
                            nn.method_out_of_range.push((body_i, b.method));
                            if !seen_oob.get_or_insert_with(rustc_hash::FxHashSet::default).insert(b.method) {
                                nn.duplicate_method_bodies.push((body_i, b.method));
                            }
                        }
                    }
                    if RECORD_NOTES {
                        if let Some(nn) = notes.as_deref_mut() {
                            nn.body_count_parsed += 1;
                        }
                    }
                    bodies.push(b);
                }
                Err(Error::Eof) => {
                    if RECORD_NOTES {
                        if let Some(nn) = notes.as_deref_mut() {
                            nn.body_truncated_at = Some(body_i);
                            // Measured from the start of the failing body: partially consumed
                            // varint bytes are lost data too.
                            nn.trailing_bytes = data.len().saturating_sub(section_offset);
                        }
                    }
                    break;
                }
                Err(e) => return Err(e),
            }
        }
        if RECORD_NOTES {
            section = "trailer";
            section_offset = r.pos();
            if let Some(nn) = notes.as_deref_mut() {
                if nn.body_truncated_at.is_none() {
                    nn.trailing_bytes = data.len().saturating_sub(r.pos());
                }
            }
        }
        Ok(Abc { minor, major, constants: c, methods, metadata, instances, classes, scripts, bodies, body_of })
        })();
        if RECORD_NOTES && res.is_err() {
            if let Some(n) = notes.as_deref_mut() {
                n.failed = Some((section, section_offset));
            }
        }
        res
    }

    pub fn body(&self, method: usize) -> Option<&MethodBody> {
        self.body_of.get(method).copied().flatten().and_then(|i| self.bodies.get(i))
    }
}

/// The ABC bytes of a DoABC or DoABC2 tag, and the DoABC2 name.
///
/// The legacy behavior is preserved on purpose: `Reader::string` also terminates at EOF, so a
/// tag cut off inside its name still yields a name and an ABC offset. Full-export paths
/// (`parse_abc_tags`, `SwfToSwc`, `set_abc_bytes`) have always read such tags this way and are
/// not changed. The raw-inventory path uses [`tag_name_range`] instead, which requires the NUL
/// terminator and rejects an EOF-run name — an offset shift moves every byte after it, so
/// inspection keeps the raw tag body rather than an offset guess.
pub fn tag_abc(tag: &Tag) -> Option<(&[u8], Option<String>)> {
    match tag.code {
        DO_ABC => Some((&tag.body[..], None)),
        DO_ABC2 => {
            let mut r = Reader::new(&tag.body);
            r.u32().ok()?;
            let name = r.string().ok()?;
            Some((r.rest(), Some(name)))
        }
        _ => None,
    }
}

/// The DoABC2 name of a tag as `(start, len)` into the tag body: the bytes between the flags
/// word (offset 4) and the NUL terminator behind them. `None` for DoABC, a body too short for
/// the flags word, or a name run to the end of the body without a NUL. Strict where
/// [`tag_abc`] is lenient — opt-in evidence for the raw-inventory path, which keeps the raw
/// tag body of an EOF-terminated name instead of deriving an untrustable ABC offset. The
/// returned bytes are the exact original bytes behind the lossy decoding `tag_abc` reports.
pub fn tag_name_range(tag: &Tag) -> Option<(usize, usize)> {
    if tag.code != DO_ABC2 {
        return None;
    }
    let mut r = Reader::new(&tag.body);
    r.u32().ok()?;
    let start = r.pos();
    while r.pos() < tag.body.len() && tag.body[r.pos()] != 0 {
        r.skip(1).ok()?;
    }
    if r.pos() >= tag.body.len() {
        return None;
    }
    Some((start, r.pos() - start))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn varints() {
        let mut r = Reader::new(&[0xff, 0xff, 0xff, 0xff, 0x0f]);
        assert_eq!(read_u32v(&mut r).unwrap(), u32::MAX);
        let mut r = Reader::new(&[0x7f]);
        assert_eq!(read_s32v(&mut r).unwrap(), 127);
        let mut r = Reader::new(&[0xff, 0xff, 0xff, 0xff, 0x0f]);
        assert_eq!(read_s32v(&mut r).unwrap(), -1);
    }

    /// A minimal valid ABC: version 46.16, one-string pool, one method, no bodies, plus
    /// trailing garbage after the last section.
    fn minimal_abc(trailing: &[u8]) -> Vec<u8> {
        let mut d = Vec::new();
        d.extend_from_slice(&16u16.to_le_bytes()); // minor
        d.extend_from_slice(&46u16.to_le_bytes()); // major
        // int pool: count 1 (only the implicit 0 entry)
        d.push(1);
        // uint pool
        d.push(1);
        // double pool: count 2 — the implicit 0 entry plus one 8-byte double
        d.push(2);
        d.extend_from_slice(&[0; 8]);
        // no decimal/float pools (minor 16)
        // string pool: one empty string
        d.push(1);
        // namespace pool
        d.push(1);
        // ns_set pool
        d.push(1);
        // multiname pool
        d.push(1);
        // method count: 1, param count 0, return type 0, name 0, flags 0
        d.extend_from_slice(&[1, 0, 0, 0, 0]);
        // metadata count 0
        d.push(0);
        // instance count 0; the class count is the same as the instance count, so no
        // separate byte follows
        d.push(0);
        // script count 0
        d.push(0);
        // body count 0
        d.push(0);
        d.extend_from_slice(trailing);
        d
    }

    #[test]
    fn notes_trailing_bytes() {
        let data = minimal_abc(&[0xde, 0xad]);
        let (abc, notes) = Abc::parse_with_notes(&data);
        assert!(abc.is_ok());
        assert_eq!(notes.version, (16, 46));
        assert_eq!(notes.method_count, 1);
        assert_eq!(notes.body_count_declared, 0);
        assert_eq!(notes.body_count_parsed, 0);
        assert_eq!(notes.trailing_bytes, 2);
        assert!(notes.failed.is_none());
        // The default parse result is identical, and its notes stay empty on the record.
        assert_eq!(abc.as_ref().unwrap().scripts.len(), Abc::parse(&data).unwrap().scripts.len());
    }

    #[test]
    fn notes_body_truncated() {
        let mut data = minimal_abc(&[]);
        // Replace the declared body count (0) with 1, then cut the body off: method 0, then
        // stack/regs/scopes, then a code length that runs past the end.
        let n = data.len() - 1;
        data[n] = 1;
        data.extend_from_slice(&[0, 1, 1, 1, 1, 0xff, 0x7f]);
        let (abc, notes) = Abc::parse_with_notes(&data);
        assert!(abc.is_ok());
        assert_eq!(notes.body_count_declared, 1);
        assert_eq!(notes.body_count_parsed, 0);
        assert_eq!(notes.body_truncated_at, Some(0));
        // The remainder is measured from the start of the failing body: the varint bytes the
        // reader already walked are lost data too.
        assert_eq!(notes.trailing_bytes, 7);
    }

    #[test]
    fn notes_out_of_range_and_duplicate_methods() {
        let mut data = minimal_abc(&[]);
        // Replace the declared body count (0) with 3: two bodies claim method 0 (duplicate),
        // the third claims method 9 (out of range, 1 method declared).
        let n = data.len() - 1;
        data[n] = 3;
        for method in [0u8, 0, 9] {
            data.extend_from_slice(&[method, 1, 1, 1, 1, 0, 0, 0]); // stack/regs/scopes, code len 0, exc 0, traits 0
        }
        let (abc, notes) = Abc::parse_with_notes(&data);
        assert!(abc.is_ok());
        assert_eq!(notes.body_count_parsed, 3);
        assert_eq!(notes.duplicate_method_bodies, vec![(1, 0)]);
        assert_eq!(notes.method_out_of_range, vec![(2, 9)]);
        // The mapping keeps the last valid body of method 0 and writes nothing for the
        // out-of-range one, exactly as the silent parse always did.
        assert_eq!(abc.unwrap().body_of, vec![Some(1)]);
    }

    #[test]
    fn notes_failed_section() {
        // Cut the data inside the method section: all constant pools parse, the one declared
        // method is cut off at its first field.
        let data = &minimal_abc(&[])[..20];
        let (abc, notes) = Abc::parse_with_notes(data);
        assert!(abc.is_err());
        assert_eq!(notes.failed.map(|(s, _)| s), Some("methods"));
    }

    #[test]
    fn notes_lossy_strings() {
        // One string of two bytes that are not valid UTF-8; the parse records its pool index
        // and the exact original byte range within the data.
        let mut data = Vec::new();
        data.extend_from_slice(&16u16.to_le_bytes());
        data.extend_from_slice(&46u16.to_le_bytes());
        data.push(1); // ints
        data.push(1); // uints
        data.push(2); // doubles: implicit 0 + one 8-byte double
        data.extend_from_slice(&[0; 8]);
        data.push(4); // strings: implicit 0, "", [ff fe], "A" (count includes the implicit entry)
        data.push(0);
        data.push(2);
        let off = data.len();
        data.extend_from_slice(&[0xff, 0xfe]);
        data.push(1);
        data.push(b'A');
        data.push(1); // namespaces
        data.push(1); // ns_sets
        data.push(1); // multinames
        data.extend_from_slice(&[1, 0, 0, 0, 0]); // one method
        data.push(0); // metadata
        data.push(0); // instances (the class count is the same, no byte of its own)
        data.push(0); // scripts
        data.push(0); // bodies
        let (abc, notes) = Abc::parse_with_notes(&data);
        assert!(abc.is_ok());
        // Pool index 2; the original bytes sit at data[off..off+2].
        assert_eq!(notes.lossy_strings, vec![(2, off, 2)]);
        assert_eq!(&data[off..off + 2], &[0xff, 0xfe]);
        // The silent parse still yields the lossy string, unchanged.
        assert_eq!(Abc::parse(&data).unwrap().constants.strings[2], "\u{fffd}\u{fffd}");
        // Valid strings are not recorded.
        let (_, clean) = Abc::parse_with_notes(&minimal_abc(&[]));
        assert!(clean.lossy_strings.is_empty());
    }

    #[test]
    fn parse_notes_default_allocation_free() {
        // The plain parse produces the same Abc as the instrumented one.
        let data = minimal_abc(&[]);
        let a = Abc::parse(&data).unwrap();
        let (b, _) = Abc::parse_with_notes(&data);
        assert_eq!(a.methods.len(), b.unwrap().methods.len());
    }
}
