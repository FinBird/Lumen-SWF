//! Rendering ABC pool entries as the stable text the diff compares.
//!
//! Trait names, signatures, metadata, and slot layouts are all rendered here, and the same
//! rendering feeds the canonical fingerprints used to pair and compare packs. Keeping the
//! single source of truth in one module is what makes the rendered form and the fingerprint
//! form provably agree.

use std::collections::BTreeSet;

use crate::abc::decomp::inspection::Owner;
use crate::abc::names::NameCache;
use crate::abc::opcodes::Disassembly;
use crate::abc::{self, ns_kind, trait_attr, Abc, Trait, TraitData, ValueKind};
use crate::diff::pcode_norm::{
    decode_body, declared_slot, effective_slots, encode_body, render_body, string_ref, string_text,
    AbcFastPools, CanonEncoder, MethodIds,
};


pub(super) fn trait_name(abc: &Abc, t: &Trait) -> String {
    match abc.constants.multinames.get(t.name) {
        Some(abc::Multiname::QName { name, .. } | abc::Multiname::RtqName { name, .. } | abc::Multiname::Multiname { name, .. }) => {
            abc.str(*name).to_owned()
        }
        _ => abc.multiname_pcode(t.name),
    }
}

pub(in crate::diff) fn ns_qualifier(abc: &Abc, names: &NameCache, mn_idx: usize) -> String {
    let ns = match abc.constants.multinames.get(mn_idx) {
        Some(abc::Multiname::QName { ns, .. }) => *ns,
        _ => return String::new(),
    };
    if ns == 0 {
        return String::new();
    }
    let Some(ns_rec) = abc.constants.namespaces.get(ns) else {
        return names.ns(ns).to_owned();
    };
    match ns_rec.kind {
        ns_kind::PACKAGE => abc.str(ns_rec.name).to_owned(),
        ns_kind::NAMESPACE | ns_kind::EXPLICIT => {
            let s = abc.str(ns_rec.name);
            if s.is_empty() {
                names.ns(ns).to_owned()
            } else {
                s.to_owned()
            }
        }
        _ => names.ns(ns).to_owned(),
    }
}

pub(in crate::diff) fn name(abc: &Abc, names: &NameCache, index: usize, strict: bool) -> String {
    if index == 0 {
        "*".into()
    } else {
        names.multiname(abc, index, !strict)
    }
}

pub(in crate::diff) fn value(abc: &Abc, names: &NameCache, value: &ValueKind, strict: bool) -> String {
    let missing = || format!("UnknownDefault(0x{:02x}, {})", value.kind, value.index);
    match value.kind {
        0x01 => Some(format!("Utf8({})", string_text(abc, value.index))),
        0x03 if value.index != 0 && value.index >= abc.constants.ints.len() => Some(missing()),
        0x04 if value.index != 0 && value.index >= abc.constants.uints.len() => Some(missing()),
        0x06 if value.index != 0 && value.index >= abc.constants.doubles.len() => Some(missing()),
        0x02 if abc.minor < 17 && value.index != 0 && value.index >= abc.constants.floats.len() => Some(missing()),
        0x05 | 0x08 | 0x16..=0x1a if value.index != 0 && value.index >= abc.constants.namespaces.len() => Some(missing()),
        0x06 => abc
            .constants
            .doubles
            .get(value.index)
            .map(|n| {
                if !strict && n.is_nan() {
                    "double(nan)".to_string()
                } else {
                    format!("double({:016x})", n.to_bits())
                }
            }),
        0x02 if abc.minor >= 17 => abc
            .constants
            .decimals
            .get(value.index)
            .map(|n| format!("decimal({n:02x?})")),
        0x02 => abc
            .constants
            .floats
            .get(value.index)
            .map(|n| {
                if !strict && n.is_nan() {
                    "float(nan)".to_string()
                } else {
                    format!("float({:08x})", n.to_bits())
                }
            }),
        0x05 | 0x08 | 0x16..=0x1a => Some(format!(
            "{}({})",
            abc::names::ns_kind_name(value.kind),
            names.ns(value.index)
        )),
        _ => None,
    }
    .unwrap_or_else(|| abc::pcode::value_pcode(abc, value))
}

pub(in crate::diff) fn method_signature(abc: &Abc, names: &NameCache, method: usize, strict: bool) -> String {
    let Some(m) = abc.methods.get(method) else {
        return "<missing method>".into();
    };
    let optional_start = m.param_types.len().saturating_sub(m.optional.len());
    let parameters = m
        .param_types
        .iter()
        .enumerate()
        .map(|(i, &index)| {
            let mut parameter = name(abc, names, index, strict);
            if let Some(&n) = m.param_names.get(i).filter(|&&n| n != 0) {
                parameter = format!("{}: {parameter}", string_text(abc, n));
            }
            if let Some(default) = i.checked_sub(optional_start).and_then(|offset| m.optional.get(offset)) {
                parameter.push_str(&format!(" = {}", value(abc, names, default, strict)));
            }
            parameter
        })
        .collect::<Vec<_>>()
        .join(", ");
    let mname = if m.name == 0 {
        String::new()
    } else {
        format!("{} ", string_text(abc, m.name))
    };
    format!(
        "{mname}({parameters}) -> {} [flags {:02x}]",
        name(abc, names, m.return_type, strict),
        m.flags
    )
}

pub(in crate::diff) fn encode_method_declaration(out: &mut CanonEncoder<'_>, abc: &Abc, names: &NameCache, method: usize, strict: bool) {
    let Some(info) = abc.methods.get(method) else {
        out.byte(0);
        out.u64(method as u64);
        return;
    };
    out.byte(1);
    string_ref(abc, info.name).encode(out);
    out.byte(info.flags);
    out.text(&name(abc, names, info.return_type, strict));
    out.u64(info.param_types.len() as u64);
    for &parameter in &info.param_types {
        out.text(&name(abc, names, parameter, strict));
    }
    out.u64(info.param_names.len() as u64);
    for &parameter in &info.param_names {
        string_ref(abc, parameter).encode(out);
    }
    out.u64(info.optional.len() as u64);
    for option in &info.optional {
        out.byte(option.kind);
        out.text(&value(abc, names, option, strict));
    }
}

pub(in crate::diff) fn encode_metadata(out: &mut CanonEncoder<'_>, abc: &Abc, indices: &[usize]) {
    out.u64(indices.len() as u64);
    for &index in indices {
        let Some(metadata) = abc.metadata.get(index) else {
            out.byte(0);
            out.u64(index as u64);
            continue;
        };
        out.byte(1);
        string_ref(abc, metadata.name).encode(out);
        for fields in [&metadata.keys, &metadata.values] {
            out.u64(fields.len() as u64);
            for &field in fields {
                string_ref(abc, field).encode(out);
            }
        }
    }
}

pub(in crate::diff) fn owner_trait<'a>(abc: &'a Abc, owner: &Owner) -> Option<&'a Trait> {
    let Owner::Trait(owner) = owner else { return None; };
    let traits = if owner.class < 0 {
        &abc.scripts.get(owner.script)?.traits
    } else if owner.is_static {
        &abc.classes.get(owner.class as usize)?.traits
    } else {
        &abc.instances.get(owner.class as usize)?.traits
    };
    traits.get(owner.ordinal)
}

/// One trait's metadata rendered twice. `raw` is the report text, byte for byte what it has
/// always been. `drift_key` is the comparison form: identical exactly when two renderings
/// differ only in the positions a rebuild stamps onto a trait, so no caller has to re-parse
/// the text to tell an address shift from a real metadata edit.
///
/// A position marker contributes its name and keys but not its values; anything else
/// contributes the whole entry. That is what keeps a changed key set, an added or removed
/// entry, and a marker whose name or keys cannot be resolved fully semantic.
pub(in crate::diff) struct RenderedMetadata {
    pub raw: String,
    pub drift_key: String,
}

pub(in crate::diff) fn metadata(abc: &Abc, t: &Trait) -> RenderedMetadata {
    let mut raw = Vec::new();
    let mut drift = Vec::new();
    for &index in &t.metadata {
        let Some(m) = abc.metadata.get(index) else {
            let missing = format!("<missing metadata {index}>");
            raw.push(missing.clone());
            drift.push(missing);
            continue;
        };
        let keys: Vec<_> = m.keys.iter().map(|&i| string_text(abc, i)).collect();
        let values: Vec<_> = m.values.iter().map(|&i| string_text(abc, i)).collect();
        let name = string_text(abc, m.name);
        let entry = format!("{name} keys={keys:?} values={values:?}");
        // The whitelist only ever sees resolvable text: an unknown name or key stays semantic.
        let position = abc
            .constants
            .string(m.name)
            .zip(m.keys.iter().map(|&k| abc.constants.string(k)).collect::<Option<Vec<_>>>())
            .is_some_and(|(resolved, resolved_keys)| {
                crate::abc::metadata::classify_metadata(resolved, &resolved_keys).is_compiler_location()
            });
        drift.push(if position { format!("{name} keys={keys:?}") } else { entry.clone() });
        raw.push(entry);
    }
    RenderedMetadata { raw: raw.join(" "), drift_key: drift.join(" ") }
}

pub(in crate::diff) fn trait_signature(
    abc: &Abc,
    names: &NameCache,
    resolver: &crate::diff::pcode_norm::SlotDispResolver,
    t: &Trait,
    class_owner: Option<(usize, bool)>,
    strict: bool,
) -> String {
    let attrs = if strict { t.attrs } else { t.attrs & !trait_attr::METADATA };
    let mut signature = format!("{} [attributes {:x}]", t.kind_name(), attrs);
    match &t.data {
        TraitData::Slot {
            slot_id,
            type_name,
            value: default,
        }
        | TraitData::Const {
            slot_id,
            type_name,
            value: default,
        } => {
            signature.push_str(&format!(" {}", name(abc, names, *type_name, strict)));
            if let Some(default) = default {
                signature.push_str(&format!(" = {}", value(abc, names, default, strict)));
            }
            if strict {
                signature.push_str(&format!(" [slot {slot_id}]"));
            }
        }
        TraitData::Method { disp_id, .. }
        | TraitData::Getter { disp_id, .. }
        | TraitData::Setter { disp_id, .. } => {
            if strict
                || (*disp_id != 0
                    && ((t.attrs & trait_attr::OVERRIDE != 0)
                        || !resolver.disp_resolvable(*disp_id, class_owner)))
            {
                signature.push_str(&format!(" [dispatch {disp_id}]"));
            }
        }
        TraitData::Class { slot_id, .. } | TraitData::Function { slot_id, .. } if strict => {
            signature.push_str(&format!(" [slot {slot_id}]"));
        }
        _ => {}
    }
    signature
}

pub(in crate::diff) fn append_slot_layout(signature: &mut String, t: &Trait, ordinal: usize, slots: Option<&[Option<usize>]>, strict: bool) {
    if strict || slots.is_none() {
        signature.push_str(&format!(" [declaration {ordinal}]"));
    }
    if !strict {
        match (declared_slot(t), slots) {
            (Some(raw), None) => signature.push_str(&format!(" [unresolved slot {raw}]")),
            (Some(0), Some(layout)) => {
                if let Some(id) = layout.get(ordinal).copied().flatten() {
                    signature.push_str(&format!(" [slot {id}]"));
                }
            }
            _ => {}
        }
    }
}

/// Reachable method graph restricted strictly to `newfunction` (`0x40`) closures and body traits
/// (never `callstatic` `0x44`).
pub(in crate::diff) fn method_graph(abc: &Abc, pools: &AbcFastPools, root: usize) -> MethodGraph {
    let mut methods = Vec::new();
    let mut pending = vec![root];
    let mut seen = BTreeSet::new();
    while let Some(method) = pending.pop() {
        if !seen.insert(method) {
            continue;
        }
        let decoded = abc.body(method).map(|body| {
            let decoded = decode_body(abc, body);
            if let Some(slots) = effective_slots(&body.traits) {
                let mut refs: Vec<_> = body.traits.iter().zip(slots).filter_map(|(t, slot)| {
                    Some(((pools.norm_names.multiname(abc, t.name, true), t.kind(), slot), t.method()?))
                }).collect();
                refs.sort_by(|a, b| a.0.cmp(&b.0));
                pending.extend(refs.into_iter().rev().map(|(_, method)| method));
            } else {
                pending.extend(body.traits.iter().rev().filter_map(Trait::method));
            }
            pending.extend(decoded.items.iter().rev().filter_map(|item| {
                let ins = item.as_instruction()?;
                (ins.code == 0x40).then(|| ins.operands.first().copied()).flatten().map(|m| m as usize)
            }));
            decoded
        });
        methods.push((method, decoded));
    }
    methods
}

pub(in crate::diff) type MethodGraph = Vec<(usize, Option<Disassembly>)>;

pub(in crate::diff) fn encode_graph(abc: &Abc, pools: &AbcFastPools, graph: &MethodGraph, strict: bool, bytes: &mut Vec<u8>) {
    let mut out = CanonEncoder::new(bytes, if strict { 1 } else { 2 });
    let mut ids = MethodIds::from_graph(graph.iter().map(|&(method, _)| method));
    out.u64(graph.len() as u64);
    for (ordinal, (method, decoded)) in graph.iter().enumerate() {
        if ordinal != 0 {
            let names = if strict { &pools.raw_names } else { &pools.norm_names };
            encode_method_declaration(&mut out, abc, names, *method, strict);
        }
        let Some((body, disasm)) = abc.body(*method).zip(decoded.as_ref()) else {
            out.byte(u8::from(abc.methods.get(*method).is_none()) * 2);
            if abc.methods.get(*method).is_none() {
                out.u64(*method as u64);
            }
            continue;
        };
        out.byte(1);
        let traits = activation_traits(abc, pools, *method, strict, &mut ids);
        out.u64(traits.len() as u64);
        for (line, tr) in traits {
            out.text(&line);
            encode_metadata(&mut out, abc, &tr.metadata);
        }
        encode_body(&mut out, abc, pools, body, disasm, strict, &mut ids);
    }
}

pub(in crate::diff) fn activation_traits<'a>(abc: &'a Abc, pools: &AbcFastPools, method: usize, strict: bool, ids: &mut MethodIds) -> Vec<(String, &'a Trait)> {
    let Some(body) = abc.body(method) else {
        return Vec::new();
    };
    let names = if strict { &pools.raw_names } else { &pools.norm_names };
    let resolver = &pools.norm_resolver;
    let mut lines = Vec::new();
    let slots = effective_slots(&body.traits);
    for (ordinal, t) in body.traits.iter().enumerate() {
        let mut signature = trait_signature(abc, names, resolver, t, None, strict);
        append_slot_layout(&mut signature, t, ordinal, slots.as_deref(), strict);
        if !strict && declared_slot(t).is_some_and(|id| id != 0) {
            if let Some(id) = slots.as_deref().and_then(|layout| layout[ordinal]) {
                signature.push_str(&format!(" [slot {id}]"));
            }
        }
        if let Some(target) = t.method() {
            let target = if strict { format!("m{target}") } else { ids.format_newfunction(target, abc.methods.len()) };
            signature.push_str(&format!(" [target {target}]"));
        }
        let mut line = format!(
            "activation {} {} {}",
            names.multiname(abc, t.name, !strict),
            signature,
            metadata(abc, t).raw
        );
        if let TraitData::Class { class, .. } = t.data {
            if let Some(inst) = abc.instances.get(class) {
                line.push_str(&format!(
                    " class({}, super={}, flags=0x{:02x})",
                    names.multiname(abc, inst.name, !strict),
                    names.multiname(abc, inst.super_name, !strict),
                    inst.flags
                ));
            }
        }
        lines.push((line, t));
    }
    if !strict && slots.is_some() {
        lines.sort_by(|a, b| a.0.cmp(&b.0));
    }
    lines
}

pub(in crate::diff) fn as3_pcode_both(
    abc: &Abc,
    pools: &AbcFastPools,
    root: usize,
    need_raw: bool,
    need_norm: bool,
) -> (Vec<String>, Vec<String>) {
    let graph = method_graph(abc, pools, root);
    let render = |strict| {
        let names = if strict { &pools.raw_names } else { &pools.norm_names };
        let mut ids = MethodIds::from_graph(graph.iter().map(|&(method, _)| method));
        let mut lines = Vec::new();
        for (i, (method, decoded)) in graph.iter().enumerate() {
            if i != 0 {
                lines.push(format!("referenced method {} {}", i - 1, method_signature(abc, names, *method, strict)));
            }
            lines.extend(activation_traits(abc, pools, *method, strict, &mut ids).into_iter().map(|(line, _)| line));
            if let Some((body, disasm)) = abc.body(*method).zip(decoded.as_ref()) {
                render_body(&mut lines, abc, pools, body, disasm, strict, &mut ids);
            } else if abc.methods.get(*method).is_none() {
                lines.push(format!("missing-method#{method}"));
            }
        }
        lines
    };
    (if need_raw { render(true) } else { Vec::new() }, if need_norm { render(false) } else { Vec::new() })
}
