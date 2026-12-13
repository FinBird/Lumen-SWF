//! ABC pool entry formatting shared by p-code rendering and script indexing.
//!
//! These functions render names, constant values, and method signatures without depending on
//! `diff::index`; `pcode_norm` owns them so its method identities can call `method_signature`
//! without a module cycle. The script index imports the same rendering, keeping one source of
//! truth for the text and the canonical form.

use crate::abc::names::NameCache;
use crate::abc::{self, Abc, ValueKind};

use super::string_text;

pub(in crate::diff) fn name(abc: &Abc, names: &NameCache, index: usize, strict: bool) -> String {
    if index == 0 {
        "*".into()
    } else {
        names.multiname(abc, index, !strict)
    }
}

pub(in crate::diff) fn value(
    abc: &Abc,
    names: &NameCache,
    value: &ValueKind,
    strict: bool,
) -> String {
    let missing = || format!("UnknownDefault(0x{:02x}, {})", value.kind, value.index);
    match value.kind {
        0x01 => Some(format!("Utf8({})", string_text(abc, value.index))),
        0x03 if value.index != 0 && value.index >= abc.constants.ints.len() => Some(missing()),
        0x04 if value.index != 0 && value.index >= abc.constants.uints.len() => Some(missing()),
        0x06 if value.index != 0 && value.index >= abc.constants.doubles.len() => Some(missing()),
        0x02 if abc.minor < 17 && value.index != 0 && value.index >= abc.constants.floats.len() => {
            Some(missing())
        }
        0x05 | 0x08 | 0x16..=0x1a
            if value.index != 0 && value.index >= abc.constants.namespaces.len() =>
        {
            Some(missing())
        }
        0x06 => abc.constants.doubles.get(value.index).map(|n| {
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
        0x02 => abc.constants.floats.get(value.index).map(|n| {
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

pub(in crate::diff) fn method_signature(
    abc: &Abc,
    names: &NameCache,
    method: usize,
    strict: bool,
) -> String {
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
            if let Some(default) = i
                .checked_sub(optional_start)
                .and_then(|offset| m.optional.get(offset))
            {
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
