//! Diff rendering: the public entry points live here; the formatters themselves are in
//! [`readable`], and the formatting helpers in [`style`].

mod readable;
mod style;

pub(super) use readable::{format_json, format_stat, format_unified};
