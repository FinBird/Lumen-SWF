//! Diffing of SWF-level metadata/control tags, symbol/export bindings, and DoABC container metadata.
//!
//! The tag byte layouts live in [`crate::info::meta`]; this module only decides what the diff
//! reports. Submodules: [`swf`] (control/metadata tags), [`bindings`] (SymbolClass +
//! ExportAssets), and [`abc`] (DoABC container metadata).

mod abc;
mod bindings;
mod swf;

use super::{DiffOptions, DiffReport};

pub(super) fn diff_swf_meta(
    old: &crate::Swf,
    new: &crate::Swf,
    opts: &DiffOptions,
    report: &mut DiffReport,
) {
    swf::diff(old, new, opts, report);
}

pub(super) fn diff_bindings(
    old: &crate::Swf,
    new: &crate::Swf,
    id_map: &super::index::IdMap,
    opts: &DiffOptions,
    report: &mut DiffReport,
) {
    bindings::diff(old, new, id_map, opts, report);
}

pub(super) fn diff_abc_meta(
    old: &crate::Swf,
    new: &crate::Swf,
    opts: &DiffOptions,
    report: &mut DiffReport,
) {
    abc::diff(old, new, opts, report);
}
