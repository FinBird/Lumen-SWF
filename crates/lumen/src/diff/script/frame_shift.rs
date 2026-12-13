//! Frame-event shift pairing.
//!
//! Registration scanning happens on the index side (`diff::index::frame_scan`); this module
//! decides which of the two sides' registrations are the same handler and reports the ones
//! whose frame moved. Pack identity, not the handler name, is the alignment key: a rebuild
//! renames both the generated `frame<N>` handler and its class.

use std::collections::BTreeMap;

use crate::diff::frame_events::{FrameRegistration, Registrations};
use crate::diff::FrameEventShift;

/// The stable pairing identity of a registration. Generated `frame<N>` handlers are renamed
/// whenever their frame moves (`frame30` -> `frame64`), so they pair by body fingerprint;
/// every other handler pairs by its unchanged method name, which keeps a rename of a
/// custom handler a semantic difference rather than a shift.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum FrameIdentity {
    Body([u8; 32]),
    Named(String),
}

impl FrameIdentity {
    fn of(registration: &FrameRegistration) -> Self {
        match (
            generated_frame_method(&registration.method),
            registration.body_hash,
        ) {
            (true, Some(hash)) => Self::Body(hash),
            _ => Self::Named(registration.method.clone()),
        }
    }
}

/// `frame` followed by at least one ASCII digit: the handler name Flash generates for a
/// timeline frame script, which a rebuild renumbers when the frame moves.
pub(super) fn generated_frame_method(name: &str) -> bool {
    name.strip_prefix("frame")
        .is_some_and(|digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()))
}

/// Pairs the frame-event registrations of two readable packs: a handler with the same
/// identity on both sides whose one-based frame index moved becomes a shift; handlers added
/// or removed, ambiguous repeated registrations, or a degraded side (`FrameEvents::None`)
/// produce nothing. Pure and symmetric: swapping the sides mirrors every shift. `old_rate`/
/// `new_rate` are the two sides' root frame rates in 8.8 fixed point.
pub(super) fn frame_event_shifts(
    old: Option<&Registrations>,
    new: Option<&Registrations>,
    old_rate: u16,
    new_rate: u16,
) -> Vec<FrameEventShift> {
    let (Some(old), Some(new)) = (old, new) else {
        return Vec::new();
    };
    let rate = (old_rate != 0 && old_rate == new_rate).then_some(old_rate);
    let mut shifts = Vec::new();
    for (prefix, old_class) in old {
        let Some(new_class) = new.get(prefix) else {
            continue;
        };
        let old_groups = group_by_identity(&old_class.registrations);
        let new_groups = group_by_identity(&new_class.registrations);
        for (identity, old_registrations) in &old_groups {
            let Some(new_registrations) = new_groups.get(identity) else {
                continue;
            };
            // Strict one-to-one pairing: a repeated registration on either side is
            // ambiguous (two handlers may share one body), so it asserts nothing.
            if old_registrations.len() != 1 || new_registrations.len() != 1 {
                continue;
            }
            let (a, b) = (old_registrations[0], new_registrations[0]);
            if a.frame == b.frame {
                continue;
            }
            shifts.push(FrameEventShift {
                class: old_class.name.clone(),
                method: display_label(a, b),
                old_frame: a.frame,
                new_frame: b.frame,
                root_frame_rate: rate,
            });
        }
    }
    shifts.sort();
    shifts
}

pub(super) fn group_by_identity(
    registrations: &[FrameRegistration],
) -> BTreeMap<FrameIdentity, Vec<&FrameRegistration>> {
    let mut groups: BTreeMap<FrameIdentity, Vec<&FrameRegistration>> = BTreeMap::new();
    for registration in registrations {
        groups
            .entry(FrameIdentity::of(registration))
            .or_default()
            .push(registration);
    }
    groups
}

/// The name shown for a shift: the shared event label when the two handler bodies name the
/// same event, the unchanged handler name when it survived the rebuild, or the old -> new
/// handler names when the rebuild renamed it.
pub(super) fn display_label(a: &FrameRegistration, b: &FrameRegistration) -> String {
    if let (Some(left), Some(right)) = (&a.event_label, &b.event_label) {
        if left == right {
            return left.clone();
        }
    }
    if a.method == b.method {
        return a.method.clone();
    }
    format!("{} -> {}", a.method, b.method)
}
