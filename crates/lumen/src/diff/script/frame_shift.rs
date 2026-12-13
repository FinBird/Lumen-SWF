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

#[cfg(test)]
mod frame_event_tests {
    use super::frame_event_shifts;
    use crate::diff::frame_events::{FrameClassEvents, FrameRegistration, Registrations};
    use crate::diff::FrameEventShift;
    use std::collections::BTreeMap;

    fn regs(pairs: &[(i32, &str)]) -> Registrations {
        let mut map: Registrations = BTreeMap::new();
        for (frame, class) in pairs {
            let entry = map
                .entry((*class).to_owned())
                .or_insert_with(|| FrameClassEvents {
                    name: (*class).to_owned(),
                    registrations: Vec::new(),
                });
            entry.registrations.push(FrameRegistration {
                frame: *frame,
                method: "onEnter".into(),
                body_hash: None,
                event_label: None,
            });
        }
        for class in map.values_mut() {
            class.registrations.sort();
        }
        map
    }

    fn generated(
        frame: i32,
        method: &str,
        hash: [u8; 32],
        label: Option<&str>,
    ) -> FrameRegistration {
        FrameRegistration {
            frame,
            method: method.into(),
            body_hash: Some(hash),
            event_label: label.map(str::to_owned),
        }
    }

    fn class(name: &str, registrations: Vec<FrameRegistration>) -> Registrations {
        let mut map: Registrations = BTreeMap::new();
        map.insert(
            String::new(),
            FrameClassEvents {
                name: name.into(),
                registrations,
            },
        );
        map
    }

    #[test]
    fn same_frame_registration_produces_no_shift() {
        let old = regs(&[(5, "Hero")]);
        let new = regs(&[(5, "Hero")]);
        assert!(frame_event_shifts(Some(&old), Some(&new), 6144, 6144).is_empty());
        assert!(frame_event_shifts(Some(&old), None, 6144, 6144).is_empty());
        assert!(frame_event_shifts(None, Some(&new), 6144, 6144).is_empty());
    }

    #[test]
    fn moved_frame_of_same_handler_is_a_shift() {
        let old = regs(&[(2, "Hero")]);
        let new = regs(&[(7, "Hero")]);
        assert_eq!(
            frame_event_shifts(Some(&old), Some(&new), 6144, 6144),
            vec![FrameEventShift {
                class: "Hero".into(),
                method: "onEnter".into(),
                old_frame: 2,
                new_frame: 7,
                root_frame_rate: Some(6144)
            }]
        );
    }

    #[test]
    fn shifts_mirror_when_sides_swap() {
        let old = regs(&[(2, "Hero"), (9, "Villain")]);
        let new = regs(&[(6, "Hero"), (1, "Villain")]);
        let forward = frame_event_shifts(Some(&old), Some(&new), 6144, 6144);
        let reverse = frame_event_shifts(Some(&new), Some(&old), 6144, 6144);
        assert_eq!(forward.len(), 2, "{forward:?}");
        assert_eq!(reverse.len(), 2, "{reverse:?}");
        for shift in &forward {
            assert!(
                reverse.iter().any(|r| r.class == shift.class
                    && r.method == shift.method
                    && r.old_frame == shift.new_frame
                    && r.new_frame == shift.old_frame),
                "mirror of {shift:?} missing in {reverse:?}"
            );
        }
    }

    #[test]
    fn added_or_removed_handlers_produce_no_shift() {
        let old = regs(&[(2, "Hero")]);
        // The handler is only on the new side: an added registration, not a shift.
        let new = regs(&[(3, "Hero"), (8, "Extra")]);
        let shifts = frame_event_shifts(Some(&old), Some(&new), 6144, 6144);
        assert!(
            shifts
                .iter()
                .all(|s| s.method == "onEnter" && s.class == "Hero"),
            "{shifts:?}"
        );
    }

    #[test]
    fn duplicate_registrations_do_not_assert() {
        let old = regs(&[(2, "Hero"), (2, "Hero")]);
        let new = regs(&[(4, "Hero"), (4, "Hero")]);
        let shifts = frame_event_shifts(Some(&old), Some(&new), 6144, 6144);
        assert!(
            shifts.is_empty(),
            "a repeated registration is ambiguous: {shifts:?}"
        );
    }

    #[test]
    fn generated_handlers_pair_by_body_across_a_rename() {
        // A rebuild that renumbers both the frames and the generated handler names: the
        // bodies are unchanged, so each handler pairs and its event label is shown.
        let old = class(
            "D_fla.attack_40",
            vec![
                generated(30, "frame30", [0x11; 32], Some("ATTACK_HIT")),
                generated(59, "frame59", [0x22; 32], Some("ATTACK_END")),
            ],
        );
        let new = class(
            "D奥古斯特_fla.元件1副本11_130",
            vec![
                generated(64, "frame64", [0x11; 32], Some("ATTACK_HIT")),
                generated(134, "frame134", [0x22; 32], Some("ATTACK_END")),
            ],
        );
        let shifts = frame_event_shifts(Some(&old), Some(&new), 6144, 6144);
        assert_eq!(shifts.len(), 2, "{shifts:?}");
        assert_eq!(
            shifts[0].class, "D_fla.attack_40",
            "the old side names the class"
        );
        let hit = shifts
            .iter()
            .find(|s| s.method == "ATTACK_HIT")
            .expect("ATTACK_HIT shift");
        assert_eq!((hit.old_frame, hit.new_frame), (30, 64), "{shifts:?}");
        let end = shifts
            .iter()
            .find(|s| s.method == "ATTACK_END")
            .expect("ATTACK_END shift");
        assert_eq!((end.old_frame, end.new_frame), (59, 134), "{shifts:?}");
        let reverse = frame_event_shifts(Some(&new), Some(&old), 6144, 6144);
        assert_eq!(reverse.len(), 2, "{reverse:?}");
        assert_eq!(
            reverse[0].class, "D奥古斯特_fla.元件1副本11_130",
            "{reverse:?}"
        );
        let hit = reverse
            .iter()
            .find(|s| s.method == "ATTACK_HIT")
            .expect("ATTACK_HIT shift");
        assert_eq!((hit.old_frame, hit.new_frame), (64, 30), "{reverse:?}");
    }

    #[test]
    fn generated_handlers_without_a_body_do_not_pair_across_a_rename() {
        let old = class(
            "D_fla.attack_40",
            vec![FrameRegistration {
                frame: 30,
                method: "frame30".into(),
                body_hash: None,
                event_label: None,
            }],
        );
        let new = class(
            "D奥古斯特_fla.元件1副本11_130",
            vec![FrameRegistration {
                frame: 64,
                method: "frame64".into(),
                body_hash: None,
                event_label: None,
            }],
        );
        let shifts = frame_event_shifts(Some(&old), Some(&new), 6144, 6144);
        assert!(
            shifts.is_empty(),
            "without a body fingerprint a renamed handler asserts nothing: {shifts:?}"
        );
    }

    #[test]
    fn unequal_or_zero_rates_store_no_rate() {
        let old = regs(&[(2, "Hero")]);
        let new = regs(&[(7, "Hero")]);
        assert_eq!(
            frame_event_shifts(Some(&old), Some(&new), 6144, 8192)[0].root_frame_rate,
            None,
            "different rates carry no seconds figure"
        );
        assert_eq!(
            frame_event_shifts(Some(&old), Some(&new), 0, 0)[0].root_frame_rate,
            None,
            "a zero rate cannot divide"
        );
        assert_eq!(
            frame_event_shifts(Some(&old), Some(&new), 6144, 6144)[0].root_frame_rate,
            Some(6144)
        );
    }

    #[test]
    fn per_class_keys_never_cross_match() {
        let old = regs(&[(2, "Hero")]);
        let new = regs(&[(4, "Villain")]);
        assert!(frame_event_shifts(Some(&old), Some(&new), 6144, 6144).is_empty(), "different classes must not pair: the same method name on another class is a different handler");
    }
}
