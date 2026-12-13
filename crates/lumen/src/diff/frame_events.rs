//! Shared frame-event registration model.
//!
//! These types are produced by the index-side scan (`diff::index::frame_scan`) and consumed
//! by the shift pairing (`diff::script::frame_shift`), so they live here rather than under
//! either side.

use std::collections::BTreeMap;

/// One pack's frame-event registrations keyed by class prefix (`FrameEvents::Registered`'s
/// payload), named so the pairing function in `diff::script::frame_shift` can use it in its
/// signature.
pub(in crate::diff) type Registrations = BTreeMap<String, FrameClassEvents>;

/// One `addFrameScript(frame, method)` registration found in an instance initializer's
/// bytecode: the one-based frame the handler is attached to, the local (namespace-free)
/// name of the method trait that handles it, and the two identities the pairing can use.
/// `body_hash` is a fingerprint of the handler body's normalized p-code, which stays equal
/// across a rebuild that renames both the generated `frame<N>` handler and the class.
/// `event_label` is the single non-empty string constant the body names, when it names
/// exactly one (typically the event a generated handler dispatches).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::diff) struct FrameRegistration {
    pub frame: i32,
    pub method: String,
    pub body_hash: Option<[u8; 32]>,
    pub event_label: Option<String>,
}

/// Frame-event registrations of one class inside a pack, keyed by that class's structure
/// prefix (`""` for the pack's primary class). The prefix is the alignment key: it survives
/// a rebuild that renames the class and its generated handlers, where the fully qualified
/// `name` (used for display) does not.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::diff) struct FrameClassEvents {
    /// Fully qualified display name of the class (`D_fla.attack_40`, `Hero`).
    pub name: String,
    pub registrations: Vec<FrameRegistration>,
}

/// Frame-event registrations of a pack.
/// `None` degrades the whole pack: some registration could not be read with certainty
/// (odd argument count, one frame index pointing at two different handlers, an unresolved
/// call target), so the pack makes no shift assertions at all.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(in crate::diff) enum FrameEvents {
    Registered(BTreeMap<String, FrameClassEvents>),
    None,
}

impl FrameEvents {
    /// The registration map of a readable pack, or `None` for a degraded one.
    pub(in crate::diff) fn registrations(&self) -> Option<&Registrations> {
        match self {
            Self::Registered(map) => Some(map),
            Self::None => None,
        }
    }
}
