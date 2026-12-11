//! `addFrameScript` scanning for one instance initializer.
//!
//! Every registration is read straight from the decoded bytecode: the call is matched by
//! name and its arguments are walked backwards, so unrelated calls and stack traffic never
//! affect the result. A registration that cannot be vouched for degrades the whole pack
//! instead of asserting a shift that may not exist.

use std::collections::BTreeMap;

use sha2::{Digest, Sha256};

use crate::abc::opcodes::Disassembly;
use crate::abc::{self, Abc, Trait};
use crate::diff::pcode_norm::{decode_body, encode_body, AbcFastPools, CanonEncoder, MethodIds};

use super::as3_format::trait_name;

/// One pack's frame-event registrations keyed by class prefix (`FrameEvents::Registered`'s
/// payload), named so the pairing function in `diff::mod` can use it in its signature.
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

/// One decoded `addFrameScript` argument: a literal (zero-based) frame index or the
/// multiname index of the handler method reference.
pub(super) enum FrameOperand {
    Int(i64),
    Handler(usize),
}

/// The local (namespace-free) name of a multiname that can name a method trait.
pub(super) fn multiname_short_name(abc: &Abc, index: usize) -> Option<String> {
    match abc.constants.multinames.get(index) {
        Some(abc::Multiname::QName { name, .. } | abc::Multiname::RtqName { name, .. } | abc::Multiname::Multiname { name, .. }) => {
            let text = abc.str(*name);
            (!text.is_empty()).then(|| text.to_owned())
        }
        _ => None,
    }
}

/// Reads the `argc` arguments of one call backwards from the call instruction. AVM2 emits
/// argument producers contiguously immediately before the call, so the walk never has to
/// model the whole stack — and an unrelated call (`super()`, `stop()`, `gotoAndStop(1)`,
/// `setproperty`, ...) can never degrade the pack. The accepted producer shapes are the
/// ones the compiler emits for a literal frame (`pushbyte`/`pushshort`/`pushint`/`pushuint`)
/// and for a handler reference (`getlocal0` + `getproperty` for `this.handler`, a lexical
/// reference + `getproperty` for `Class.handler`, and a bare `getlex`/`findpropstrict`
/// naming the handler directly). Returns `None` when any argument is not one of those.
pub(super) fn frame_call_arguments(abc: &Abc, disasm: &Disassembly, call: usize, argc: usize) -> Option<Vec<FrameOperand>> {
    const PUSHBYTE: u8 = 0x24;
    const PUSHSHORT: u8 = 0x25;
    const PUSHINT: u8 = 0x2d;
    const PUSHUINT: u8 = 0x2e;
    const GETLEX: u8 = 0x60;
    const FINDPROPSTRICT: u8 = 0x5d;
    const FINDPROPERTY: u8 = 0x5e;
    const GETPROPERTY: u8 = 0x66;
    const GETLOCAL0: u8 = 0xd0;

    let mut args = Vec::with_capacity(argc);
    let mut cursor = call;
    for _ in 0..argc {
        cursor = cursor.checked_sub(1)?;
        let ins = disasm.items.get(cursor)?.as_instruction()?;
        let operand = match ins.code {
            PUSHBYTE | PUSHSHORT => FrameOperand::Int(*ins.operands.first()?),
            PUSHINT => FrameOperand::Int(i64::from(*abc.constants.ints.get(usize::try_from(*ins.operands.first()?).ok()?)?)),
            PUSHUINT => FrameOperand::Int(i64::from(*abc.constants.uints.get(usize::try_from(*ins.operands.first()?).ok()?)?)),
            GETPROPERTY => {
                let handler = usize::try_from(*ins.operands.first()?).ok()?;
                cursor = cursor.checked_sub(1)?;
                match disasm.items.get(cursor)?.as_instruction()?.code {
                    GETLOCAL0 | GETLEX | FINDPROPSTRICT | FINDPROPERTY => FrameOperand::Handler(handler),
                    _ => return None,
                }
            }
            GETLEX | FINDPROPSTRICT | FINDPROPERTY => {
                FrameOperand::Handler(usize::try_from(*ins.operands.first()?).ok()?)
            }
            _ => return None,
        };
        args.push(operand);
    }
    args.reverse();
    Some(args)
}

/// The single non-empty string constant a handler body names, when it names exactly one.
/// Generated frame handlers dispatch `new Event("ATTACK_HIT", ...)`, so the event name is
/// the handler's stable display label across a rebuild that renames `frame30` to `frame64`.
pub(super) fn event_label(abc: &Abc, disasm: &Disassembly) -> Option<String> {
    const PUSHSTRING: u8 = 0x2c;
    let mut labels: Vec<&str> = Vec::new();
    for item in &disasm.items {
        let Some(ins) = item.as_instruction() else {
            continue;
        };
        if ins.code != PUSHSTRING {
            continue;
        }
        let Some(index) = ins.operands.first().and_then(|value| usize::try_from(*value).ok()) else {
            continue;
        };
        let Some(text) = abc.constants.string(index) else {
            continue;
        };
        if text.is_empty() || labels.contains(&text) {
            continue;
        }
        labels.push(text);
    }
    (labels.len() == 1).then(|| labels[0].to_owned())
}

/// The normalized-body fingerprint and stable label of the handler method trait `method`
/// on a class. `(None, None)` when the trait or its body is missing: the registration is
/// still readable, it just cannot pair across a generated-handler rename.
pub(super) fn handler_identity(
    abc: &Abc,
    pools: &AbcFastPools,
    traits: &[Trait],
    method: &str,
) -> (Option<[u8; 32]>, Option<String>) {
    let Some(index) = traits
        .iter()
        .find(|t| trait_name(abc, t) == method)
        .and_then(Trait::method)
    else {
        return (None, None);
    };
    let Some(body) = abc.body(index) else {
        return (None, None);
    };
    let disasm = decode_body(abc, body);
    let mut bytes = Vec::new();
    let mut out = CanonEncoder::new(&mut bytes, 2);
    encode_body(&mut out, abc, pools, body, &disasm, false, &mut MethodIds::new(index));
    (Some(Sha256::digest(&bytes).into()), event_label(abc, &disasm))
}

/// The `addFrameScript(frame, handler)` registrations in one instance initializer, read
/// directly from the decoded bytecode. Every `addFrameScript` call is matched by name and
/// its arguments are read backwards from the call, so unrelated calls and stack traffic
/// between registrations never affect the result. Returns `None` when the scan cannot vouch
/// for every registration: an odd argument count, an argument outside the compiler shapes,
/// an unreadable handler name, or two different handlers on the same frame. Bytecode damage
/// simply yields no call (the missing call still shows up in the ordinary body diff).
pub(super) fn scan_frame_registrations(
    abc: &Abc,
    pools: &AbcFastPools,
    iinit: usize,
    traits: &[Trait],
) -> Option<Vec<FrameRegistration>> {
    const ADD_FRAME_SCRIPT: &str = "addFrameScript";
    const CALLPROPERTY: u8 = 0x46;
    const CALLPROPVOID: u8 = 0x4f;

    let Some(body) = abc.body(iinit) else {
        // A bodyless constructor registers nothing; that is a readable empty result.
        return Some(Vec::new());
    };
    let disasm = decode_body(abc, body);
    let mut registrations = Vec::new();
    for (position, item) in disasm.items.iter().enumerate() {
        let Some(ins) = item.as_instruction() else {
            continue;
        };
        if !matches!(ins.code, CALLPROPERTY | CALLPROPVOID) {
            continue;
        }
        let name = usize::try_from(*ins.operands.first()?).ok()?;
        if abc.local_name(name) != ADD_FRAME_SCRIPT {
            continue;
        }
        let argc = usize::try_from(*ins.operands.get(1)?).ok()?;
        if argc == 0 {
            continue;
        }
        if !argc.is_multiple_of(2) {
            return None;
        }
        let args = frame_call_arguments(abc, &disasm, position, argc)?;
        for pair in args.chunks(2) {
            let (frame, handler) = match (&pair[0], &pair[1]) {
                (FrameOperand::Int(frame), FrameOperand::Handler(handler)) => (*frame, *handler),
                _ => return None,
            };
            // `addFrameScript` indexes frames from zero; trait names and timeline frames
            // are one-based (`addFrameScript(29, this.frame30)` handles timeline frame 30).
            if frame < 0 {
                return None;
            }
            let frame = i32::try_from(frame.checked_add(1)?).ok()?;
            let method = multiname_short_name(abc, handler)?;
            let (body_hash, event_label) = handler_identity(abc, pools, traits, &method);
            registrations.push(FrameRegistration {
                frame,
                method,
                body_hash,
                event_label,
            });
        }
    }
    // Two different handlers on one frame cannot be told apart statically: degrade.
    for (i, a) in registrations.iter().enumerate() {
        if registrations[i + 1..]
            .iter()
            .any(|b| a.frame == b.frame && a.method != b.method)
        {
            return None;
        }
    }
    registrations.sort();
    registrations.dedup();
    Some(registrations)
}

#[cfg(test)]
mod frame_scan_tests {
    use super::*;
    use crate::abc::{ns_kind, pool};

    #[test]
    fn scan_reads_a_findpropstrict_pushbyte_getlex_callpropvoid_pair() {
        let mut abc = Abc::empty();
        let iinit = {
            let m = abc.methods.len();
            abc.methods.push(crate::abc::MethodInfo { param_types: vec![], return_type: 0, name: 0, flags: 0, optional: vec![], param_names: vec![] });
            abc.body_of.push(Some(abc.bodies.len()));
            abc.bodies.push(crate::abc::MethodBody { method: m, max_stack: 4, max_regs: 4, init_scope_depth: 0, max_scope_depth: 2, code: vec![0x47], exceptions: vec![], traits: vec![] });
            m
        };
        let pkg = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
        let call_mn = pool::qname(&mut abc, pkg, "addFrameScript");
        let handler_mn = pool::qname(&mut abc, pkg, "onEnter");
        abc.bodies[iinit].code = vec![0x5d, call_mn as u8, 0x24, 2, 0x60, handler_mn as u8, 0x4f, call_mn as u8, 0x02, 0x47];
        let pools = AbcFastPools::new(&abc);
        let frame = 2;
        let pairs = scan_frame_registrations(&abc, &pools, iinit, &[]).expect("readable registration");
        assert_eq!(pairs.len(), 1, "{pairs:?}");
        assert_eq!(pairs[0].frame, frame + 1, "addFrameScript is zero-based: {pairs:?}");
        assert_eq!(pairs[0].method, "onEnter", "{pairs:?}");
    }

    #[test]
    fn unrelated_calls_before_the_registration_do_not_degrade_the_pack() {
        let mut abc = Abc::empty();
        let iinit = {
            let m = abc.methods.len();
            abc.methods.push(crate::abc::MethodInfo { param_types: vec![], return_type: 0, name: 0, flags: 0, optional: vec![], param_names: vec![] });
            abc.body_of.push(Some(abc.bodies.len()));
            abc.bodies.push(crate::abc::MethodBody { method: m, max_stack: 4, max_regs: 4, init_scope_depth: 0, max_scope_depth: 2, code: vec![0x47], exceptions: vec![], traits: vec![] });
            m
        };
        let pkg = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
        let call_mn = pool::qname(&mut abc, pkg, "addFrameScript");
        let stop_mn = pool::qname(&mut abc, pkg, "stop");
        let handler_mn = pool::qname(&mut abc, pkg, "onEnter");
        // getlocal0; callpropvoid stop 0; findpropstrict addFrameScript;
        // pushbyte 4; getlex onEnter; callpropvoid addFrameScript 2; returnvoid
        abc.bodies[iinit].code = vec![
            0xd0, 0x4f, stop_mn as u8, 0x00, 0x5d, call_mn as u8, 0x24, 4, 0x60, handler_mn as u8, 0x4f, call_mn as u8, 0x02, 0x47,
        ];
        let pools = AbcFastPools::new(&abc);
        let pairs = scan_frame_registrations(&abc, &pools, iinit, &[]).expect("unrelated calls are not registrations");
        assert_eq!(pairs.len(), 1, "{pairs:?}");
        assert_eq!(pairs[0].frame, 5, "{pairs:?}");
    }
}
