use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::{Arc, OnceLock};

use rayon::prelude::*;
use sha2::{Digest, Sha256};

use crate::abc::decomp::inspection::{Owner, TraitOwner};
use crate::abc::names::NameCache;
use crate::abc::opcodes::Disassembly;
use crate::abc::{self, ns_kind, trait_attr, Abc, Trait, TraitData, ValueKind};
use crate::action::scripts::{self, Kind, Source};
use crate::export::inspection::{AbcView, InputId, InputView, PackId};
use crate::names::Names;
use crate::{Swf, Tag};

use crate::diff::index::{CanonicalId, IdMap, Side};
use crate::diff::match_::{self, Pair, ScriptFingerprint};
use crate::diff::pcode_norm::{
    as3_body_fingerprint, decode_body, declared_slot, effective_slots, encode_body, render_body,
    string_ref, string_text, AbcFastPools, CanonEncoder, MethodIds,
};
use crate::diff::{matches_filter, DiffOptions, ScriptIncomplete};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(in crate::diff) struct PackKey {
    package: String,
    name: String,
    pub kind: Option<u8>,
    tag: Option<String>,
    duplicate: usize,
}

impl PackKey {
    pub fn display(&self) -> String {
        let mut name = if self.package.is_empty() {
            self.name.clone()
        } else {
            format!("{}.{}", self.package, self.name)
        };
        if let Some(tag) = &self.tag {
            name.push_str(&format!(" [{tag}]"));
        }
        if self.duplicate > 0 {
            name.push_str(&format!(" #{}", self.duplicate + 1));
        }
        name
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(in crate::diff) enum UnitKey {
    ScriptInit,
    ClassInit(String),
    InstanceInit(String),
    Trait {
        class: String,
        is_static: bool,
        kind: u8,
        name: String,
        duplicate: usize,
    },
}

pub(in crate::diff) struct MethodEntry {
    pub owner: Owner,
    pub index: usize,
    pub name: String,
    pub signature: String,
    pub metadata: String,
    pub has_body: bool,
}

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

/// One pack's frame-event registrations keyed by class prefix (`FrameEvents::Registered`'s
/// payload), named so the pairing function in `diff::mod` can use it in its signature.
pub(in crate::diff) type Registrations = BTreeMap<String, FrameClassEvents>;

pub(in crate::diff) struct PackEntry {
    pub id: PackId,
    pub unique_idx: usize,
    pub structure: BTreeMap<String, String>,
    pub units: BTreeMap<UnitKey, MethodEntry>,
    pub frame_events: FrameEvents,
    /// Structure keys of this pack's instance `slot`/`const` traits. Their automatic slot
    /// ids follow the declaration order, so a renumbering there is layout noise rather
    /// than a semantic change.
    pub instance_slot_keys: BTreeSet<String>,
}

pub(in crate::diff) struct PackStub {
    pub id: PackId,
    pub abc_ordinal: u32,
    pub unique_idx: usize,
    pub script: usize,
    pub pack_idx: usize,
    pub traits: Vec<usize>,
    pub is_simple: bool,
}

pub(in crate::diff) struct UniqueAbcState {
    pub abc: Arc<Abc>,
    pools: OnceLock<AbcFastPools>,
    claimed_traits: OnceLock<Vec<Vec<bool>>>,
}

impl UniqueAbcState {
    fn new(abc: Arc<Abc>) -> Self {
        Self {
            abc,
            pools: OnceLock::new(),
            claimed_traits: OnceLock::new(),
        }
    }

    pub fn pools(&self) -> &AbcFastPools {
        self.pools.get_or_init(|| AbcFastPools::new(&self.abc))
    }

    fn claimed(&self, inv_packs_in_abc: &[&crate::abc::decomp::script::Pack]) -> &[Vec<bool>] {
        self.claimed_traits.get_or_init(|| {
            let mut claimed: Vec<Vec<bool>> = self
                .abc
                .scripts
                .iter()
                .map(|s| vec![false; s.traits.len()])
                .collect();
            for p in inv_packs_in_abc {
                if let Some(script_claimed) = claimed.get_mut(p.script) {
                    for &t in &p.traits {
                        if let Some(slot) = script_claimed.get_mut(t) {
                            *slot = true;
                        }
                    }
                }
            }
            claimed
        })
    }
}

pub(in crate::diff) struct As3PairIndex<'a> {
    pub old_inventory: InputView<'a>,
    pub new_inventory: InputView<'a>,
    pub unique: Vec<Option<UniqueAbcState>>,
    pub old_packs: BTreeMap<PackKey, PackEntry>,
    pub new_packs: BTreeMap<PackKey, PackEntry>,
}

pub(in crate::diff) enum AlignedAs3 {
    SamePair(PackKey),
    Renamed(PackKey, PackKey, u16),
    Added(PackKey),
    Removed(PackKey),
}

impl<'a> As3PairIndex<'a> {
    pub fn build_and_align(
        old: &'a Swf,
        new: &'a Swf,
        opts: &DiffOptions,
        parallel: bool,
    ) -> (Self, Vec<AlignedAs3>) {
        let (old_inventory, new_inventory, dedup) =
            InputView::collect_pair(InputId(0), old, InputId(1), new, parallel);

        let mut unique: Vec<Option<UniqueAbcState>> = dedup
            .unique_abcs
            .into_iter()
            .map(|opt| opt.map(UniqueAbcState::new))
            .collect();

        if opts.deobfuscate {
            let mut trustworthy_unique = vec![false; unique.len()];
            for (view, uid_opt) in old_inventory.abcs().zip(&dedup.old_unique_of_ordinal) {
                if let Some(uid) = *uid_opt {
                    if view.absence_trustworthy() {
                        trustworthy_unique[uid] = true;
                    }
                }
            }
            for (view, uid_opt) in new_inventory.abcs().zip(&dedup.new_unique_of_ordinal) {
                if let Some(uid) = *uid_opt {
                    if view.absence_trustworthy() {
                        trustworthy_unique[uid] = true;
                    }
                }
            }
            let deobf_one = |(uid, state_opt): (usize, &mut Option<UniqueAbcState>)| {
                if !trustworthy_unique[uid] {
                    return;
                }
                if let Some(state) = state_opt {
                    let mut abc = (*state.abc).clone();
                    for script in 0..abc.scripts.len() {
                        abc::decomp::deobf::remove_traps_script(&mut abc, script);
                    }
                    *state = UniqueAbcState::new(Arc::new(abc));
                }
            };
            if parallel && unique.len() > 1 {
                unique.par_iter_mut().enumerate().for_each(deobf_one);
            } else {
                unique.iter_mut().enumerate().for_each(deobf_one);
            }
        }

        struct RawStub {
            id: PackId,
            abc_ordinal: u32,
            unique_idx: usize,
            script: usize,
            pack_idx: usize,
            traits: Vec<usize>,
            is_simple: bool,
            package: String,
            name: String,
            kind: Option<u8>,
            abc_name: Option<String>,
        }

        let old_abc_names: Vec<Option<String>> = old_inventory
            .abcs()
            .map(|v| v.name().filter(|n| !n.is_empty()).map(str::to_owned))
            .collect();
        let new_abc_names: Vec<Option<String>> = new_inventory
            .abcs()
            .map(|v| v.name().filter(|n| !n.is_empty()).map(str::to_owned))
            .collect();

        let collect_raw_stubs = |inv: &InputView<'_>,
                                 unique_map: &[Option<usize>],
                                 abc_names: &[Option<String>]|
         -> Vec<RawStub> {
            let mut raw = Vec::new();
            for view in inv.packs() {
                let id = view.id();
                let ord = id.abc_ordinal() as usize;
                let Some(uid) = unique_map.get(ord).copied().flatten() else {
                    continue;
                };
                let Some(u_state) = unique[uid].as_ref() else {
                    continue;
                };
                let abc = &u_state.abc;
                let primary = view
                    .pack()
                    .traits
                    .first()
                    .and_then(|&index| abc.scripts.get(view.pack().script)?.traits.get(index));
                let (package, name, kind) = primary.map_or_else(
                    || (String::new(), "<script initializer>".into(), None),
                    |t| {
                        let pkg = pack_package_name(abc, u_state, t.name, opts.strict);
                        (pkg, trait_name(abc, t), Some(t.kind()))
                    },
                );
                raw.push(RawStub {
                    id,
                    abc_ordinal: id.abc_ordinal(),
                    unique_idx: uid,
                    script: view.pack().script,
                    pack_idx: id.pack(),
                    traits: view.pack().traits.clone(),
                    is_simple: view.pack().is_simple,
                    package,
                    name,
                    kind,
                    abc_name: abc_names.get(ord).cloned().flatten(),
                });
            }
            raw
        };

        let raw_old = collect_raw_stubs(&old_inventory, &dedup.old_unique_of_ordinal, &old_abc_names);
        let raw_new = collect_raw_stubs(&new_inventory, &dedup.new_unique_of_ordinal, &new_abc_names);

        let mut old_base_counts: HashMap<(String, String, Option<u8>), usize> = HashMap::new();
        let mut new_base_counts: HashMap<(String, String, Option<u8>), usize> = HashMap::new();
        for s in &raw_old {
            *old_base_counts
                .entry((s.package.clone(), s.name.clone(), s.kind))
                .or_insert(0) += 1;
        }
        for s in &raw_new {
            *new_base_counts
                .entry((s.package.clone(), s.name.clone(), s.kind))
                .or_insert(0) += 1;
        }

        let finalize_stubs = |raw: Vec<RawStub>| -> BTreeMap<PackKey, PackStub> {
            let mut stubs = BTreeMap::new();
            let mut duplicates: HashMap<(String, String, Option<u8>, Option<String>), usize> =
                HashMap::new();
            for s in raw {
                let key_triple = (s.package, s.name, s.kind);
                let collides = old_base_counts.get(&key_triple).copied().unwrap_or(0) > 1
                    || new_base_counts.get(&key_triple).copied().unwrap_or(0) > 1;
                let tag = if collides { s.abc_name } else { None };
                let dup_key = (key_triple.0, key_triple.1, key_triple.2, tag);
                let dup_slot = duplicates.entry(dup_key.clone()).or_insert(0);
                let duplicate = *dup_slot;
                *dup_slot += 1;
                let key = PackKey {
                    package: dup_key.0,
                    name: dup_key.1,
                    kind: dup_key.2,
                    tag: dup_key.3,
                    duplicate,
                };
                stubs.insert(
                    key,
                    PackStub {
                        id: s.id,
                        abc_ordinal: s.abc_ordinal,
                        unique_idx: s.unique_idx,
                        script: s.script,
                        pack_idx: s.pack_idx,
                        traits: s.traits,
                        is_simple: s.is_simple,
                    },
                );
            }
            stubs
        };

        let old_stubs = finalize_stubs(raw_old);
        let new_stubs = finalize_stubs(raw_new);

        let pairs = match_::align(
            &old_stubs,
            &new_stubs,
            opts.rename_threshold_bps,
            parallel,
            |_, stub| stub_fingerprint(stub, &unique),
            |_, stub| stub_fingerprint(stub, &unique),
            |a, b| a.kind == b.kind,
        );

        let mut old_need_build: BTreeSet<PackKey> = BTreeSet::new();
        let mut new_need_build: BTreeSet<PackKey> = BTreeSet::new();
        let mut active_pairs: Vec<AlignedAs3> = Vec::new();

        for pair in pairs {
            match pair {
                Pair::Same(key) => {
                    if !matches_filter(opts, &key.display()) {
                        continue;
                    }
                    let a = &old_stubs[key];
                    let b = &new_stubs[key];
                    if a.unique_idx == b.unique_idx && a.script == b.script && a.pack_idx == b.pack_idx {
                        // Lever L1 fast-identical hit: same unique parsed ABC + same pack coordinates.
                        continue;
                    }
                    old_need_build.insert(key.clone());
                    new_need_build.insert(key.clone());
                    active_pairs.push(AlignedAs3::SamePair(key.clone()));
                }
                Pair::Renamed(a_key, b_key, score) => {
                    if !matches_filter(opts, &a_key.display()) && !matches_filter(opts, &b_key.display()) {
                        continue;
                    }
                    old_need_build.insert(a_key.clone());
                    new_need_build.insert(b_key.clone());
                    active_pairs.push(AlignedAs3::Renamed(a_key.clone(), b_key.clone(), score));
                }
                Pair::Added(b_key) => {
                    if !matches_filter(opts, &b_key.display()) {
                        continue;
                    }
                    new_need_build.insert(b_key.clone());
                    active_pairs.push(AlignedAs3::Added(b_key.clone()));
                }
                Pair::Removed(a_key) => {
                    if !matches_filter(opts, &a_key.display()) {
                        continue;
                    }
                    old_need_build.insert(a_key.clone());
                    active_pairs.push(AlignedAs3::Removed(a_key.clone()));
                }
            }
        }

        // Precompute claimed script traits per unique ABC that has a trailing non-simple pack to build.
        let ensure_claimed = |inv: &InputView<'_>, need: &BTreeSet<PackKey>, stubs: &BTreeMap<PackKey, PackStub>| {
            let mut need_uids = BTreeSet::new();
            for key in need {
                let s = &stubs[key];
                if !s.is_simple && s.traits.is_empty() {
                    need_uids.insert((s.abc_ordinal, s.unique_idx));
                }
            }
            for (ord, uid) in need_uids {
                if let Some(u) = unique[uid].as_ref() {
                    let packs_for_abc: Vec<_> = inv
                        .packs()
                        .filter(|p| p.abc_id().ordinal == ord)
                        .map(|p| p.pack().clone())
                        .collect();
                    let refs: Vec<&_> = packs_for_abc.iter().collect();
                    let _ = u.claimed(&refs);
                }
            }
        };
        ensure_claimed(&old_inventory, &old_need_build, &old_stubs);
        ensure_claimed(&new_inventory, &new_need_build, &new_stubs);

        let build_side_packs = |need: BTreeSet<PackKey>,
                                stubs: &BTreeMap<PackKey, PackStub>|
         -> BTreeMap<PackKey, PackEntry> {
            let keys: Vec<PackKey> = need.into_iter().collect();
            let build_one = |key: PackKey| -> (PackKey, PackEntry) {
                let stub = &stubs[&key];
                let u_state = unique[stub.unique_idx].as_ref().expect("unique ABC present");
                let entry = build_pack(&u_state.abc, u_state, stub, opts.strict);
                (key, entry)
            };
            if parallel && keys.len() > 1 {
                keys.into_par_iter().map(build_one).collect()
            } else {
                keys.into_iter().map(build_one).collect()
            }
        };

        let (old_packs, new_packs) = if parallel {
            rayon::join(
                || build_side_packs(old_need_build, &old_stubs),
                || build_side_packs(new_need_build, &new_stubs),
            )
        } else {
            (
                build_side_packs(old_need_build, &old_stubs),
                build_side_packs(new_need_build, &new_stubs),
            )
        };

        let index = Self {
            old_inventory,
            new_inventory,
            unique,
            old_packs,
            new_packs,
        };
        (index, active_pairs)
    }

    pub fn abc_of_pack(&self, pack: &PackEntry) -> &Abc {
        &self.unique[pack.unique_idx].as_ref().expect("unique ABC present").abc
    }

    pub fn pools_of_pack(&self, pack: &PackEntry) -> &AbcFastPools {
        self.unique[pack.unique_idx].as_ref().expect("unique ABC present").pools()
    }
}

fn stub_fingerprint(stub: &PackStub, unique: &[Option<UniqueAbcState>]) -> ScriptFingerprint {
    let mut fp = ScriptFingerprint::default();
    let Some(u_state) = unique.get(stub.unique_idx).and_then(Option::as_ref) else {
        return fp;
    };
    let abc = &u_state.abc;
    let pools = u_state.pools();
    let pack = build_pack(abc, u_state, stub, false);
    let mut bytes = Vec::new();
    CanonEncoder::new(&mut bytes, 3).u64(pack.units.len() as u64);
    let mut unit = Vec::new();
    let has_methods = pack.units.iter().any(|(key, unit)| matches!(key, UnitKey::Trait { .. }) && unit.has_body);
    for (key, entry) in &pack.units {
        let mut out = CanonEncoder::new(&mut bytes, 4);
        encode_unit_key(&mut out, key);
        out.text(&entry.signature);
        encode_method_declaration(&mut out, abc, &pools.norm_names, entry.index, false);
        encode_metadata(&mut out, abc, owner_trait(abc, &entry.owner).map_or(&[], |t| t.metadata.as_slice()));
        out.byte(u8::from(entry.has_body));
        if entry.has_body {
            unit.clear();
            let graph = method_graph(abc, pools, entry.index);
            if !has_methods || matches!(key, UnitKey::Trait { .. }) {
                for (_, decoded) in &graph {
                    if let Some(decoded) = decoded {
                        as3_body_fingerprint(abc, pools, decoded, &mut fp.opcodes, &mut fp.constants, &mut fp.immediates);
                    }
                }
            }
            encode_graph(abc, pools, &graph, false, &mut unit);
            out.bytes(&unit);
            fp.units.push(crate::digest::short(&unit));
        }
    }
    if !pack.units.is_empty() {
        fp.exact = Some(bytes);
    }
    fp
}

fn encode_unit_key(out: &mut CanonEncoder<'_>, key: &UnitKey) {
    match key {
        UnitKey::ScriptInit => out.byte(0),
        UnitKey::ClassInit(class) => { out.byte(1); out.text(class); }
        UnitKey::InstanceInit(class) => { out.byte(2); out.text(class); }
        UnitKey::Trait { class, is_static, kind, name, duplicate } => {
            out.byte(3);
            out.text(class);
            out.byte(u8::from(*is_static));
            out.byte(*kind);
            out.text(name);
            out.u64(*duplicate as u64);
        }
    }
}

fn pack_package_name(abc: &Abc, u_state: &UniqueAbcState, mn_idx: usize, strict: bool) -> String {
    if !strict && abc.ns_kind_of(mn_idx) == ns_kind::PRIVATE {
        let ns_idx = match abc.constants.multinames.get(mn_idx) {
            Some(abc::Multiname::QName { ns, .. }) => *ns,
            _ => 0,
        };
        let formatted = u_state.pools().norm_names.ns(ns_idx);
        if let Some(stem) = parse_private_ns_stem(formatted) {
            return stem;
        }
    }
    abc.package_of(mn_idx)
}

fn parse_private_ns_stem(formatted: &str) -> Option<String> {
    let rest = formatted.strip_prefix("PrivateNamespace(\"")?;
    let mut out = String::new();
    let mut chars = rest.chars();
    while let Some(c) = chars.next() {
        match c {
            '"' => return Some(out),
            '\\' => {
                if let Some(esc) = chars.next() {
                    out.push(esc);
                }
            }
            _ => out.push(c),
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Incomplete Scripts & Deep Sprites (Gaps 4.9 & 4.10)
// ---------------------------------------------------------------------------

struct IncompleteAbc {
    location: String,
    doabc2_name: Option<String>,
    raw_hash: [u8; 32],
    reason: String,
}

fn incomplete_abc_list(inventory: &InputView<'_>) -> Vec<IncompleteAbc> {
    let mut out = Vec::new();
    for view in inventory.abcs() {
        if let Some(reason) = parse_or_block_reason(&view) {
            let raw_hash = Sha256::digest(view.raw_abc().unwrap_or_else(|| view.raw_tag())).into();
            let location = format!(
                "[{}]",
                view.tag_path()
                    .iter()
                    .map(usize::to_string)
                    .collect::<Vec<_>>()
                    .join("/")
            );
            let doabc2_name = view.name().filter(|n| !n.is_empty()).map(str::to_owned);
            out.push(IncompleteAbc {
                location,
                doabc2_name,
                raw_hash,
                reason,
            });
        }
    }
    out
}

/// Why this ABC's scripts cannot be compared, or `None` when its packs indexed normally.
fn parse_or_block_reason(view: &AbcView<'_>) -> Option<String> {
    if let Some(e) = view.parse_error() {
        return Some(format!("ABC failed to parse: {e}"));
    }
    if view.enumeration_blocked() {
        return Some("pack enumeration blocked: a class trait points outside its pool".into());
    }
    if view.abc().is_none() || !view.absence_trustworthy() {
        return Some("ABC coverage is incomplete because the tag or its references are damaged".into());
    }
    None
}

fn pair_incomplete_list(
    old_side: &[IncompleteAbc],
    new_side: &[IncompleteAbc],
    report: &mut super::DiffReport,
) {
    let mut used_old = vec![false; old_side.len()];
    let mut used_new = vec![false; new_side.len()];
    let mut pairs: Vec<(Option<usize>, Option<usize>)> = Vec::new();

    // Pass 0: exact (raw_hash, location) matches first so identical corrupt entries align symmetrically.
    for (oi, a) in old_side.iter().enumerate() {
        if used_old[oi] {
            continue;
        }
        if let Some(ni) = new_side
            .iter()
            .enumerate()
            .find(|&(ni, b)| !used_new[ni] && b.raw_hash == a.raw_hash && b.location == a.location)
            .map(|(ni, _)| ni)
        {
            used_old[oi] = true;
            used_new[ni] = true;
            pairs.push((Some(oi), Some(ni)));
        }
    }

    // Pass 1: remaining exact raw_hash matches (ordered symmetrically by location).
    for (oi, a) in old_side.iter().enumerate() {
        if used_old[oi] {
            continue;
        }
        let hit = new_side
            .iter()
            .enumerate()
            .filter(|&(ni, b)| !used_new[ni] && b.raw_hash == a.raw_hash)
            .min_by(|&(_, b1), &(_, b2)| b1.location.cmp(&b2.location))
            .map(|(ni, _)| ni);
        if let Some(ni) = hit {
            used_old[oi] = true;
            used_new[ni] = true;
            pairs.push((Some(oi), Some(ni)));
        }
    }

    // Pass 2a: exact (non-empty DoABC2 name, location) match.
    for (oi, a) in old_side.iter().enumerate() {
        if used_old[oi] {
            continue;
        }
        let Some(name) = a.doabc2_name.as_deref() else {
            continue;
        };
        if let Some(ni) = new_side
            .iter()
            .enumerate()
            .find(|&(ni, b)| !used_new[ni] && b.doabc2_name.as_deref() == Some(name) && b.location == a.location)
            .map(|(ni, _)| ni)
        {
            used_old[oi] = true;
            used_new[ni] = true;
            pairs.push((Some(oi), Some(ni)));
        }
    }

    // Pass 2b: remaining non-empty DoABC2 name match.
    for (oi, a) in old_side.iter().enumerate() {
        if used_old[oi] {
            continue;
        }
        let Some(name) = a.doabc2_name.as_deref() else {
            continue;
        };
        let hit = new_side
            .iter()
            .enumerate()
            .filter(|&(ni, b)| !used_new[ni] && b.doabc2_name.as_deref() == Some(name))
            .min_by(|&(_, b1), &(_, b2)| b1.location.cmp(&b2.location))
            .map(|(ni, _)| ni);
        if let Some(ni) = hit {
            used_old[oi] = true;
            used_new[ni] = true;
            pairs.push((Some(oi), Some(ni)));
        }
    }

    // Pass 3: exact tag_path location match.
    for (oi, a) in old_side.iter().enumerate() {
        if used_old[oi] {
            continue;
        }
        if let Some(ni) = new_side
            .iter()
            .enumerate()
            .find(|&(ni, b)| !used_new[ni] && b.location == a.location)
            .map(|(ni, _)| ni)
        {
            used_old[oi] = true;
            used_new[ni] = true;
            pairs.push((Some(oi), Some(ni)));
        }
    }

    // Remaining unpaired entries.
    for (oi, &used) in used_old.iter().enumerate() {
        if !used {
            pairs.push((Some(oi), None));
        }
    }
    for (ni, &used) in used_new.iter().enumerate() {
        if !used {
            pairs.push((None, Some(ni)));
        }
    }

    for (oi, ni) in pairs {
        match (oi, ni) {
            (Some(oi), Some(ni)) => {
                let (a, b) = (&old_side[oi], &new_side[ni]);
                let location = if a.location == b.location {
                    a.location.clone()
                } else if a.location <= b.location {
                    format!("{}<->{}", a.location, b.location)
                } else {
                    format!("{}<->{}", b.location, a.location)
                };
                let reason = if a.reason == b.reason {
                    a.reason.clone()
                } else if a.reason <= b.reason {
                    format!("{} / {}", a.reason, b.reason)
                } else {
                    format!("{} / {}", b.reason, a.reason)
                };
                report.incomplete.push(ScriptIncomplete {
                    side: "both".into(),
                    location,
                    reason,
                    raw_bytes_differ: Some(a.raw_hash != b.raw_hash),
                });
            }
            (Some(oi), None) => {
                let a = &old_side[oi];
                report.incomplete.push(ScriptIncomplete {
                    side: "old".into(),
                    location: a.location.clone(),
                    reason: a.reason.clone(),
                    raw_bytes_differ: None,
                });
            }
            (None, Some(ni)) => {
                let b = &new_side[ni];
                report.incomplete.push(ScriptIncomplete {
                    side: "new".into(),
                    location: b.location.clone(),
                    reason: b.reason.clone(),
                    raw_bytes_differ: None,
                });
            }
            (None, None) => {}
        }
    }
}

/// Fills `report.incomplete` with uncomparable ABC scripts and untraversable deep sprites.
pub(in crate::diff) fn record_incomplete_scripts(
    index: &As3PairIndex<'_>,
    report: &mut super::DiffReport,
) {
    let old_abcs = incomplete_abc_list(&index.old_inventory);
    let new_abcs = incomplete_abc_list(&index.new_inventory);
    pair_incomplete_list(&old_abcs, &new_abcs, report);

    let to_sprite_incomplete = |inv: &InputView<'_>| -> Vec<IncompleteAbc> {
        inv.untraversable_sprites()
            .iter()
            .map(|(path, hash)| IncompleteAbc {
                location: format!(
                    "[{}]",
                    path.iter().map(usize::to_string).collect::<Vec<_>>().join("/")
                ),
                doabc2_name: None,
                raw_hash: *hash,
                reason: "DefineSprite could not be traversed (nesting depth limit or truncated header)".into(),
            })
            .collect()
    };
    let old_sprites = to_sprite_incomplete(&index.old_inventory);
    let new_sprites = to_sprite_incomplete(&index.new_inventory);
    if !old_sprites.is_empty() || !new_sprites.is_empty() {
        pair_incomplete_list(&old_sprites, &new_sprites, report);
    }

    report
        .incomplete
        .sort_by(|a, b| (&a.location, &a.side, &a.reason).cmp(&(&b.location, &b.side, &b.reason)));
}

// ---------------------------------------------------------------------------
// Signatures, Metadata & Pack Structure
// ---------------------------------------------------------------------------

fn trait_name(abc: &Abc, t: &Trait) -> String {
    match abc.constants.multinames.get(t.name) {
        Some(abc::Multiname::QName { name, .. } | abc::Multiname::RtqName { name, .. } | abc::Multiname::Multiname { name, .. }) => {
            abc.str(*name).to_owned()
        }
        _ => abc.multiname_pcode(t.name),
    }
}

fn ns_qualifier(abc: &Abc, names: &NameCache, mn_idx: usize) -> String {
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

fn name(abc: &Abc, names: &NameCache, index: usize, strict: bool) -> String {
    if index == 0 {
        "*".into()
    } else {
        names.multiname(abc, index, !strict)
    }
}

fn value(abc: &Abc, names: &NameCache, value: &ValueKind, strict: bool) -> String {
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

fn encode_method_declaration(out: &mut CanonEncoder<'_>, abc: &Abc, names: &NameCache, method: usize, strict: bool) {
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

fn encode_metadata(out: &mut CanonEncoder<'_>, abc: &Abc, indices: &[usize]) {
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

fn owner_trait<'a>(abc: &'a Abc, owner: &Owner) -> Option<&'a Trait> {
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

fn metadata(abc: &Abc, t: &Trait) -> String {
    t.metadata
        .iter()
        .map(|&index| {
            let Some(m) = abc.metadata.get(index) else {
                return format!("<missing metadata {index}>");
            };
            let keys: Vec<_> = m.keys.iter().map(|&i| string_text(abc, i)).collect();
            let values: Vec<_> = m.values.iter().map(|&i| string_text(abc, i)).collect();
            format!("{} keys={keys:?} values={values:?}", string_text(abc, m.name))
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn trait_signature(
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

fn append_slot_layout(signature: &mut String, t: &Trait, ordinal: usize, slots: Option<&[Option<usize>]>, strict: bool) {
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

struct PendingMethod<'a> {
    t: &'a Trait,
    class: Option<(usize, String)>,
    is_static: bool,
    ordinal: usize,
    method_idx: usize,
    base_name: String,
    ns_qual: String,
    signature: String,
}

struct PackBuilder<'a> {
    abc: &'a Abc,
    names: &'a NameCache,
    resolver: &'a crate::diff::pcode_norm::SlotDispResolver,
    pools: &'a AbcFastPools,
    script: usize,
    strict: bool,
    entry: PackEntry,
    pending_methods: Vec<PendingMethod<'a>>,
}

fn build_pack(abc: &Abc, u_state: &UniqueAbcState, stub: &PackStub, strict: bool) -> PackEntry {
    let pools = u_state.pools();
    let names = if strict { &pools.raw_names } else { &pools.norm_names };
    let resolver = &pools.norm_resolver;
    let script = &abc.scripts[stub.script];
    let slots = effective_slots(&script.traits);
    let mut b = PackBuilder {
        abc,
        names,
        resolver,
        pools,
        script: stub.script,
        strict,
        entry: PackEntry {
            id: stub.id,
            unique_idx: stub.unique_idx,
            structure: BTreeMap::new(),
            units: BTreeMap::new(),
            frame_events: FrameEvents::Registered(BTreeMap::new()),
            instance_slot_keys: BTreeSet::new(),
        },
        pending_methods: Vec::new(),
    };
    if stub.is_simple || stub.traits.is_empty() {
        b.method(
            UnitKey::ScriptInit,
            "script initializer".into(),
            Owner::Script { script: stub.script },
            script.init,
            String::new(),
            String::new(),
        );
    }
    if !stub.is_simple && stub.traits.is_empty() {
        if let Some(claimed) = u_state.claimed_traits.get().and_then(|v| v.get(stub.script)) {
            for (ordinal, t) in script.traits.iter().enumerate() {
                if !claimed.get(ordinal).copied().unwrap_or(false) {
                    b.trait_entry(t, None, false, ordinal, slots.as_deref());
                    if let TraitData::Class { class, .. } = t.data {
                        let prefix = format!("{}.", trait_name(abc, t));
                        b.class(class, &prefix, t.name);
                    }
                }
            }
        }
    }
    for (position, &ordinal) in stub.traits.iter().enumerate() {
        let Some(t) = script.traits.get(ordinal) else {
            continue;
        };
        b.trait_entry(t, None, false, ordinal, slots.as_deref());
        if let TraitData::Class { class, .. } = t.data {
            let prefix = if position == 0 {
                String::new()
            } else {
                format!("{}.", trait_name(abc, t))
            };
            b.class(class, &prefix, t.name);
        }
    }
    b.flush_pending_methods();
    b.entry
}

/// The local (namespace-free) name of a multiname that can name a method trait.
fn multiname_short_name(abc: &Abc, index: usize) -> Option<String> {
    match abc.constants.multinames.get(index) {
        Some(abc::Multiname::QName { name, .. } | abc::Multiname::RtqName { name, .. } | abc::Multiname::Multiname { name, .. }) => {
            let text = abc.str(*name);
            (!text.is_empty()).then(|| text.to_owned())
        }
        _ => None,
    }
}

/// One decoded `addFrameScript` argument: a literal (zero-based) frame index or the
/// multiname index of the handler method reference.
enum FrameOperand {
    Int(i64),
    Handler(usize),
}

/// Reads the `argc` arguments of one call backwards from the call instruction. AVM2 emits
/// argument producers contiguously immediately before the call, so the walk never has to
/// model the whole stack — and an unrelated call (`super()`, `stop()`, `gotoAndStop(1)`,
/// `setproperty`, ...) can never degrade the pack. The accepted producer shapes are the
/// ones the compiler emits for a literal frame (`pushbyte`/`pushshort`/`pushint`/`pushuint`)
/// and for a handler reference (`getlocal0` + `getproperty` for `this.handler`, a lexical
/// reference + `getproperty` for `Class.handler`, and a bare `getlex`/`findpropstrict`
/// naming the handler directly). Returns `None` when any argument is not one of those.
fn frame_call_arguments(abc: &Abc, disasm: &Disassembly, call: usize, argc: usize) -> Option<Vec<FrameOperand>> {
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
fn event_label(abc: &Abc, disasm: &Disassembly) -> Option<String> {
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
fn handler_identity(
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
fn scan_frame_registrations(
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

impl<'a> PackBuilder<'a> {
    fn method(
        &mut self,
        key: UnitKey,
        name: String,
        owner: Owner,
        index: usize,
        mut signature: String,
        metadata: String,
    ) {
        if !signature.is_empty() {
            signature.push(' ');
        }
        signature.push_str(&method_signature(self.abc, self.names, index, self.strict));
        let has_body = self.abc.body(index).is_some() || self.abc.methods.get(index).is_none();
        self.entry.units.insert(
            key,
            MethodEntry {
                owner,
                index,
                name,
                signature,
                metadata,
                has_body,
            },
        );
    }

    fn trait_entry(&mut self, t: &'a Trait, class: Option<(usize, &str)>, is_static: bool, ordinal: usize, slots: Option<&[Option<usize>]>) {
        let prefix = class.map_or("", |(_, prefix)| prefix);
        let scope = if is_static { "static " } else { "" };
        let local = trait_name(self.abc, t);
        let accessor = match t.data {
            TraitData::Getter { .. } => "get ",
            TraitData::Setter { .. } => "set ",
            _ => "",
        };
        let ns_qual = ns_qualifier(self.abc, self.names, t.name);
        let class_owner = class.map(|(ci, _)| (ci, is_static));
        let mut signature = trait_signature(self.abc, self.names, self.resolver, t, class_owner, self.strict);
        append_slot_layout(&mut signature, t, ordinal, slots, self.strict);
        if let Some(method_idx) = t.method() {
            self.pending_methods.push(PendingMethod {
                t,
                class: class.map(|(ci, p)| (ci, p.to_owned())),
                is_static,
                ordinal,
                method_idx,
                base_name: format!("{prefix}{scope}{accessor}{local}"),
                ns_qual,
                signature,
            });
            return;
        }
        // Keep `structure` field keys free of `:` so unified-diff field parsers (`- <field>: <val>`)
        // never split inside namespace qualifiers while still distinguishing traits by namespace.
        let qualified_local = if ns_qual.is_empty() {
            local
        } else {
            let safe_ns = ns_qual.replace(':', "_");
            format!("{local} [{safe_ns}]")
        };
        let display = format!("{prefix}{scope}{accessor}{qualified_local}").replace(':', "_");
        let metadata = metadata(self.abc, t);
        let mut field = format!("trait {display} ({})", t.kind_name());
        let mut duplicate = 1;
        while self.entry.structure.contains_key(&field) {
            duplicate += 1;
            field = format!("trait {display} ({}) #{duplicate}", t.kind_name());
        }
        if class.is_some() && !is_static && matches!(t.data, TraitData::Slot { .. } | TraitData::Const { .. }) {
            self.entry.instance_slot_keys.insert(field.clone());
        }
        self.entry.structure.insert(
            field.clone(),
            format!("{} {signature}", self.names.multiname(self.abc, t.name, !self.strict)),
        );
        if !metadata.is_empty() {
            self.entry.structure.insert(format!("{field} metadata"), metadata);
        }
    }

    fn flush_pending_methods(&mut self) {
        let mut counts: HashMap<String, usize> = HashMap::new();
        for pm in &self.pending_methods {
            *counts.entry(pm.base_name.clone()).or_insert(0) += 1;
        }
        let mut used_display: HashMap<String, usize> = HashMap::new();
        let pending = std::mem::take(&mut self.pending_methods);
        for pm in pending {
            let (class_index, prefix) = pm
                .class
                .as_ref()
                .map_or((-1, ""), |(index, prefix)| (*index as i32, prefix.as_str()));
            let signature = pm.signature;
            let metadata = metadata(self.abc, pm.t);
            let mut key = UnitKey::Trait {
                class: prefix.into(),
                is_static: pm.is_static,
                kind: pm.t.kind(),
                name: self.names.multiname(self.abc, pm.t.name, !self.strict),
                duplicate: 0,
            };
            let mut duplicate = 0;
            while self.entry.units.contains_key(&key) {
                duplicate += 1;
                if let UnitKey::Trait { duplicate: d, .. } = &mut key {
                    *d = duplicate;
                }
            }
            let collides = counts.get(&pm.base_name).copied().unwrap_or(0) > 1;
            let base_disp = if collides && !pm.ns_qual.is_empty() {
                let local = trait_name(self.abc, pm.t);
                let scope = if pm.is_static { "static " } else { "" };
                let accessor = match pm.t.data {
                    TraitData::Getter { .. } => "get ",
                    TraitData::Setter { .. } => "set ",
                    _ => "",
                };
                format!("{prefix}{scope}{accessor}{}::{local}", pm.ns_qual)
            } else {
                pm.base_name
            };
            let dup_disp = used_display.entry(base_disp.clone()).or_insert(0);
            let display = if *dup_disp == 0 {
                base_disp
            } else {
                format!("{base_disp} #{}", *dup_disp + 1)
            };
            *dup_disp += 1;
            let owner = Owner::Trait(TraitOwner {
                script: self.script,
                class: class_index,
                ordinal: pm.ordinal,
                is_static: pm.is_static,
            });
            self.method(key, display, owner, pm.method_idx, signature, metadata);
        }
    }

    fn class(&mut self, index: usize, prefix: &str, trait_name_idx: usize) {
        let Some((i, c)) = self.abc.instances.get(index).zip(self.abc.classes.get(index)) else {
            return;
        };
        let flags = i.flags;
        let mut implements: Vec<_> = i
            .interfaces
            .iter()
            .map(|&x| name(self.abc, self.names, x, self.strict))
            .collect();
        implements.sort();
        self.entry.structure.extend([
            (format!("{prefix}extends"), name(self.abc, self.names, i.super_name, self.strict)),
            (format!("{prefix}implements"), implements.join(", ")),
            (format!("{prefix}class flags"), format!("0x{flags:02x}")),
            (format!("{prefix}protected namespace"), self.names.ns(i.protected_ns).to_owned()),
        ]);
        let inst_name = self.names.multiname(self.abc, i.name, !self.strict);
        let tr_name = self.names.multiname(self.abc, trait_name_idx, !self.strict);
        if inst_name != tr_name {
            self.entry
                .structure
                .insert(format!("{prefix}instance name"), inst_name);
        }
        self.method(
            UnitKey::ClassInit(prefix.into()),
            format!("{prefix}class initializer"),
            Owner::ClassInit {
                script: self.script,
                class: index,
            },
            c.cinit,
            String::new(),
            String::new(),
        );
        // Gap 1.17: always inspect interface `iinit` signature/flags even when bodyless.
        self.method(
            UnitKey::InstanceInit(prefix.into()),
            format!("{prefix}instance initializer"),
            Owner::InstanceInit {
                script: self.script,
                class: index,
            },
            i.iinit,
            String::new(),
            String::new(),
        );
        for (is_static, traits) in [(true, &c.traits), (false, &i.traits)] {
            let slots = effective_slots(traits);
            for (ordinal, t) in traits.iter().enumerate() {
                self.trait_entry(t, Some((index, prefix)), is_static, ordinal, slots.as_deref());
            }
        }
        // Frame-event registration scan. Any unreadable registration degrades the whole
        // pack (`FrameEvents::None`): a pack that cannot vouch for its registrations makes
        // no shift assertions. The map key is the class's structure prefix, which a rebuild
        // keeps stable when it renames the class and its generated `frame<N>` handlers.
        if !matches!(self.entry.frame_events, FrameEvents::None) {
            match scan_frame_registrations(self.abc, self.pools, i.iinit, &i.traits) {
                Some(registrations) if registrations.is_empty() => {}
                Some(registrations) => {
                    let local = trait_name(
                        self.abc,
                        &Trait { name: i.name, attrs: 0, data: TraitData::Class { slot_id: 0, class: index }, metadata: vec![] },
                    );
                    let package = ns_qualifier(self.abc, self.names, i.name);
                    let name = if package.is_empty() { local } else { format!("{package}.{local}") };
                    let FrameEvents::Registered(map) = &mut self.entry.frame_events else {
                        unreachable!("checked above");
                    };
                    let entry = map
                        .entry(prefix.to_owned())
                        .or_insert_with(|| FrameClassEvents { name, registrations: Vec::new() });
                    entry.registrations.extend(registrations);
                    entry.registrations.sort();
                    entry.registrations.dedup();
                }
                None => self.entry.frame_events = FrameEvents::None,
            }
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

fn activation_traits<'a>(abc: &'a Abc, pools: &AbcFastPools, method: usize, strict: bool, ids: &mut MethodIds) -> Vec<(String, &'a Trait)> {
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
            metadata(abc, t)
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

pub(in crate::diff) struct As2Entry {
    pub source: Source,
    pub digest: [u8; 32],
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::diff) struct As2Key {
    character: String,
    pub kind: Kind,
    frame: usize,
    depth: u16,
    header: String,
    duplicate: usize,
}

impl As2Key {
    pub fn display(&self) -> String {
        let prefix = if self.character.is_empty() {
            String::new()
        } else {
            format!("{}/", self.character)
        };
        let mut name = match self.kind {
            Kind::DoAction => format!("{prefix}frame_{}/DoAction", self.frame),
            Kind::DoInitAction => format!("{prefix}DoInitAction"),
            Kind::Button => format!("{prefix}Button"),
            Kind::ButtonCond => format!("{prefix}{}", self.header),
            Kind::ClipAction => format!("{prefix}frame_{}/ClipAction@{}/{}", self.frame, self.depth, self.header),
        };
        if self.duplicate > 0 {
            name.push_str(&format!(" #{}", self.duplicate + 1));
        }
        name
    }
}

pub(in crate::diff) fn as2_index(
    swf: &Swf,
    side: Side,
    id_map: &IdMap,
    deobfuscate: bool,
    show_cosmetic: bool,
) -> BTreeMap<As2Key, As2Entry> {
    use crate::tags::code::*;

    let names = Names::new(swf);
    let character = |tag: &Tag, fallback: &str| {
        let id = tag.character_id().unwrap_or(0);
        if let Some(exported) = names.export.get(&id).filter(|s| !s.is_empty()) {
            return exported.clone();
        }
        if !show_cosmetic && id != 0 {
            if let Some(CanonicalId(cid)) = id_map.get(side, id) {
                return format!("{fallback}_canon_{cid}");
            }
        }
        format!("{fallback}_{id}")
    };
    let mut entries = BTreeMap::new();
    let mut current = BTreeMap::new();
    let version = swf.header.version;
    let mut canonical = Vec::new();
    swf.walk(|path, tag| {
        let parent = &path[..path.len() - 1];
        let frame = current.entry(parent.to_vec()).or_insert(1usize);
        let mut add = |kind, index, start, end, header: Option<String>, depth| {
            let (character, frame) = match kind {
                Kind::DoInitAction => (character(tag, "sprite"), 0),
                Kind::Button | Kind::ButtonCond => (character(tag, &tag.name()), 0),
                _ => (swf.tag(parent).map_or_else(String::new, |t| character(t, &t.name())), *frame),
            };
            let mut key = As2Key {
                character,
                kind,
                frame,
                depth,
                header: header.clone().unwrap_or_default(),
                duplicate: 0,
            };
            while entries.contains_key(&key) {
                key.duplicate += 1;
            }
            let name = match kind {
                Kind::DoAction => "DoAction",
                Kind::DoInitAction => "DoInitAction",
                Kind::Button | Kind::ButtonCond => "Button",
                Kind::ClipAction => "ClipAction",
            };
            let source = Source {
                tag: path.to_vec(),
                kind,
                index,
                start,
                end,
                label: name.into(),
                export_name: name.into(),
                header,
            };
            canonical.clear();
            let mut out = CanonEncoder::new(&mut canonical, 5);
            out.byte(version);
            if deobfuscate {
                out.bytes(&source.actions_with(swf, true).to_bytes());
            } else {
                out.bytes(tag.body.get(start..end).unwrap_or(&[]));
            }
            entries.insert(
                key,
                As2Entry {
                    source,
                    digest: crate::digest::content(&canonical),
                },
            );
        };
        match tag.code {
            SHOW_FRAME => *frame += 1,
            DO_ACTION => add(Kind::DoAction, 0, 0, tag.body.len(), None, 0),
            DO_INIT_ACTION => add(Kind::DoInitAction, 0, 2.min(tag.body.len()), tag.body.len(), None, 0),
            DEFINE_BUTTON => {
                if let Some(start) = scripts::button_actions_start(tag) {
                    add(Kind::Button, 0, start, tag.body.len(), None, 0);
                }
            }
            DEFINE_BUTTON2 => {
                for (i, (flags, key, start, end)) in scripts::button_conds(tag).into_iter().enumerate() {
                    add(Kind::ButtonCond, i, start, end, Some(scripts::button_header(flags, key, false)), 0);
                }
            }
            PLACE_OBJECT2 | PLACE_OBJECT3 | PLACE_OBJECT4 => {
                if let Some((_, depth, records, _)) = scripts::clip_actions(tag, version) {
                    for (i, (flags, key, start, end)) in records.into_iter().enumerate() {
                        add(
                            Kind::ClipAction,
                            i,
                            start,
                            end,
                            Some(scripts::clip_header(flags, key, false)),
                            depth,
                        );
                    }
                }
            }
            _ => {}
        }
    });
    entries
}

#[cfg(test)]
mod frame_scan_tests {
    use super::*;
    use crate::abc::pool;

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
