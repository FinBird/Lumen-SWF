use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::{Arc, OnceLock};

use rayon::prelude::*;

use crate::abc::decomp::inspection::{Owner, TraitOwner};
use crate::abc::names::NameCache;
use crate::abc::{self, ns_kind, Abc, Trait, TraitData};
use crate::export::inspection::{InputId, InputView, PackId};
use crate::Swf;

pub(in crate::diff) use super::as2::{as2_index, As2Entry, As2Key};
use super::as3_format::*;
pub(in crate::diff) use super::as3_format::{
    activation_traits, as3_pcode_both, encode_graph, method_graph, MethodGraph,
};
use super::frame_scan::*;
pub(in crate::diff) use super::incomplete::record_incomplete_scripts;
use crate::diff::align::{self, Pair, ScriptFingerprint};
use crate::diff::frame_events::{FrameClassEvents, FrameEvents};
use crate::diff::pcode_norm::{
    as3_body_fingerprint, effective_slots, method_signature, name, render_body, AbcFastPools,
    CanonEncoder, MethodIds,
};
use crate::diff::util::matches_filter;
use crate::diff::{DiffOptions, ScriptMode};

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
    /// The comparison form: equal exactly when only compiler position values moved.
    pub drift_key: String,
    pub has_body: bool,
}

pub(in crate::diff) struct PackEntry {
    pub id: PackId,
    pub unique_idx: usize,
    pub structure: BTreeMap<String, String>,
    /// The semantic half of every `"{field} metadata"` structure entry: the same
    /// rendering with compiler position markers dropped.
    pub structure_drift_key: BTreeMap<String, String>,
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
                        let pkg = pack_package_name(
                            abc,
                            u_state,
                            t.name,
                            opts.script_mode == ScriptMode::Pcode,
                        );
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

        let raw_old =
            collect_raw_stubs(&old_inventory, &dedup.old_unique_of_ordinal, &old_abc_names);
        let raw_new =
            collect_raw_stubs(&new_inventory, &dedup.new_unique_of_ordinal, &new_abc_names);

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

        let pairs = align::align(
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
                    if a.unique_idx == b.unique_idx
                        && a.script == b.script
                        && a.pack_idx == b.pack_idx
                    {
                        // Lever L1 fast-identical hit: same unique parsed ABC + same pack coordinates.
                        continue;
                    }
                    old_need_build.insert(key.clone());
                    new_need_build.insert(key.clone());
                    active_pairs.push(AlignedAs3::SamePair(key.clone()));
                }
                Pair::Renamed(a_key, b_key, score) => {
                    if !matches_filter(opts, &a_key.display())
                        && !matches_filter(opts, &b_key.display())
                    {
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
        let ensure_claimed =
            |inv: &InputView<'_>, need: &BTreeSet<PackKey>, stubs: &BTreeMap<PackKey, PackStub>| {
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
                let u_state = unique[stub.unique_idx]
                    .as_ref()
                    .expect("unique ABC present");
                let entry = build_pack(
                    &u_state.abc,
                    u_state,
                    stub,
                    opts.script_mode == ScriptMode::Pcode,
                );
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
        &self.unique[pack.unique_idx]
            .as_ref()
            .expect("unique ABC present")
            .abc
    }

    pub fn pools_of_pack(&self, pack: &PackEntry) -> &AbcFastPools {
        self.unique[pack.unique_idx]
            .as_ref()
            .expect("unique ABC present")
            .pools()
    }
}

/// Renders both p-code spellings from an already-decoded [`MethodGraph`], sparing the
/// second `decode_body` pass [`as3_pcode_both`] would spend. The rendering is identical to
/// [`as3_pcode_both`]; only the decode is skipped.
pub(in crate::diff) fn render_graph(
    abc: &Abc,
    pools: &AbcFastPools,
    graph: &MethodGraph,
    need_raw: bool,
    need_norm: bool,
) -> (Vec<String>, Vec<String>) {
    let render = |strict| {
        let names = if strict {
            &pools.raw_names
        } else {
            &pools.norm_names
        };
        let mut ids = MethodIds::from_graph(graph.iter().map(|&(method, _)| method));
        let mut lines = Vec::new();
        for (i, (method, decoded)) in graph.iter().enumerate() {
            if i != 0 {
                lines.push(format!(
                    "referenced method {} {}",
                    i - 1,
                    method_signature(abc, names, *method, strict)
                ));
            }
            lines.extend(
                activation_traits(abc, pools, *method, strict, &mut ids)
                    .into_iter()
                    .map(|(line, _)| line),
            );
            if let Some((body, disasm)) = abc.body(*method).zip(decoded.as_ref()) {
                render_body(&mut lines, abc, pools, body, disasm, strict, &mut ids);
            } else if abc.methods.get(*method).is_none() {
                lines.push(format!("missing-method#{method}"));
            }
        }
        lines
    };
    (
        if need_raw { render(true) } else { Vec::new() },
        if need_norm { render(false) } else { Vec::new() },
    )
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
    let has_methods = pack
        .units
        .iter()
        .any(|(key, unit)| matches!(key, UnitKey::Trait { .. }) && unit.has_body);
    for (key, entry) in &pack.units {
        let mut out = CanonEncoder::new(&mut bytes, 4);
        encode_unit_key(&mut out, key);
        out.text(&entry.signature);
        encode_method_declaration(&mut out, abc, &pools.norm_names, entry.index, false);
        encode_metadata(
            &mut out,
            abc,
            owner_trait(abc, &entry.owner).map_or(&[], |t| t.metadata.as_slice()),
        );
        out.byte(u8::from(entry.has_body));
        if entry.has_body {
            unit.clear();
            let graph = method_graph(abc, pools, entry.index);
            if !has_methods || matches!(key, UnitKey::Trait { .. }) {
                for (_, decoded) in &graph {
                    if let Some(decoded) = decoded {
                        as3_body_fingerprint(
                            abc,
                            pools,
                            decoded,
                            &mut fp.opcodes,
                            &mut fp.constants,
                            &mut fp.immediates,
                        );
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
        UnitKey::ClassInit(class) => {
            out.byte(1);
            out.text(class);
        }
        UnitKey::InstanceInit(class) => {
            out.byte(2);
            out.text(class);
        }
        UnitKey::Trait {
            class,
            is_static,
            kind,
            name,
            duplicate,
        } => {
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

// ---------------------------------------------------------------------------
// Signatures, Metadata & Pack Structure
// ---------------------------------------------------------------------------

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
    let names = if strict {
        &pools.raw_names
    } else {
        &pools.norm_names
    };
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
            structure_drift_key: BTreeMap::new(),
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
            Owner::Script {
                script: stub.script,
            },
            script.init,
            String::new(),
            RenderedMetadata {
                raw: String::new(),
                drift_key: String::new(),
            },
        );
    }
    if !stub.is_simple && stub.traits.is_empty() {
        if let Some(claimed) = u_state
            .claimed_traits
            .get()
            .and_then(|v| v.get(stub.script))
        {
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

impl<'a> PackBuilder<'a> {
    fn method(
        &mut self,
        key: UnitKey,
        name: String,
        owner: Owner,
        index: usize,
        mut signature: String,
        meta: RenderedMetadata,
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
                metadata: meta.raw,
                drift_key: meta.drift_key,
                has_body,
            },
        );
    }

    fn trait_entry(
        &mut self,
        t: &'a Trait,
        class: Option<(usize, &str)>,
        is_static: bool,
        ordinal: usize,
        slots: Option<&[Option<usize>]>,
    ) {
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
        let mut signature = trait_signature(
            self.abc,
            self.names,
            self.resolver,
            t,
            class_owner,
            self.strict,
        );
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
        let meta = metadata(self.abc, t);
        let mut field = format!("trait {display} ({})", t.kind_name());
        let mut duplicate = 1;
        while self.entry.structure.contains_key(&field) {
            duplicate += 1;
            field = format!("trait {display} ({}) #{duplicate}", t.kind_name());
        }
        if class.is_some()
            && !is_static
            && matches!(t.data, TraitData::Slot { .. } | TraitData::Const { .. })
        {
            self.entry.instance_slot_keys.insert(field.clone());
        }
        self.entry.structure.insert(
            field.clone(),
            format!(
                "{} {signature}",
                self.names.multiname(self.abc, t.name, !self.strict)
            ),
        );
        if !meta.raw.is_empty() {
            self.entry
                .structure
                .insert(format!("{field} metadata"), meta.raw);
            self.entry
                .structure_drift_key
                .insert(format!("{field} metadata"), meta.drift_key);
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
            let meta = metadata(self.abc, pm.t);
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
            self.method(key, display, owner, pm.method_idx, signature, meta);
        }
    }

    fn class(&mut self, index: usize, prefix: &str, trait_name_idx: usize) {
        let Some((i, c)) = self
            .abc
            .instances
            .get(index)
            .zip(self.abc.classes.get(index))
        else {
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
            (
                format!("{prefix}extends"),
                name(self.abc, self.names, i.super_name, self.strict),
            ),
            (format!("{prefix}implements"), implements.join(", ")),
            (format!("{prefix}class flags"), format!("0x{flags:02x}")),
            (
                format!("{prefix}protected namespace"),
                self.names.ns(i.protected_ns).to_owned(),
            ),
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
            RenderedMetadata {
                raw: String::new(),
                drift_key: String::new(),
            },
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
            RenderedMetadata {
                raw: String::new(),
                drift_key: String::new(),
            },
        );
        for (is_static, traits) in [(true, &c.traits), (false, &i.traits)] {
            let slots = effective_slots(traits);
            for (ordinal, t) in traits.iter().enumerate() {
                self.trait_entry(
                    t,
                    Some((index, prefix)),
                    is_static,
                    ordinal,
                    slots.as_deref(),
                );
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
                        &Trait {
                            name: i.name,
                            attrs: 0,
                            data: TraitData::Class {
                                slot_id: 0,
                                class: index,
                            },
                            metadata: vec![],
                        },
                    );
                    let package = ns_qualifier(self.abc, self.names, i.name);
                    let name = if package.is_empty() {
                        local
                    } else {
                        format!("{package}.{local}")
                    };
                    let FrameEvents::Registered(map) = &mut self.entry.frame_events else {
                        unreachable!("checked above");
                    };
                    let entry = map
                        .entry(prefix.to_owned())
                        .or_insert_with(|| FrameClassEvents {
                            name,
                            registrations: Vec::new(),
                        });
                    entry.registrations.extend(registrations);
                    entry.registrations.sort();
                    entry.registrations.dedup();
                }
                None => self.entry.frame_events = FrameEvents::None,
            }
        }
    }
}
