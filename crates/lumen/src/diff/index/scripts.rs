use std::collections::{BTreeMap, BTreeSet};

use sha2::{Digest, Sha256};

use crate::abc::decomp::inspection::{Owner, TraitOwner};
use crate::abc::opcodes::{self, Dialect, Operand};
use crate::abc::{self, Abc, Trait, TraitData, ValueKind};
use crate::action::scripts::{self, Kind, Source};
use crate::export::inspection::{AbcView, InputId, InputView, PackId, PackView};
use crate::names::Names;
use crate::{Swf, Tag};

use crate::diff::match_::ScriptFingerprint;
use crate::diff::pcode_norm::{as3_method_fingerprint, format_as3_method_pcode};
use crate::diff::{DiffOptions, ScriptIncomplete};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::diff) struct PackKey {
    package: String,
    name: String,
    pub kind: Option<u8>,
    duplicate: usize,
}

impl PackKey {
    pub fn display(&self) -> String {
        let mut name = if self.package.is_empty() {
            self.name.clone()
        } else {
            format!("{}.{}", self.package, self.name)
        };
        if self.duplicate > 0 {
            name.push_str(&format!(" #{}", self.duplicate + 1));
        }
        name
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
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
    pub raw_digest: [u8; 32],
    pub has_body: bool,
}

pub(in crate::diff) struct PackEntry {
    pub id: PackId,
    pub structure: BTreeMap<String, String>,
    pub units: BTreeMap<UnitKey, MethodEntry>,
}

impl PackEntry {
    pub fn fingerprint(&self, abc: &Abc) -> ScriptFingerprint {
        let mut fingerprint = ScriptFingerprint::default();
        let has_methods = self
            .units
            .iter()
            .any(|(key, unit)| matches!(key, UnitKey::Trait { .. }) && unit.has_body);
        for (key, unit) in &self.units {
            if has_methods && !matches!(key, UnitKey::Trait { .. }) {
                continue;
            }
            for method in method_graph(abc, unit.index) {
                as3_method_fingerprint(abc, method, &mut fingerprint.opcodes, &mut fingerprint.constants);
            }
        }
        fingerprint
    }
}

pub(in crate::diff) struct As3Index<'a> {
    pub inventory: InputView<'a>,
    pub packs: BTreeMap<PackKey, PackEntry>,
    deobfuscated: BTreeMap<u32, Abc>,
}

impl<'a> As3Index<'a> {
    pub fn build(swf: &'a Swf, opts: &DiffOptions, id: InputId) -> Self {
        let inventory = InputView::with_input_id(id, "", swf);
        let mut deobfuscated = BTreeMap::new();
        if opts.deobfuscate {
            for view in inventory.abcs().filter(|view| view.absence_trustworthy()) {
                if let Some(abc) = view.abc() {
                    let mut abc = abc.clone();
                    for script in 0..abc.scripts.len() {
                        abc::decomp::deobf::remove_traps_script(&mut abc, script);
                    }
                    deobfuscated.insert(view.id().ordinal, abc);
                }
            }
        }
        let mut packs = BTreeMap::new();
        let mut duplicates = BTreeMap::new();
        let mut cache = BTreeMap::new();
        for view in inventory.packs() {
            let id = view.id();
            let abc = deobfuscated.get(&id.abc_ordinal()).unwrap_or_else(|| view.abc());
            let primary = view.pack().traits.first().and_then(|&index| view.script_info().traits.get(index));
            let (package, name, kind) = primary.map_or_else(
                || (String::new(), "<script initializer>".into(), None),
                |t| (abc.package_of(t.name), trait_name(abc, t), Some(t.kind())),
            );
            let count = duplicates.entry((package.clone(), name.clone(), kind)).or_insert(0);
            let key = PackKey {
                package,
                name,
                kind,
                duplicate: *count,
            };
            *count += 1;
            let entry = build_pack(abc, &view, opts.strict, cache.entry(id.abc_ordinal()).or_insert_with(BTreeMap::new));
            packs.insert(key, entry);
        }
        Self {
            inventory,
            packs,
            deobfuscated,
        }
    }

    pub fn abc(&self, pack: &PackEntry) -> Option<&Abc> {
        let ordinal = pack.id.abc_ordinal();
        self.deobfuscated
            .get(&ordinal)
            .or_else(|| self.inventory.abc_view(ordinal).and_then(|v| v.abc()))
    }
}

/// One side's uncomparable ABC scripts: parse failures and blocked pack enumerations, keyed
/// by tag path, with the SHA-256 of the exact ABC payload when the tag's raw bytes are
/// readable. These are the scripts the pack comparison silently skips, so they are reported
/// on their own instead of reading as "unchanged".
pub(in crate::diff) fn incomplete_abc_scripts(inventory: &InputView<'_>) -> BTreeMap<String, (String, Option<[u8; 32]>)> {
    let mut out = BTreeMap::new();
    for view in inventory.abcs() {
        let reason = parse_or_block_reason(&view);
        if let Some(reason) = reason {
            let hash = Some(Sha256::digest(view.raw_abc().unwrap_or_else(|| view.raw_tag())).into());
            let location = format!("[{}]", view.tag_path().iter().map(usize::to_string).collect::<Vec<_>>().join("/"));
            out.insert(location, (reason, hash));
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

/// Fills `report.incomplete` with the paired sides' uncomparable ABC scripts. Locations pair
/// by ABC tag path; `raw_bytes_differ` compares the payload hashes when both sides carry
/// readable bytes. Incomplete entries carry no FQN (their scripts never indexed), so the
/// script filter does not suppress them.
pub(in crate::diff) fn record_incomplete_scripts(
    old: &As3Index<'_>,
    new: &As3Index<'_>,
    report: &mut super::DiffReport,
) {
    let old_side = incomplete_abc_scripts(&old.inventory);
    let new_side = incomplete_abc_scripts(&new.inventory);
    let locations: BTreeSet<_> = old_side.keys().chain(new_side.keys()).cloned().collect();
    for location in locations {
        let (a, b) = (old_side.get(&location), new_side.get(&location));
        let (side, reason) = match (a, b) {
            (Some((a, _)), Some((b, _))) => ("both".into(), if a == b { a.clone() } else { format!("{a} / {b}") }),
            (Some((a, _)), None) => ("old".into(), a.clone()),
            (None, Some((b, _))) => ("new".into(), b.clone()),
            (None, None) => continue,
        };
        let raw_bytes_differ = match (a.and_then(|(_, h)| *h), b.and_then(|(_, h)| *h)) {
            (Some(a), Some(b)) => Some(a != b),
            _ => None,
        };
        report.incomplete.push(ScriptIncomplete { side, location, reason, raw_bytes_differ });
    }
}

fn trait_name(abc: &Abc, t: &Trait) -> String {
    match abc.constants.multinames.get(t.name) {
        Some(abc::Multiname::QName { name, .. } | abc::Multiname::RtqName { name, .. } | abc::Multiname::Multiname { name, .. }) => {
            abc.str(*name).to_owned()
        }
        _ => abc.multiname_pcode(t.name),
    }
}

fn name(abc: &Abc, index: usize) -> String {
    if index == 0 {
        "*".into()
    } else {
        abc.multiname_pcode(index)
    }
}

fn value(abc: &Abc, value: &ValueKind) -> String {
    match value.kind {
        0x06 => abc
            .constants
            .doubles
            .get(value.index)
            .map(|n| format!("double({:016x})", n.to_bits())),
        0x02 if abc.minor >= 17 => abc.constants.decimals.get(value.index).map(|n| format!("decimal({n:02x?})")),
        0x02 => abc.constants.floats.get(value.index).map(|n| format!("float({:08x})", n.to_bits())),
        _ => None,
    }
    .unwrap_or_else(|| abc::pcode::value_pcode(abc, value))
}

fn method_signature(abc: &Abc, method: usize) -> String {
    let Some(m) = abc.methods.get(method) else {
        return "<missing method>".into();
    };
    let optional_start = m.param_types.len().saturating_sub(m.optional.len());
    let parameters = m
        .param_types
        .iter()
        .enumerate()
        .map(|(i, &index)| {
            let mut parameter = name(abc, index);
            if let Some(&n) = m.param_names.get(i).filter(|&&n| n != 0) {
                parameter = format!("{:?}: {parameter}", abc.str(n));
            }
            if let Some(default) = i.checked_sub(optional_start).and_then(|offset| m.optional.get(offset)) {
                parameter.push_str(&format!(" = {}", value(abc, default)));
            }
            parameter
        })
        .collect::<Vec<_>>()
        .join(", ");
    format!("({parameters}) -> {} [flags {:02x}]", name(abc, m.return_type), m.flags)
}

fn metadata(abc: &Abc, t: &Trait) -> String {
    t.metadata
        .iter()
        .map(|&index| {
            let Some(m) = abc.metadata.get(index) else {
                return format!("<missing metadata {index}>");
            };
            let pairs = m
                .keys
                .iter()
                .zip(&m.values)
                .map(|(&k, &v)| (abc.str(k), abc.str(v)))
                .collect::<Vec<_>>();
            format!("{:?}{pairs:?}", abc.str(m.name))
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn trait_signature(abc: &Abc, t: &Trait, strict: bool) -> String {
    let mut signature = format!("{} [attributes {:x}]", t.kind_name(), t.attrs & !abc::trait_attr::METADATA);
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
            signature.push_str(&format!(" {}", name(abc, *type_name)));
            if let Some(default) = default {
                signature.push_str(&format!(" = {}", value(abc, default)));
            }
            if strict {
                signature.push_str(&format!(" [slot {slot_id}]"));
            }
        }
        TraitData::Method { disp_id, .. } | TraitData::Getter { disp_id, .. } | TraitData::Setter { disp_id, .. } if strict => {
            signature.push_str(&format!(" [dispatch {disp_id}]"));
        }
        TraitData::Class { slot_id, .. } | TraitData::Function { slot_id, .. } if strict => {
            signature.push_str(&format!(" [slot {slot_id}]"));
        }
        _ => {}
    }
    signature
}

struct PackBuilder<'a> {
    abc: &'a Abc,
    script: usize,
    strict: bool,
    cache: &'a mut BTreeMap<usize, [u8; 32]>,
    entry: PackEntry,
}

fn build_pack(abc: &Abc, view: &PackView<'_>, strict: bool, cache: &mut BTreeMap<usize, [u8; 32]>) -> PackEntry {
    let pack = view.pack();
    let script = &abc.scripts[pack.script];
    let mut b = PackBuilder {
        abc,
        script: pack.script,
        strict,
        cache,
        entry: PackEntry {
            id: view.id(),
            structure: BTreeMap::new(),
            units: BTreeMap::new(),
        },
    };
    if pack.is_simple || pack.traits.is_empty() {
        b.method(
            UnitKey::ScriptInit,
            "script initializer".into(),
            Owner::Script { script: pack.script },
            script.init,
            String::new(),
            String::new(),
        );
    }
    if pack.traits.is_empty() && !pack.is_simple {
        // The trailing pack of a multi-definition script uniquely owns the script initializer
        // (the branch above) and the top-level slot/const traits no other pack lists: between
        // two public definitions `pack_traits` stops at the next public trait, and its final
        // sweep keeps only file-private ones. Without this, such a slot's type or default
        // value would be invisible to the diff.
        for (ordinal, t) in script.traits.iter().enumerate() {
            if matches!(t.data, TraitData::Slot { .. } | TraitData::Const { .. }) && orphaned_top_level(abc, pack.script, ordinal) {
                b.trait_entry(t, None, false, ordinal);
            }
        }
    }
    for (position, &ordinal) in pack.traits.iter().enumerate() {
        let Some(t) = script.traits.get(ordinal) else {
            continue;
        };
        b.trait_entry(t, None, false, ordinal);
        if let TraitData::Class { class, .. } = t.data {
            let prefix = if position == 0 {
                String::new()
            } else {
                format!("{}.", trait_name(abc, t))
            };
            b.class(class, &prefix);
        }
    }
    b.entry
}

/// Whether a top-level slot/const trait is listed by none of the script's packs.
fn orphaned_top_level(abc: &Abc, script: usize, ordinal: usize) -> bool {
    !abc::decomp::script::packs_for_abc(abc, script).iter().any(|pack| pack.traits.contains(&ordinal))
}

impl PackBuilder<'_> {
    fn method(&mut self, key: UnitKey, name: String, owner: Owner, index: usize, mut signature: String, metadata: String) {
        if !signature.is_empty() {
            signature.push(' ');
        }
        signature.push_str(&method_signature(self.abc, index));
        let raw_digest = *self.cache.entry(index).or_insert_with(|| body_digest(self.abc, index, self.strict));
        let has_body = self.abc.body(index).is_some() || self.abc.methods.get(index).is_none();
        self.entry.units.insert(
            key,
            MethodEntry {
                owner,
                index,
                name,
                signature,
                metadata,
                raw_digest,
                has_body,
            },
        );
    }

    fn trait_entry(&mut self, t: &Trait, class: Option<(usize, &str)>, is_static: bool, ordinal: usize) {
        let (class_index, prefix) = class.map_or((-1, ""), |(index, prefix)| (index as i32, prefix));
        let scope = if is_static { "static " } else { "" };
        let local = trait_name(self.abc, t);
        let signature = trait_signature(self.abc, t, self.strict);
        let metadata = metadata(self.abc, t);
        let display = format!(
            "{prefix}{scope}{}{local}",
            match t.data {
                TraitData::Getter { .. } => "get ",
                TraitData::Setter { .. } => "set ",
                _ => "",
            }
        );
        let mut key = UnitKey::Trait {
            class: prefix.into(),
            is_static,
            kind: t.kind(),
            name: self.abc.multiname_pcode(t.name),
            duplicate: 0,
        };
        if let Some(index) = t.method() {
            let mut duplicate = 0;
            while self.entry.units.contains_key(&key) {
                duplicate += 1;
                if let UnitKey::Trait { duplicate: d, .. } = &mut key {
                    *d = duplicate;
                }
            }
            let display = if duplicate == 0 {
                display
            } else {
                format!("{display} #{}", duplicate + 1)
            };
            let owner = Owner::Trait(TraitOwner {
                script: self.script,
                class: class_index,
                ordinal,
                is_static,
            });
            self.method(key, display, owner, index, signature, metadata);
        } else {
            let mut field = format!("trait {display} ({})", t.kind_name());
            let mut duplicate = 1;
            while self.entry.structure.contains_key(&field) {
                duplicate += 1;
                field = format!("trait {display} ({}) #{duplicate}", t.kind_name());
            }
            self.entry
                .structure
                .insert(field.clone(), format!("{} {signature}", self.abc.multiname_pcode(t.name)));
            if !metadata.is_empty() {
                self.entry.structure.insert(format!("{field} metadata"), metadata);
            }
        }
    }

    fn class(&mut self, index: usize, prefix: &str) {
        let Some((i, c)) = self.abc.instances.get(index).zip(self.abc.classes.get(index)) else {
            return;
        };
        let flags = i.flags;
        let mut implements: Vec<_> = i.interfaces.iter().map(|&x| name(self.abc, x)).collect();
        implements.sort();
        self.entry.structure.extend([
            (format!("{prefix}extends"), name(self.abc, i.super_name)),
            (format!("{prefix}implements"), implements.join(", ")),
            (format!("{prefix}class flags"), format!("0x{flags:02x}")),
            (format!("{prefix}protected namespace"), self.abc.ns_pcode(i.protected_ns)),
        ]);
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
        if flags & abc::instance_flags::INTERFACE == 0 || self.abc.body(i.iinit).is_some() {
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
        }
        for (ordinal, t) in c.traits.iter().enumerate() {
            self.trait_entry(t, Some((index, prefix)), true, ordinal);
        }
        for (ordinal, t) in i.traits.iter().enumerate() {
            self.trait_entry(t, Some((index, prefix)), false, ordinal);
        }
    }
}

fn method_graph(abc: &Abc, root: usize) -> Vec<usize> {
    let mut methods = Vec::new();
    let mut pending = vec![root];
    let mut seen = BTreeSet::new();
    let dialect = Dialect::of(abc.major, abc.minor);
    while let Some(method) = pending.pop() {
        if !seen.insert(method) {
            continue;
        }
        methods.push(method);
        if let Some(body) = abc.body(method) {
            let handlers: Vec<_> = body.exceptions.iter().map(|e| e.target).collect();
            let instructions = opcodes::disassemble(&body.code, &handlers, dialect);
            let mut references: Vec<_> = instructions
                .iter()
                .flat_map(|i| i.kinds.iter().zip(&i.operands))
                .filter_map(|(kind, &operand)| (*kind == Operand::MethodIndex).then_some(operand as usize))
                .collect();
            references.extend(body.traits.iter().filter_map(Trait::method));
            pending.extend(references.into_iter().rev());
        }
    }
    methods
}

fn body_digest(abc: &Abc, root: usize, strict: bool) -> [u8; 32] {
    let mut hash = Sha256::new();
    let mut part = |bytes: &[u8]| {
        hash.update((bytes.len() as u64).to_le_bytes());
        hash.update(bytes);
    };
    for method in method_graph(abc, root) {
        // The root signature is compared independently. Nested signatures affect the body.
        if method != root {
            part(method_signature(abc, method).as_bytes());
        }
        if let Some(body) = abc.body(method) {
            part(&[1]);
            part(&body.code);
            for line in format_as3_method_pcode(abc, method, true) {
                part(line.as_bytes());
            }
            part(body_trait_lines(abc, method, strict).join("\n").as_bytes());
        } else {
            part(&[0]);
        }
    }
    hash.finalize().into()
}

fn body_trait_lines(abc: &Abc, method: usize, strict: bool) -> Vec<String> {
    let Some(body) = abc.body(method) else {
        return Vec::new();
    };
    let mut lines = Vec::new();
    for t in &body.traits {
        lines.push(format!(
            "activation {} {} {}",
            abc.multiname_pcode(t.name),
            trait_signature(abc, t, strict),
            metadata(abc, t)
        ));
    }
    lines.sort();
    lines
}

pub(in crate::diff) fn as3_pcode(abc: &Abc, unit: &MethodEntry, strict: bool) -> Vec<String> {
    let mut lines = Vec::new();
    for (i, method) in method_graph(abc, unit.index).into_iter().enumerate() {
        if i > 0 {
            lines.push(format!("referenced method {} {}", i - 1, method_signature(abc, method)));
        }
        lines.extend(body_trait_lines(abc, method, strict));
        lines.extend(format_as3_method_pcode(abc, method, strict));
    }
    lines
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

pub(in crate::diff) fn as2_index(swf: &Swf, deobfuscate: bool) -> BTreeMap<As2Key, As2Entry> {
    use crate::tags::code::*;

    let names = Names::new(swf);
    let character = |tag: &Tag, fallback: &str| {
        let id = tag.character_id().unwrap_or(0);
        names
            .export
            .get(&id)
            .filter(|s| !s.is_empty())
            .cloned()
            .unwrap_or_else(|| format!("{fallback}_{id}"))
    };
    let mut entries = BTreeMap::new();
    let mut current = BTreeMap::new();
    let version = swf.header.version;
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
            let mut hash = Sha256::new();
            hash.update([version]);
            if deobfuscate {
                hash.update(source.actions_with(swf, true).to_bytes());
            } else {
                hash.update(tag.body.get(start..end).unwrap_or(&[]));
            }
            entries.insert(
                key,
                As2Entry {
                    source,
                    digest: hash.finalize().into(),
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
