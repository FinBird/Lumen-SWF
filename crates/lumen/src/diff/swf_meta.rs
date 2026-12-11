//! Diffing of SWF-level metadata/control tags, symbol/export bindings, and DoABC container metadata.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use sha2::{Digest, Sha256};

use crate::abc::{tag_abc, tag_name_range, Abc, ParseNotes};
use crate::io::Reader;
use crate::tags::{code, Tag};
use crate::types::Rgba;
use crate::Swf;

use super::index::{CanonicalId, IdMap, Side};
use super::{
    matches_filter, AbcMetaChange, AbcMetaDiff, BindingChange, BindingDiff, BindingKind,
    DiffOptions, DiffReport, FieldChange,
};

pub(super) fn diff_swf_meta(
    old: &Swf,
    new: &Swf,
    _opts: &DiffOptions,
    report: &mut DiffReport,
) {
    let old_fields = collect_swf_meta_fields(old);
    let new_fields = collect_swf_meta_fields(new);
    let keys: BTreeSet<&String> = old_fields.keys().chain(new_fields.keys()).collect();
    for key in keys {
        let old_val = old_fields.get(key).cloned().unwrap_or_default();
        let new_val = new_fields.get(key).cloned().unwrap_or_default();
        if old_val != new_val {
            report.swf.push(FieldChange {
                field: key.clone(),
                old: old_val,
                new: new_val,
            });
            report.summary.modified += 1;
        }
    }
}

fn collect_swf_meta_fields(swf: &Swf) -> BTreeMap<String, String> {
    let mut fields = BTreeMap::new();
    let mut counts: BTreeMap<&'static str, usize> = BTreeMap::new();

    let mut next_prefix = |base: &'static str| -> String {
        let n = counts.entry(base).or_insert(0);
        *n += 1;
        if *n == 1 {
            base.to_string()
        } else {
            format!("{base} #{}", *n)
        }
    };

    for tag in &swf.timeline.tags {
        let mut r = Reader::new(&tag.body);
        match tag.code {
            code::FILE_ATTRIBUTES => {
                let prefix = next_prefix("file_attributes");
                if let Ok(v) = r.u32() {
                    fields.insert(format!("{prefix}.use_direct_blit"), (v & 0x40 != 0).to_string());
                    fields.insert(format!("{prefix}.use_gpu"), (v & 0x20 != 0).to_string());
                    fields.insert(format!("{prefix}.has_metadata"), (v & 0x10 != 0).to_string());
                    fields.insert(format!("{prefix}.actionscript3"), (v & 0x08 != 0).to_string());
                    fields.insert(
                        format!("{prefix}.no_cross_domain_cache"),
                        (v & 0x04 != 0).to_string(),
                    );
                    fields.insert(format!("{prefix}.use_network"), (v & 0x01 != 0).to_string());
                    if v & 0x02 != 0 {
                        fields.insert(format!("{prefix}.swf_relative_urls"), "true".to_string());
                    }
                    let extra = v & !0x7f;
                    if extra != 0 {
                        fields.insert(format!("{prefix}.extra_flags"), format!("0x{extra:08x}"));
                    }
                } else {
                    fields.insert(prefix, format!("<truncated:{}>", hex_bytes(&tag.body)));
                }
            }
            code::SCRIPT_LIMITS => {
                let prefix = next_prefix("script_limits");
                if let (Ok(max_rec), Ok(timeout)) = (r.u16(), r.u16()) {
                    fields.insert(format!("{prefix}.max_recursion_depth"), max_rec.to_string());
                    fields.insert(format!("{prefix}.script_timeout_seconds"), timeout.to_string());
                } else {
                    fields.insert(prefix, format!("<truncated:{}>", hex_bytes(&tag.body)));
                }
            }
            code::METADATA => {
                let key = next_prefix("metadata");
                let xml = r.string().unwrap_or_default().replace("\r\n", "\n");
                fields.insert(key, xml);
            }
            code::SET_BACKGROUND_COLOR => {
                let key = next_prefix("background_color");
                match Rgba::read_rgb(&mut r) {
                    Ok(color) => {
                        fields.insert(key, color.hex());
                    }
                    Err(_) => {
                        fields.insert(key, format!("<truncated:{}>", hex_bytes(&tag.body)));
                    }
                }
            }
            code::PROTECT => {
                let key = next_prefix("protect");
                let value = if r.is_empty() {
                    "present".to_string()
                } else {
                    let hash = r.string().unwrap_or_default();
                    if hash.is_empty() {
                        "present".to_string()
                    } else {
                        format!("protected ({hash})")
                    }
                };
                fields.insert(key, value);
            }
            code::ENABLE_DEBUGGER => {
                let key = next_prefix("enable_debugger");
                let value = if r.is_empty() {
                    "enabled".to_string()
                } else {
                    let hash = r.string().unwrap_or_default();
                    if hash.is_empty() {
                        "enabled".to_string()
                    } else {
                        format!("enabled ({hash})")
                    }
                };
                fields.insert(key, value);
            }
            code::ENABLE_DEBUGGER2 => {
                let key = next_prefix("enable_debugger2");
                let value = if r.skip(2).is_ok() {
                    let hash = r.string().unwrap_or_default();
                    if hash.is_empty() {
                        "enabled".to_string()
                    } else {
                        format!("enabled ({hash})")
                    }
                } else {
                    format!("<truncated:{}>", hex_bytes(&tag.body))
                };
                fields.insert(key, value);
            }
            code::ENABLE_TELEMETRY => {
                let key = next_prefix("enable_telemetry");
                let value = if r.skip(2).is_ok() {
                    if r.remaining() >= 32 {
                        format!("protected ({})", hex_bytes(r.rest()))
                    } else if r.remaining() > 0 {
                        format!("<truncated:{}>", hex_bytes(r.rest()))
                    } else {
                        "enabled".to_string()
                    }
                } else {
                    format!("<truncated:{}>", hex_bytes(&tag.body))
                };
                fields.insert(key, value);
            }
            code::PRODUCT_INFO => {
                let prefix = next_prefix("product_info");
                let parsed = (|| -> crate::Result<(u32, u32, u8, u8, u64, u64)> {
                    let product_id = r.u32()?;
                    let edition = r.u32()?;
                    let major = r.u8()?;
                    let minor = r.u8()?;
                    let build = u64::from(r.u32()?) | (u64::from(r.u32()?) << 32);
                    let date = u64::from(r.u32()?) | (u64::from(r.u32()?) << 32);
                    Ok((product_id, edition, major, minor, build, date))
                })();
                match parsed {
                    Ok((product_id, edition, major, minor, build, date)) => {
                        fields.insert(format!("{prefix}.product_id"), product_id.to_string());
                        fields.insert(format!("{prefix}.edition"), edition.to_string());
                        fields.insert(format!("{prefix}.version"), format!("{major}.{minor}"));
                        fields.insert(format!("{prefix}.build"), build.to_string());
                        fields.insert(format!("{prefix}.compile_date"), date.to_string());
                    }
                    Err(_) => {
                        fields.insert(prefix, format!("<truncated:{}>", hex_bytes(&tag.body)));
                    }
                }
            }
            code::DEBUG_ID => {
                let key = next_prefix("debug_id");
                fields.insert(key, hex_bytes(&tag.body));
            }
            code::IMPORT_ASSETS | code::IMPORT_ASSETS2 => {
                let prefix = next_prefix("import_assets");
                let parsed = (|| -> crate::Result<(String, Vec<String>)> {
                    let url = r.string()?;
                    if tag.code == code::IMPORT_ASSETS2 {
                        r.skip(2)?;
                    }
                    let count = r.u16()?;
                    let mut symbols = Vec::new();
                    for _ in 0..count {
                        if r.is_empty() {
                            break;
                        }
                        let Ok(_) = r.u16() else { break };
                        let Ok(name) = r.string() else { break };
                        symbols.push(name);
                    }
                    symbols.sort();
                    Ok((url, symbols))
                })();
                match parsed {
                    Ok((url, symbols)) => {
                        fields.insert(format!("{prefix}.url"), url);
                        fields.insert(format!("{prefix}.symbols"), symbols.join(", "));
                    }
                    Err(_) => {
                        fields.insert(prefix, format!("<truncated:{}>", hex_bytes(&tag.body)));
                    }
                }
            }
            code::DEFINE_SCENE_AND_FRAME_LABEL_DATA => {
                let prefix = next_prefix("scene_frame_labels");
                let parsed = (|| -> crate::Result<(Vec<String>, Vec<String>)> {
                    let scene_count = r.encoded_u32()?;
                    let mut scenes = Vec::new();
                    for _ in 0..scene_count {
                        if r.is_empty() {
                            break;
                        }
                        let Ok(offset) = r.encoded_u32() else { break };
                        let Ok(name) = r.string() else { break };
                        scenes.push(format!("frame {}: {name}", u64::from(offset) + 1));
                    }
                    let label_count = r.encoded_u32()?;
                    let mut labels = Vec::new();
                    for _ in 0..label_count {
                        if r.is_empty() {
                            break;
                        }
                        let Ok(frame) = r.encoded_u32() else { break };
                        let Ok(name) = r.string() else { break };
                        labels.push(format!("frame {}: {name}", u64::from(frame) + 1));
                    }
                    Ok((scenes, labels))
                })();
                match parsed {
                    Ok((scenes, labels)) => {
                        if !scenes.is_empty() {
                            fields.insert(format!("{prefix}.scenes"), scenes.join("; "));
                        }
                        if !labels.is_empty() {
                            fields.insert(format!("{prefix}.frame_labels"), labels.join("; "));
                        }
                    }
                    Err(_) => {
                        fields.insert(prefix, format!("<truncated:{}>", hex_bytes(&tag.body)));
                    }
                }
            }
            _ => {}
        }
    }

    fields
}

// ---------------------------------------------------------------------------
// Bindings (SymbolClass + ExportAssets)

pub(super) fn diff_bindings(
    old: &Swf,
    new: &Swf,
    id_map: &IdMap,
    opts: &DiffOptions,
    report: &mut DiffReport,
) {
    let mut old_map = collect_bindings(old);
    let mut new_map = collect_bindings(new);
    let keys: BTreeSet<(BindingKind, String)> =
        old_map.keys().chain(new_map.keys()).cloned().collect();

    for key in keys {
        if !matches_filter(opts, &key.1) {
            continue;
        }
        let old_ids = old_map.remove(&key).unwrap_or_default();
        let new_ids = new_map.remove(&key).unwrap_or_default();
        let (kind, name) = key;

        if kind == BindingKind::DocumentClass {
            match (old_ids.is_empty(), new_ids.is_empty()) {
                (false, false) | (true, true) => {}
                (true, false) => {
                    report.bindings.push(BindingDiff {
                        kind,
                        name,
                        change: BindingChange::Added {
                            target: "root".to_string(),
                        },
                    });
                    report.summary.added += 1;
                }
                (false, true) => {
                    report.bindings.push(BindingDiff {
                        kind,
                        name,
                        change: BindingChange::Removed {
                            target: "root".to_string(),
                        },
                    });
                    report.summary.removed += 1;
                }
            }
            continue;
        }

        #[derive(Clone, Copy)]
        struct Target {
            raw: u16,
            canon: Option<CanonicalId>,
        }

        let old_targets: Vec<Target> = old_ids
            .into_iter()
            .map(|raw| Target {
                raw,
                canon: id_map.get(Side::Old, raw),
            })
            .collect();
        let mut new_targets: VecDeque<Target> = new_ids
            .into_iter()
            .map(|raw| Target {
                raw,
                canon: id_map.get(Side::New, raw),
            })
            .collect();

        let mut old_left = Vec::new();
        for old_t in old_targets {
            // Match exact same raw ID first, then same canonical asset identity.
            let matched = new_targets
                .iter()
                .position(|new_t| new_t.raw == old_t.raw && new_t.canon == old_t.canon)
                .or_else(|| {
                    old_t.canon.and_then(|c| {
                        new_targets
                            .iter()
                            .position(|new_t| new_t.canon == Some(c))
                    })
                });
            if let Some(pos) = matched {
                let new_t = new_targets.remove(pos).unwrap();
                if old_t.raw != new_t.raw && opts.show_cosmetic {
                    report.bindings.push(BindingDiff {
                        kind,
                        name: name.clone(),
                        change: BindingChange::Modified {
                            old_target: format!("id:{}", old_t.raw),
                            new_target: format!("id:{}", new_t.raw),
                        },
                    });
                    report.summary.modified += 1;
                }
            } else {
                old_left.push(old_t);
            }
        }

        let mut old_left = VecDeque::from(old_left);
        while !old_left.is_empty() && !new_targets.is_empty() {
            let old_t = old_left.pop_front().unwrap();
            let new_t = new_targets.pop_front().unwrap();
            report.bindings.push(BindingDiff {
                kind,
                name: name.clone(),
                change: BindingChange::Modified {
                    old_target: format!("id:{}", old_t.raw),
                    new_target: format!("id:{}", new_t.raw),
                },
            });
            report.summary.modified += 1;
        }
        while let Some(old_t) = old_left.pop_front() {
            report.bindings.push(BindingDiff {
                kind,
                name: name.clone(),
                change: BindingChange::Removed {
                    target: format!("id:{}", old_t.raw),
                },
            });
            report.summary.removed += 1;
        }
        while let Some(new_t) = new_targets.pop_front() {
            report.bindings.push(BindingDiff {
                kind,
                name: name.clone(),
                change: BindingChange::Added {
                    target: format!("id:{}", new_t.raw),
                },
            });
            report.summary.added += 1;
        }
    }
}

fn collect_bindings(swf: &Swf) -> BTreeMap<(BindingKind, String), Vec<u16>> {
    let mut map: BTreeMap<(BindingKind, String), Vec<u16>> = BTreeMap::new();
    swf.walk(|_, tag| {
        if tag.code != code::SYMBOL_CLASS && tag.code != code::EXPORT_ASSETS {
            return;
        }
        let mut r = Reader::new(&tag.body);
        let Ok(count) = r.u16() else { return };
        for _ in 0..count {
            if r.is_empty() {
                break;
            }
            let (Ok(id), Ok(name)) = (r.u16(), r.string()) else {
                break;
            };
            let kind = if tag.code == code::EXPORT_ASSETS {
                BindingKind::ExportAsset
            } else if id == 0 {
                BindingKind::DocumentClass
            } else {
                BindingKind::SymbolClass
            };
            let ids = map.entry((kind, name)).or_default();
            if !ids.contains(&id) {
                ids.push(id);
            }
        }
    });
    for ids in map.values_mut() {
        ids.sort_unstable();
    }
    map
}

// ---------------------------------------------------------------------------
// DoABC / DoABC2 container metadata

struct AbcContainer<'a> {
    path: Vec<usize>,
    tag: &'a Tag,
}

pub(super) fn diff_abc_meta(
    old: &Swf,
    new: &Swf,
    opts: &DiffOptions,
    report: &mut DiffReport,
) {
    let mut old_containers = collect_abc_containers(old);
    let mut new_containers = collect_abc_containers(new);

    // Named DoABC2 containers keep the existing name+ordinal attribution.
    let named_keys: BTreeSet<(String, usize)> = old_containers
        .keys()
        .chain(new_containers.keys())
        .filter(|(name, _)| !name.is_empty())
        .cloned()
        .collect();
    for key in named_keys {
        let old_c = old_containers.remove(&key);
        let new_c = new_containers.remove(&key);
        let location = format_abc_location(
            &key,
            new_c.as_ref().or(old_c.as_ref()).map(|c| c.path.as_slice()),
        );
        if !matches_filter(opts, &location) {
            continue;
        }
        emit_abc_diff(old_c.as_ref(), new_c.as_ref(), &location, report);
    }

    // Unnamed DoABC/DoABC2 containers: lock byte-identical raw containers first, so an
    // insertion or deletion at the front cannot shift every later container onto a
    // different partner. The leftovers are attributed in their original order.
    let old_unnamed: Vec<AbcContainer<'_>> = old_containers
        .into_iter()
        .filter(|((name, _), _)| name.is_empty())
        .map(|(_, container)| container)
        .collect();
    let new_unnamed: Vec<AbcContainer<'_>> = new_containers
        .into_iter()
        .filter(|((name, _), _)| name.is_empty())
        .map(|(_, container)| container)
        .collect();
    for (old_c, new_c) in pair_unnamed_abc(old_unnamed, new_unnamed) {
        let location = unnamed_abc_location(old_c.as_ref(), new_c.as_ref());
        if !matches_filter(opts, &location) {
            continue;
        }
        emit_abc_diff(old_c.as_ref(), new_c.as_ref(), &location, report);
    }
}

/// Exact raw-container identity: identical tag kind and byte-identical body.
fn same_raw_abc_container(a: &AbcContainer<'_>, b: &AbcContainer<'_>) -> bool {
    a.tag.code == b.tag.code && a.tag.body == b.tag.body
}

/// The lookup key of one unnamed ABC container: its digest, its code bytes' length, and the
/// exact bytes. The digest only buckets candidates; the exact bytes establish identity, so a
/// digest collision cannot pair different containers.
type AbcCandidateKey<'a> = ([u8; 32], u16, &'a [u8]);

/// Pairs unnamed containers by exact raw bytes first, then by original order so
/// added/removed entries stay on the side and path where they actually occurred.
fn pair_unnamed_abc<'a>(
    old: Vec<AbcContainer<'a>>,
    new: Vec<AbcContainer<'a>>,
) -> Vec<(Option<AbcContainer<'a>>, Option<AbcContainer<'a>>)> {
    // The digest only buckets candidates; the exact code and body slice in the key
    // establish identity, so a digest collision cannot pair different containers.
    let mut new_by_key: BTreeMap<AbcCandidateKey<'a>, VecDeque<usize>> = BTreeMap::new();
    for (i, new_c) in new.iter().enumerate() {
        new_by_key
            .entry(abc_candidate_key(new_c))
            .or_default()
            .push_back(i);
    }

    let mut new_slots: Vec<Option<AbcContainer<'a>>> = new.into_iter().map(Some).collect();
    let mut pairs = Vec::new();
    let mut old_left = Vec::new();

    for old_c in old {
        let key = abc_candidate_key(&old_c);
        let hit = new_by_key.get_mut(&key).and_then(|slots| slots.pop_front());
        match hit {
            Some(i) => pairs.push((Some(old_c), new_slots[i].take())),
            None => old_left.push(old_c),
        }
    }

    let mut new_left: VecDeque<AbcContainer<'a>> = new_slots.into_iter().flatten().collect();
    for old_c in old_left {
        pairs.push((Some(old_c), new_left.pop_front()));
    }
    for new_c in new_left {
        pairs.push((None, Some(new_c)));
    }
    pairs
}

fn abc_candidate_key<'a>(c: &AbcContainer<'a>) -> ([u8; 32], u16, &'a [u8]) {
    let tag: &'a Tag = c.tag;
    let mut scratch = Vec::new();
    {
        let mut encoder = crate::diff::pcode_norm::CanonEncoder::new(&mut scratch, 6);
        encoder.u32(u32::from(tag.code));
        encoder.bytes(&tag.body);
    }
    (crate::digest::candidate(&scratch), tag.code, tag.body.as_slice())
}

fn unnamed_abc_location(
    old_c: Option<&AbcContainer<'_>>,
    new_c: Option<&AbcContainer<'_>>,
) -> String {
    match (old_c, new_c) {
        (Some(oc), Some(nc)) if oc.path != nc.path => {
            let a = abc_path_label(&oc.path);
            let b = abc_path_label(&nc.path);
            if a <= b { format!("{a}<->{b}") } else { format!("{b}<->{a}") }
        }
        _ => {
            let path = new_c
                .or(old_c)
                .map_or(&[][..], |c| c.path.as_slice());
            abc_path_label(path)
        }
    }
}

fn emit_abc_diff(
    old_c: Option<&AbcContainer<'_>>,
    new_c: Option<&AbcContainer<'_>>,
    location: &str,
    report: &mut DiffReport,
) {
    match (old_c, new_c) {
        (Some(old_c), Some(new_c)) => {
            // Fast-path: identical raw DoABC/DoABC2 tag bytes skip ABC parsing completely.
            if same_raw_abc_container(old_c, new_c) {
                return;
            }
            let old_info = inspect_abc_container(old_c.tag);
            let new_info = inspect_abc_container(new_c.tag);

            let mut old_fields = old_info.header_fields();
            let mut new_fields = new_info.header_fields();
            // Only compare ABC-level fields when both sides parsed cleanly; a failed parse
            // is already reported in `[incomplete]` without fabricating empty diffs.
            if let (Some(a), Some(b)) = (&old_info.abc, &new_info.abc) {
                a.insert_into(&mut old_fields);
                b.insert_into(&mut new_fields);
            }

            let details = diff_field_maps(&old_fields, &new_fields);
            if !details.is_empty() {
                report.abc.push(AbcMetaDiff {
                    location: location.to_string(),
                    change: AbcMetaChange::Modified { details },
                });
                report.summary.modified += 1;
            }
        }
        (None, Some(new_c)) => {
            let info = inspect_abc_container(new_c.tag);
            let mut fields = info.header_fields();
            if let Some(abc) = &info.abc {
                abc.insert_into(&mut fields);
            }
            let details = fields
                .into_iter()
                .map(|(field, new)| FieldChange {
                    field,
                    old: String::new(),
                    new,
                })
                .collect();
            report.abc.push(AbcMetaDiff {
                location: location.to_string(),
                change: AbcMetaChange::Added { details },
            });
            report.summary.added += 1;
        }
        (Some(old_c), None) => {
            let info = inspect_abc_container(old_c.tag);
            let mut fields = info.header_fields();
            if let Some(abc) = &info.abc {
                abc.insert_into(&mut fields);
            }
            let details = fields
                .into_iter()
                .map(|(field, old)| FieldChange {
                    field,
                    old,
                    new: String::new(),
                })
                .collect();
            report.abc.push(AbcMetaDiff {
                location: location.to_string(),
                change: AbcMetaChange::Removed { details },
            });
            report.summary.removed += 1;
        }
        (None, None) => {}
    }
}

fn collect_abc_containers(swf: &Swf) -> BTreeMap<(String, usize), AbcContainer<'_>> {
    let mut out = BTreeMap::new();
    let mut ordinals: BTreeMap<String, usize> = BTreeMap::new();
    swf.walk(|path, tag| {
        if tag.code != code::DO_ABC && tag.code != code::DO_ABC2 {
            return;
        }
        let name = if tag.code == code::DO_ABC2 {
            tag_abc(tag).and_then(|(_, n)| n).unwrap_or_default()
        } else {
            String::new()
        };
        let ord = ordinals.entry(name.clone()).or_insert(0);
        let key = (name, *ord);
        *ord += 1;
        out.insert(
            key,
            AbcContainer {
                path: path.to_vec(),
                tag,
            },
        );
    });
    out
}

fn format_abc_location(key: &(String, usize), path: Option<&[usize]>) -> String {
    if !key.0.is_empty() {
        if key.1 == 0 {
            key.0.clone()
        } else {
            format!("{} #{}", key.0, key.1 + 1)
        }
    } else if let Some(path) = path {
        abc_path_label(path)
    } else {
        format!("abc #{}", key.1 + 1)
    }
}

fn abc_path_label(path: &[usize]) -> String {
    format!(
        "[{}]",
        path.iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join("/")
    )
}

struct AbcContainerInfo {
    tag_kind: &'static str,
    flags: Option<String>,
    name: Option<String>,
    name_raw_sha256: Option<String>,
    abc: Option<AbcPayloadInfo>,
}

struct AbcPayloadInfo {
    version: String,
    entry_point: String,
    lossy_strings: Option<String>,
}

impl AbcContainerInfo {
    fn header_fields(&self) -> BTreeMap<String, String> {
        let mut map = BTreeMap::new();
        map.insert("tag_kind".to_string(), self.tag_kind.to_string());
        if let Some(flags) = &self.flags {
            map.insert("flags".to_string(), flags.clone());
        }
        if let Some(name) = &self.name {
            map.insert("name".to_string(), name.clone());
        }
        if let Some(raw) = &self.name_raw_sha256 {
            map.insert("name_raw_sha256".to_string(), raw.clone());
        }
        map
    }
}

impl AbcPayloadInfo {
    fn insert_into(&self, map: &mut BTreeMap<String, String>) {
        map.insert("version".to_string(), self.version.clone());
        map.insert("entry_point".to_string(), self.entry_point.clone());
        if let Some(lossy) = &self.lossy_strings {
            map.insert("lossy_strings".to_string(), lossy.clone());
        }
    }
}

fn inspect_abc_container(tag: &Tag) -> AbcContainerInfo {
    let tag_kind = if tag.code == code::DO_ABC2 {
        "DoABC2"
    } else {
        "DoABC"
    };
    let flags = if tag.code == code::DO_ABC2 {
        Reader::new(&tag.body).u32().ok().map(format_abc_flags)
    } else {
        None
    };

    let (name, name_raw_sha256, raw_abc) = match tag.code {
        code::DO_ABC => (None, None, Some(&tag.body[..])),
        code::DO_ABC2 => {
            if let Some((start, len)) = tag_name_range(tag) {
                let raw_name = &tag.body[start..start + len];
                let (decoded, raw_hash) = match std::str::from_utf8(raw_name) {
                    Ok(s) => (s.to_owned(), None),
                    Err(_) => (
                        String::from_utf8_lossy(raw_name).into_owned(),
                        Some(sha256_hex(raw_name)),
                    ),
                };
                (Some(decoded), raw_hash, Some(&tag.body[start + len + 1..]))
            } else {
                let fallback_name = tag_abc(tag).and_then(|(_, n)| n);
                (fallback_name, None, None)
            }
        }
        _ => (None, None, None),
    };

    let abc = raw_abc.and_then(|bytes| {
        let (res, notes) = Abc::parse_with_notes(bytes);
        let parsed = res.ok()?;
        Some(AbcPayloadInfo {
            version: format!("{}.{}", parsed.major, parsed.minor),
            entry_point: entry_point_label(&parsed),
            lossy_strings: lossy_strings_digest(bytes, &notes),
        })
    });

    AbcContainerInfo {
        tag_kind,
        flags,
        name,
        name_raw_sha256,
        abc,
    }
}

fn format_abc_flags(flags: u32) -> String {
    if flags == 0 {
        "none".to_string()
    } else if flags == 1 {
        "LazyInitialize".to_string()
    } else if flags & 1 != 0 {
        format!("LazyInitialize | 0x{:08x}", flags & !1)
    } else {
        format!("0x{flags:08x}")
    }
}

fn entry_point_label(abc: &Abc) -> String {
    let Some(script) = abc.scripts.last() else {
        return "<none>".to_string();
    };
    if script.traits.is_empty() {
        let init_name = abc
            .methods
            .get(script.init)
            .and_then(|m| abc.constants.string(m.name))
            .filter(|s| !s.is_empty())
            .unwrap_or("<script_init>");
        return format!("init {init_name}");
    }
    script
        .traits
        .iter()
        .map(|t| format!("{} {}", t.kind_name(), abc.multiname_pcode(t.name)))
        .collect::<Vec<_>>()
        .join(", ")
}

fn lossy_strings_digest(abc_bytes: &[u8], notes: &ParseNotes) -> Option<String> {
    if notes.lossy_strings.is_empty() {
        return None;
    }
    let mut hasher = Sha256::new();
    for &(pool_idx, offset, len) in &notes.lossy_strings {
        hasher.update((pool_idx as u64).to_le_bytes());
        let raw = abc_bytes.get(offset..offset + len).unwrap_or(&[]);
        hasher.update((raw.len() as u64).to_le_bytes());
        hasher.update(raw);
    }
    Some(format!(
        "{} (sha256 {})",
        notes.lossy_strings.len(),
        digest_hex(hasher.finalize().into())
    ))
}

fn diff_field_maps(
    old: &BTreeMap<String, String>,
    new: &BTreeMap<String, String>,
) -> Vec<FieldChange> {
    let keys: BTreeSet<&String> = old.keys().chain(new.keys()).collect();
    keys.into_iter()
        .filter_map(|field| {
            let old_val = old.get(field).cloned().unwrap_or_default();
            let new_val = new.get(field).cloned().unwrap_or_default();
            (old_val != new_val).then(|| FieldChange {
                field: field.clone(),
                old: old_val,
                new: new_val,
            })
        })
        .collect()
}

fn hex_bytes(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn sha256_hex(bytes: &[u8]) -> String {
    digest_hex(Sha256::digest(bytes).into())
}

fn digest_hex(digest: [u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut buf = [0u8; 64];
    for (i, &b) in digest.iter().enumerate() {
        buf[i * 2] = HEX[(b >> 4) as usize];
        buf[i * 2 + 1] = HEX[(b & 0x0f) as usize];
    }
    String::from_utf8(buf.to_vec()).unwrap()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abc::{Abc, Class, Constants, Instance, MethodBody, MethodInfo, Multiname, Namespace, Script, Trait, TraitData};
    use crate::diff::{diff_swfs, write_unified, DiffKind};
    use crate::types::Rect;
    use crate::{Compression, SaveOptions};

    fn make_swf(tags: Vec<Tag>) -> Swf {
        let mut all = tags;
        all.push(Tag::new(code::SHOW_FRAME, vec![]));
        all.push(Tag::new(code::END, vec![]));
        let swf = Swf::new(
            10,
            Rect {
                x_min: 0,
                x_max: 16000,
                y_min: 0,
                y_max: 12000,
            },
            24.0,
            1,
            all,
        );
        let bytes = swf
            .save(&SaveOptions {
                compression: Compression::None,
                encrypt: false,
            })
            .unwrap();
        Swf::parse(&bytes).unwrap()
    }

    fn binary(id: u16, data: &[u8]) -> Tag {
        let mut body = id.to_le_bytes().to_vec();
        body.extend([0; 4]);
        body.extend_from_slice(data);
        Tag::new(code::DEFINE_BINARY_DATA, body)
    }

    fn symbol_class(entries: &[(u16, &str)]) -> Tag {
        let mut body = (entries.len() as u16).to_le_bytes().to_vec();
        for &(id, name) in entries {
            body.extend(id.to_le_bytes());
            body.extend_from_slice(name.as_bytes());
            body.push(0);
        }
        Tag::new(code::SYMBOL_CLASS, body)
    }

    fn export_assets(entries: &[(u16, &str)]) -> Tag {
        let mut body = (entries.len() as u16).to_le_bytes().to_vec();
        for &(id, name) in entries {
            body.extend(id.to_le_bytes());
            body.extend_from_slice(name.as_bytes());
            body.push(0);
        }
        Tag::new(code::EXPORT_ASSETS, body)
    }

    fn do_abc(abc: &[u8]) -> Tag {
        Tag::new(code::DO_ABC, abc.to_vec())
    }

    fn do_abc2(flags: u32, name: &str, abc: &[u8]) -> Tag {
        let mut body = flags.to_le_bytes().to_vec();
        body.extend_from_slice(name.as_bytes());
        body.push(0);
        body.extend_from_slice(abc);
        Tag::new(code::DO_ABC2, body)
    }

    fn simple_abc(class_name: &str) -> Vec<u8> {
        let mut abc = Abc {
            minor: 16,
            major: 46,
            constants: Constants {
                strings: vec![String::new(), class_name.to_string(), String::new()],
                namespaces: vec![
                    Namespace { kind: 0, name: 0 },
                    Namespace { kind: 0x16, name: 2 },
                ],
                ns_sets: vec![vec![]],
                multinames: vec![
                    Multiname::QName { attr: false, ns: 1, name: 1 },
                    Multiname::QName { attr: false, ns: 1, name: 1 },
                ],
                ..Default::default()
            },
            methods: vec![
                MethodInfo {
                    param_types: vec![],
                    return_type: 0,
                    name: 0,
                    flags: 0,
                    optional: vec![],
                    param_names: vec![],
                },
                MethodInfo {
                    param_types: vec![],
                    return_type: 0,
                    name: 0,
                    flags: 0,
                    optional: vec![],
                    param_names: vec![],
                },
                MethodInfo {
                    param_types: vec![],
                    return_type: 0,
                    name: 0,
                    flags: 0,
                    optional: vec![],
                    param_names: vec![],
                },
            ],
            metadata: vec![],
            instances: vec![Instance {
                name: 1,
                super_name: 0,
                flags: 0,
                protected_ns: 0,
                interfaces: vec![],
                iinit: 0,
                traits: vec![],
            }],
            classes: vec![Class {
                cinit: 1,
                traits: vec![],
            }],
            scripts: vec![Script {
                init: 2,
                traits: vec![Trait {
                    name: 1,
                    attrs: 0,
                    data: TraitData::Class { slot_id: 1, class: 0 },
                    metadata: vec![],
                }],
            }],
            bodies: vec![
                MethodBody {
                    method: 0,
                    max_stack: 1,
                    max_regs: 1,
                    init_scope_depth: 0,
                    max_scope_depth: 1,
                    code: vec![0x47],
                    exceptions: vec![],
                    traits: vec![],
                },
                MethodBody {
                    method: 1,
                    max_stack: 1,
                    max_regs: 1,
                    init_scope_depth: 0,
                    max_scope_depth: 1,
                    code: vec![0x47],
                    exceptions: vec![],
                    traits: vec![],
                },
                MethodBody {
                    method: 2,
                    max_stack: 1,
                    max_regs: 1,
                    init_scope_depth: 0,
                    max_scope_depth: 1,
                    code: vec![0x47],
                    exceptions: vec![],
                    traits: vec![],
                },
            ],
            body_of: vec![Some(0), Some(1), Some(2)],
        };
        let _ = &mut abc;
        abc.to_bytes()
    }

    #[test]
    fn swf_meta_diffs_control_and_metadata_tags() {
        let old = make_swf(vec![
            Tag::new(code::FILE_ATTRIBUTES, 0x08u32.to_le_bytes().to_vec()),
            Tag::new(code::SCRIPT_LIMITS, [100, 0, 15, 0].to_vec()),
            Tag::new(code::METADATA, b"<rdf>a\r\nb</rdf>\0".to_vec()),
            Tag::new(code::SET_BACKGROUND_COLOR, vec![0x11, 0x22, 0x33]),
        ]);
        let new = make_swf(vec![
            Tag::new(code::FILE_ATTRIBUTES, 0x09u32.to_le_bytes().to_vec()),
            Tag::new(code::SCRIPT_LIMITS, [200, 0, 15, 0].to_vec()),
            Tag::new(code::METADATA, b"<rdf>a\nb</rdf>\0".to_vec()),
            Tag::new(code::SET_BACKGROUND_COLOR, vec![0x44, 0x55, 0x66]),
        ]);
        let opts = DiffOptions {
            kinds: [DiffKind::Swf].into(),
            ..Default::default()
        };
        let report = diff_swfs(&old, &new, &opts).unwrap();
        assert_eq!(report.swf.len(), 3, "{report:#?}");
        assert!(report.swf.iter().any(|f| f.field == "file_attributes.use_network" && f.old == "false" && f.new == "true"));
        assert!(report.swf.iter().any(|f| f.field == "script_limits.max_recursion_depth" && f.old == "100" && f.new == "200"));
        assert!(report.swf.iter().any(|f| f.field == "background_color" && f.old == "#112233" && f.new == "#445566"));
        // Normalized CRLF -> LF in Metadata means no metadata diff.
        assert!(!report.swf.iter().any(|f| f.field == "metadata"));
        assert_eq!(report.summary.modified, 3);

        let mut text = Vec::new();
        write_unified(&report, &mut text).unwrap();
        let text = String::from_utf8(text).unwrap();
        assert!(text.contains("[swf]"), "{text}");
    }

    #[test]
    fn bindings_diff_suppresses_cosmetic_id_shift_and_tracks_docclass() {
        let old = make_swf(vec![
            binary(7, b"same"),
            symbol_class(&[(0, "OldMain"), (7, "assets.Item")]),
            export_assets(&[(7, "item_export")]),
        ]);
        let new = make_swf(vec![
            binary(8, b"same"),
            symbol_class(&[(0, "NewMain"), (8, "assets.Item")]),
            export_assets(&[(8, "item_export")]),
        ]);
        let opts = DiffOptions {
            kinds: [DiffKind::Bindings].into(),
            ..Default::default()
        };
        let report = diff_swfs(&old, &new, &opts).unwrap();
        assert_eq!(report.bindings.len(), 2, "{report:#?}");
        assert!(report.bindings.iter().any(|b| b.kind == BindingKind::DocumentClass && b.name == "OldMain" && matches!(b.change, BindingChange::Removed { .. })));
        assert!(report.bindings.iter().any(|b| b.kind == BindingKind::DocumentClass && b.name == "NewMain" && matches!(b.change, BindingChange::Added { .. })));
        assert_eq!((report.summary.added, report.summary.removed, report.summary.modified), (1, 1, 0));

        // With show_cosmetic, the 7 -> 8 shift surfaces on both SymbolClass and ExportAsset.
        let shown = diff_swfs(
            &old,
            &new,
            &DiffOptions {
                kinds: [DiffKind::Bindings].into(),
                show_cosmetic: true,
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(shown.bindings.len(), 4, "{shown:#?}");
        assert_eq!(shown.summary.modified, 2);
    }

    #[test]
    fn abc_meta_detects_flags_entry_point_and_lossy_strings() {
        let mut abc1 = simple_abc("MainA");
        let mut abc2 = simple_abc("MainB");
        // Both valid, different flags and entry point.
        let old = make_swf(vec![do_abc2(1, "frame1", &abc1)]);
        let new = make_swf(vec![do_abc2(0, "frame1", &abc2)]);
        let opts = DiffOptions {
            kinds: [DiffKind::Abc].into(),
            ..Default::default()
        };
        let report = diff_swfs(&old, &new, &opts).unwrap();
        assert_eq!(report.abc.len(), 1, "{report:#?}");
        let AbcMetaChange::Modified { details } = &report.abc[0].change else {
            panic!("{report:#?}");
        };
        assert!(details.iter().any(|d| d.field == "flags" && d.old == "LazyInitialize" && d.new == "none"));
        assert!(details.iter().any(|d| d.field == "entry_point" && d.old.contains("MainA") && d.new.contains("MainB")));

        // Corrupt ABCs with identical container headers produce zero [abc] diffs and no incomplete error.
        let broken1 = make_swf(vec![do_abc2(1, "broken", b"\xde\xad\xbe\xef")]);
        let broken2 = make_swf(vec![do_abc2(1, "broken", b"\x00\x01\x02\x03")]);
        let report = diff_swfs(&broken1, &broken2, &opts).unwrap();
        assert!(report.abc.is_empty(), "{report:#?}");
        assert!(report.incomplete.is_empty(), "{report:#?}");

        // Invalid-UTF-8 string bytes that decode to the same lossy string still differ via raw hash.
        abc1.clear();
        abc2.clear();
        let make_lossy = |bad: [u8; 2]| -> Vec<u8> {
            let mut d = Vec::new();
            d.extend_from_slice(&16u16.to_le_bytes());
            d.extend_from_slice(&46u16.to_le_bytes());
            d.extend_from_slice(&[1, 1, 1]); // ints, uints, doubles
            d.extend_from_slice(&[2, 2]); // strings count 2, len 2
            d.extend_from_slice(&bad);
            d.extend_from_slice(&[1, 1, 1, 0, 0, 0, 0, 0]); // ns, nsset, mn, method, meta, inst, script, body
            d
        };
        let l1 = make_swf(vec![do_abc2(1, "lossy", &make_lossy([0xff, 0xfe]))]);
        let l2 = make_swf(vec![do_abc2(1, "lossy", &make_lossy([0x80, 0x81]))]);
        let report = diff_swfs(&l1, &l2, &opts).unwrap();
        assert_eq!(report.abc.len(), 1, "{report:#?}");
        let AbcMetaChange::Modified { details } = &report.abc[0].change else {
            panic!("{report:#?}");
        };
        assert!(details.iter().any(|d| d.field == "lossy_strings" && d.old != d.new));
    }

    #[test]
    fn check_added_assets_with_bindings() {
        let old = make_swf(vec![]);
        let new = make_swf(vec![
            binary(10, b"exported"),
            export_assets(&[(10, "assets.Exported")]),
            binary(11, b"linked"),
            symbol_class(&[(11, "assets.Linked")]),
        ]);
        let report = diff_swfs(&old, &new, &DiffOptions::default()).unwrap();
        assert_eq!(report.assets.len(), 2, "{report:#?}");
        assert_eq!(report.bindings.len(), 2, "{report:#?}");
        assert_eq!(report.summary.added, 4, "{report:#?}");
    }

    #[test]
    fn unnamed_abc_exact_raw_pairing_keeps_retained_second() {
        let first = simple_abc("Alpha");
        let second = simple_abc("Beta");
        let opts = DiffOptions {
            kinds: [DiffKind::Abc].into(),
            ..Default::default()
        };

        // Deleting the first unnamed container reports exactly that container as removed
        // at its own path; the retained second container stays paired with itself instead
        // of being re-attributed to the removed slot.
        let old = make_swf(vec![do_abc(&first), do_abc(&second)]);
        let new = make_swf(vec![do_abc(&second)]);
        let report = diff_swfs(&old, &new, &opts).unwrap();
        assert_eq!(report.abc.len(), 1, "{report:#?}");
        assert!(matches!(report.abc[0].change, AbcMetaChange::Removed { .. }), "{report:#?}");
        assert_eq!(report.abc[0].location, "[0]", "{report:#?}");
        assert_eq!(
            (report.summary.added, report.summary.removed, report.summary.modified),
            (0, 1, 0),
            "{report:#?}"
        );

        // The mirrored comparison is the insertion-at-front case: the retained second
        // still pairs with itself and the new first is added at its own path.
        let mirrored = diff_swfs(&new, &old, &opts).unwrap();
        assert_eq!(mirrored.abc.len(), 1, "{mirrored:#?}");
        assert!(matches!(mirrored.abc[0].change, AbcMetaChange::Added { .. }), "{mirrored:#?}");
        assert_eq!(mirrored.abc[0].location, "[0]", "{mirrored:#?}");
        assert_eq!(
            (mirrored.summary.added, mirrored.summary.removed, mirrored.summary.modified),
            (1, 0, 0),
            "{mirrored:#?}"
        );

        // A path filter still sees only the side on which the container actually exists.
        let filtered = diff_swfs(
            &old,
            &new,
            &DiffOptions {
                kinds: [DiffKind::Abc].into(),
                filter: Some("[1]".into()),
                ..Default::default()
            },
        )
        .unwrap();
        assert!(filtered.abc.is_empty(), "{filtered:#?}");

        // Unnamed DoABC2 (empty name) containers follow the same exact-raw rule.
        let old2 = make_swf(vec![do_abc2(0, "", &first), do_abc2(0, "", &second)]);
        let new2 = make_swf(vec![do_abc2(0, "", &second)]);
        let report2 = diff_swfs(&old2, &new2, &opts).unwrap();
        assert_eq!(report2.abc.len(), 1, "{report2:#?}");
        assert!(matches!(report2.abc[0].change, AbcMetaChange::Removed { .. }), "{report2:#?}");
        assert_eq!(report2.abc[0].location, "[0]", "{report2:#?}");
    }
}
