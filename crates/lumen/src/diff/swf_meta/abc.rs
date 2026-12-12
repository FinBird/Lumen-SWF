//! Diffing of DoABC / DoABC2 container metadata: tag kind, flags, name, and the parsed ABC
//! payload's version and entry point.
//!
//! Containers are paired by name (+ ordinal) when named, and by exact raw bytes first, then
//! original order, when unnamed — so an insertion at the front cannot shift every later
//! container onto a different partner.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::abc::{tag_abc, tag_name_range, Abc, ParseNotes};
use crate::io::Reader;
use crate::tags::{code, Tag};
use crate::Swf;

use super::super::util::{diff_field_maps, finalize_hex, hash_hex, matches_filter};
use super::super::{AbcMetaChange, AbcMetaDiff, DiffOptions, DiffReport, FieldChange};

struct AbcContainer<'a> {
    path: Vec<usize>,
    tag: &'a Tag,
}

pub(super) fn diff(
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
    name_raw_hash: Option<String>,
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
        if let Some(raw) = &self.name_raw_hash {
            map.insert("name_raw_hash".to_string(), raw.clone());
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

    let (name, name_raw_hash, raw_abc) = match tag.code {
        code::DO_ABC => (None, None, Some(&tag.body[..])),
        code::DO_ABC2 => {
            if let Some((start, len)) = tag_name_range(tag) {
                let raw_name = &tag.body[start..start + len];
                let (decoded, raw_hash) = match std::str::from_utf8(raw_name) {
                    Ok(s) => (s.to_owned(), None),
                    Err(_) => (
                        String::from_utf8_lossy(raw_name).into_owned(),
                        Some(hash_hex(raw_name)),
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
        name_raw_hash,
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
    let mut hasher = blake3::Hasher::new();
    for &(pool_idx, offset, len) in &notes.lossy_strings {
        hasher.update(&(pool_idx as u64).to_le_bytes());
        let raw = abc_bytes.get(offset..offset + len).unwrap_or(&[]);
        hasher.update(&(raw.len() as u64).to_le_bytes());
        hasher.update(raw);
    }
    Some(format!(
        "{} (blake3 {})",
        notes.lossy_strings.len(),
        finalize_hex(hasher)
    ))
}
