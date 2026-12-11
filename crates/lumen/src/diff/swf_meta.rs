//! Diffing of SWF-level metadata/control tags, symbol/export bindings, and DoABC container metadata.

use std::collections::{BTreeMap, BTreeSet, VecDeque};


use crate::abc::{tag_abc, tag_name_range, Abc, ParseNotes};
use crate::io::Reader;
use crate::tags::{code, Tag};
use crate::types::Rgba;
use crate::Swf;

use super::index::{CanonicalId, IdMap, Side};
use super::util::{diff_field_maps, finalize_hex, hash_hex, hex_bytes, matches_filter};
use super::{
    AbcMetaChange, AbcMetaDiff, BindingChange, BindingDiff, BindingKind,
    DiffOptions, DiffReport, FieldChange,
};

pub(super) fn diff_swf_meta(
    old: &Swf,
    new: &Swf,
    _opts: &DiffOptions,
    report: &mut DiffReport,
) {
    let old = collect_swf_meta_fields(old);
    let new = collect_swf_meta_fields(new);
    let mut changes = diff_field_maps(&old, &new);
    // An RDF metadata tag carries a whole XML document, so the raw field is one enormous string
    // that hides which value actually moved. When both sides hold the same element tree, one
    // field per changed leaf replaces it; anything else keeps the raw field, so a structural
    // difference can never disappear.
    if let Some(leaves) = expand_rdf_metadata(&old, &new) {
        changes.retain(|change| !is_metadata_field(&change.field));
        changes.extend(leaves);
    }
    // One `FieldChange` per changed field; mirror that in the summary.
    report.summary.modified += changes.len();
    report.swf.extend(changes);
}

/// Whether a field key belongs to the `metadata` tag family (`metadata`, `metadata #2`, ...).
fn is_metadata_field(key: &str) -> bool {
    key == "metadata" || key.starts_with("metadata #")
}

/// One `metadata.<leaf>` field per changed leaf of the two RDF documents, or `None` when they
/// cannot be compared leaf by leaf.
///
/// XMP metadata is a whole XML document inside one tag, so a raw comparison is a single
/// 700-character value that hides which date or generator actually moved. Comparing the same
/// element tree leaf by leaf keeps the interesting value on its own line. Any structural
/// difference — a different tree, changed attributes, text mixed into an inner element —
/// returns `None` and the raw field stays, exactly as before.
fn expand_rdf_metadata(old: &BTreeMap<String, String>, new: &BTreeMap<String, String>) -> Option<Vec<FieldChange>> {
    let (key, old_xml) = old.iter().find(|(key, value)| is_metadata_field(key) && value.contains("<rdf:RDF"))?;
    let new_xml = new.get(key)?;
    if !new_xml.contains("<rdf:RDF") {
        return None;
    }
    let old = RdfDocument::parse(old_xml)?;
    let new = RdfDocument::parse(new_xml)?;
    if old.shape != new.shape {
        return None;
    }
    let leaves: Vec<FieldChange> = old
        .leaves
        .iter()
        .filter_map(|(label, old_text)| {
            let new_text = new.leaves.get(label)?;
            (old_text != new_text).then(|| FieldChange {
                field: format!("{key}.{label}"),
                old: old_text.clone(),
                new: new_text.clone(),
            })
        })
        .collect();
    // An empty expansion would drop a difference the raw text still shows (indentation, say):
    // keep the raw field instead of reporting nothing at all.
    (!leaves.is_empty()).then_some(leaves)
}

/// One side's RDF metadata reduced to what a diff can address: the text of every leaf element
/// keyed by its label, and the element tree both sides must share for the comparison to mean
/// anything.
struct RdfDocument {
    leaves: BTreeMap<String, String>,
    shape: Vec<String>,
}

/// One element still open while parsing.
struct RdfElement {
    name: String,
    path: String,
    text: String,
    children: usize,
}

impl RdfDocument {
    /// Parses the XML a metadata tag holds: elements, attributes, text, comments, and the XML
    /// declaration.
    ///
    /// `None` for anything the leaf comparison cannot describe faithfully — unbalanced or
    /// misnested tags, several roots, text outside the root, text mixed into an element that
    /// also has children. The caller then keeps the raw field, so nothing is hidden.
    fn parse(xml: &str) -> Option<Self> {
        let mut shape: Vec<String> = Vec::new();
        let mut open: Vec<RdfElement> = Vec::new();
        let mut leaves: Vec<(String, String, String)> = Vec::new();
        let mut roots = 0usize;
        let mut rest = xml;
        loop {
            let next = match rest.find('<') {
                Some(at) => {
                    push_text(&mut open, &rest[..at])?;
                    &rest[at..]
                }
                None => {
                    push_text(&mut open, rest)?;
                    break;
                }
            };
            if let Some(after) = next.strip_prefix("</") {
                let name = element_name(after[..after.find('>')?].trim())?;
                let element = open.pop()?;
                if element.name != name {
                    return None;
                }
                if element.children == 0 {
                    leaves.push((element.path, element.name, element.text.trim().to_owned()));
                } else if !element.text.trim().is_empty() {
                    return None;
                }
                rest = &after[after.find('>')? + 1..];
            } else if let Some(after) = next.strip_prefix("<!--") {
                rest = &after[after.find("-->")? + 3..];
            } else if let Some(after) = next.strip_prefix("<?") {
                rest = &after[after.find("?>")? + 2..];
            } else if next.starts_with("<!") {
                rest = &next[next.find('>')? + 1..];
            } else {
                let body = &next[1..];
                let end = tag_end(body)?;
                let tag = body[..end].trim();
                let self_closing = tag.ends_with('/');
                let (name, attrs) = split_tag(tag.strip_suffix('/').unwrap_or(tag).trim())?;
                let name = element_name(name)?;
                shape.push(format!("{}|{name}|{attrs}", open.len()));
                if open.is_empty() {
                    roots += 1;
                    if roots > 1 {
                        return None;
                    }
                }
                let path = open.last().map_or_else(|| name.clone(), |parent| format!("{}/{}", parent.path, name));
                if let Some(parent) = open.last_mut() {
                    parent.children += 1;
                }
                if self_closing {
                    leaves.push((path, name, String::new()));
                } else {
                    open.push(RdfElement { name, path, text: String::new(), children: 0 });
                }
                rest = &body[end + 1..];
            }
        }
        if !open.is_empty() || roots != 1 {
            return None;
        }
        // A leaf name that repeats needs its path to stay addressable; a unique one is short
        // enough to be the field name on its own.
        let mut counts: BTreeMap<String, usize> = BTreeMap::new();
        for (_, name, _) in &leaves {
            *counts.entry(name.clone()).or_insert(0) += 1;
        }
        let leaves = leaves
            .into_iter()
            .map(|(path, name, text)| {
                let label = if counts.get(&name) == Some(&1) { name } else { path };
                (label, text)
            })
            .collect();
        Some(Self { leaves, shape })
    }
}

/// Appends element text, refusing non-blank text outside any element.
fn push_text(open: &mut [RdfElement], text: &str) -> Option<()> {
    match open.last_mut() {
        Some(element) => {
            element.text.push_str(text);
            Some(())
        }
        None if text.trim().is_empty() => Some(()),
        None => None,
    }
}

/// The element name a field label uses: the qualified name with at most one namespace prefix,
/// so `dc:date` stays `dc:date` while a doubly qualified name collapses to its last two
/// segments. `None` for anything that is not a bare name.
fn element_name(raw: &str) -> Option<String> {
    let name = raw.trim();
    if name.is_empty() || name.contains(char::is_whitespace) {
        return None;
    }
    let segments: Vec<&str> = name.split(':').collect();
    let keep = segments.len().min(2);
    Some(segments[segments.len() - keep..].join(":"))
}

/// The name and the attribute text of a start tag, split at the first whitespace.
fn split_tag(tag: &str) -> Option<(&str, &str)> {
    let name = tag.split_whitespace().next()?;
    Some((name, tag[name.len()..].trim()))
}

/// The index of the `>` closing a tag, skipping angle brackets inside quoted attribute values.
fn tag_end(text: &str) -> Option<usize> {
    let mut quote: Option<char> = None;
    for (at, c) in text.char_indices() {
        match (quote, c) {
            (None, '"' | '\'') => quote = Some(c),
            (Some(open), c) if c == open => quote = None,
            (None, '>') => return Some(at),
            _ => {}
        }
    }
    None
}

/// One side's SWF metadata control tags, flattened into string fields.
///
/// The tags are independent records, so a repeated tag of the same code is distinguished by
/// a `base #N` prefix and an unparsable body becomes a `<truncated:hex>` placeholder instead
/// of silently disappearing. Keeping that policy in one place is what lets each tag parser
/// below stay a plain read-and-record function.
struct TagFields {
    fields: BTreeMap<String, String>,
    counts: BTreeMap<&'static str, usize>,
}

impl TagFields {
    fn new() -> Self {
        Self { fields: BTreeMap::new(), counts: BTreeMap::new() }
    }

    fn next_prefix(&mut self, base: &'static str) -> String {
        let seen = self.counts.entry(base).or_insert(0);
        *seen += 1;
        if *seen == 1 { base.to_string() } else { format!("{base} #{seen}") }
    }

    fn set(&mut self, key: impl Into<String>, value: impl Into<String>) {
        self.fields.insert(key.into(), value.into());
    }

    fn set_truncated(&mut self, key: impl Into<String>, body: &[u8]) {
        self.set(key, format!("<truncated:{}>", hex_bytes(body)));
    }
}

fn collect_swf_meta_fields(swf: &Swf) -> BTreeMap<String, String> {
    let mut out = TagFields::new();
    for tag in &swf.timeline.tags {
        let mut r = Reader::new(&tag.body);
        match tag.code {
            code::FILE_ATTRIBUTES => parse_file_attributes(&mut out, &mut r, tag),
            code::SCRIPT_LIMITS => parse_script_limits(&mut out, &mut r, tag),
            code::METADATA => parse_metadata(&mut out, &mut r),
            code::SET_BACKGROUND_COLOR => parse_background_color(&mut out, &mut r, tag),
            code::PROTECT => parse_protect(&mut out, &mut r),
            code::ENABLE_DEBUGGER => parse_enable_debugger(&mut out, &mut r),
            code::ENABLE_DEBUGGER2 => parse_enable_debugger2(&mut out, &mut r, tag),
            code::ENABLE_TELEMETRY => parse_enable_telemetry(&mut out, &mut r, tag),
            code::PRODUCT_INFO => parse_product_info(&mut out, &mut r, tag),
            code::DEBUG_ID => parse_debug_id(&mut out, tag),
            code::IMPORT_ASSETS | code::IMPORT_ASSETS2 => parse_import_assets(&mut out, &mut r, tag),
            code::DEFINE_SCENE_AND_FRAME_LABEL_DATA => parse_scene_and_frame_labels(&mut out, &mut r, tag),
            _ => {}
        }
    }
    out.fields
}

fn parse_file_attributes(out: &mut TagFields, r: &mut Reader, tag: &Tag) {
    let prefix = out.next_prefix("file_attributes");
    let Ok(flags) = r.u32() else {
        out.set_truncated(prefix, &tag.body);
        return;
    };
    out.set(format!("{prefix}.use_direct_blit"), (flags & 0x40 != 0).to_string());
    out.set(format!("{prefix}.use_gpu"), (flags & 0x20 != 0).to_string());
    out.set(format!("{prefix}.has_metadata"), (flags & 0x10 != 0).to_string());
    out.set(format!("{prefix}.actionscript3"), (flags & 0x08 != 0).to_string());
    out.set(format!("{prefix}.no_cross_domain_cache"), (flags & 0x04 != 0).to_string());
    out.set(format!("{prefix}.use_network"), (flags & 0x01 != 0).to_string());
    if flags & 0x02 != 0 {
        out.set(format!("{prefix}.swf_relative_urls"), "true");
    }
    let extra = flags & !0x7f;
    if extra != 0 {
        out.set(format!("{prefix}.extra_flags"), format!("0x{extra:08x}"));
    }
}

fn parse_script_limits(out: &mut TagFields, r: &mut Reader, tag: &Tag) {
    let prefix = out.next_prefix("script_limits");
    match (r.u16(), r.u16()) {
        (Ok(max_recursion_depth), Ok(script_timeout_seconds)) => {
            out.set(format!("{prefix}.max_recursion_depth"), max_recursion_depth.to_string());
            out.set(format!("{prefix}.script_timeout_seconds"), script_timeout_seconds.to_string());
        }
        _ => out.set_truncated(prefix, &tag.body),
    }
}

/// RDF metadata is compared with CRLF folded to LF: the line ending is a writer artifact, not
/// document content.
fn parse_metadata(out: &mut TagFields, r: &mut Reader) {
    let key = out.next_prefix("metadata");
    let xml = r.string().unwrap_or_default().replace("\r\n", "\n");
    out.set(key, xml);
}

fn parse_background_color(out: &mut TagFields, r: &mut Reader, tag: &Tag) {
    let key = out.next_prefix("background_color");
    match Rgba::read_rgb(r) {
        Ok(color) => out.set(key, color.hex()),
        Err(_) => out.set_truncated(key, &tag.body),
    }
}

fn parse_protect(out: &mut TagFields, r: &mut Reader) {
    let key = out.next_prefix("protect");
    let value = if r.is_empty() {
        "present".to_string()
    } else {
        let hash = r.string().unwrap_or_default();
        if hash.is_empty() { "present".to_string() } else { format!("protected ({hash})") }
    };
    out.set(key, value);
}

fn parse_enable_debugger(out: &mut TagFields, r: &mut Reader) {
    let key = out.next_prefix("enable_debugger");
    let value = if r.is_empty() {
        "enabled".to_string()
    } else {
        let hash = r.string().unwrap_or_default();
        if hash.is_empty() { "enabled".to_string() } else { format!("enabled ({hash})") }
    };
    out.set(key, value);
}

fn parse_enable_debugger2(out: &mut TagFields, r: &mut Reader, tag: &Tag) {
    let key = out.next_prefix("enable_debugger2");
    let value = if r.skip(2).is_ok() {
        let hash = r.string().unwrap_or_default();
        if hash.is_empty() { "enabled".to_string() } else { format!("enabled ({hash})") }
    } else {
        format!("<truncated:{}>", hex_bytes(&tag.body))
    };
    out.set(key, value);
}

/// Telemetry carries an optional 32-byte digest after a two-byte header; a shorter tail is
/// reported as truncated rather than as a shortened digest.
fn parse_enable_telemetry(out: &mut TagFields, r: &mut Reader, tag: &Tag) {
    let key = out.next_prefix("enable_telemetry");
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
    out.set(key, value);
}

fn parse_product_info(out: &mut TagFields, r: &mut Reader, tag: &Tag) {
    let prefix = out.next_prefix("product_info");
    let parse = |r: &mut Reader| -> crate::Result<(u32, u32, u8, u8, u64, u64)> {
        let product_id = r.u32()?;
        let edition = r.u32()?;
        let major = r.u8()?;
        let minor = r.u8()?;
        let build = u64::from(r.u32()?) | (u64::from(r.u32()?) << 32);
        let date = u64::from(r.u32()?) | (u64::from(r.u32()?) << 32);
        Ok((product_id, edition, major, minor, build, date))
    };
    match parse(r) {
        Ok((product_id, edition, major, minor, build, date)) => {
            out.set(format!("{prefix}.product_id"), product_id.to_string());
            out.set(format!("{prefix}.edition"), edition.to_string());
            out.set(format!("{prefix}.version"), format!("{major}.{minor}"));
            out.set(format!("{prefix}.build"), build.to_string());
            out.set(format!("{prefix}.compile_date"), compile_date(date));
        }
        Err(_) => out.set_truncated(prefix, &tag.body),
    }
}

/// The largest epoch-millisecond compile stamp rendered as a date: 2100-01-01T00:00:00Z.
/// Anything later keeps the bare number rather than inventing a date for it.
const COMPILE_DATE_MAX_MS: u64 = 4_102_444_800_000;

/// `ms (iso_utc)` for a plausible epoch-millisecond compile stamp, or the bare number when it
/// is outside [`COMPILE_DATE_MAX_MS`]. The stamp is written in UTC by the compiler, which is
/// exactly what the trailing `Z` claims.
fn compile_date(ms: u64) -> String {
    if ms > COMPILE_DATE_MAX_MS {
        return ms.to_string();
    }
    let seconds = (ms / 1000) as i64;
    let (year, month, day) = civil_from_days(seconds / 86_400);
    let second_of_day = seconds % 86_400;
    format!(
        "{ms} ({year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}Z)",
        second_of_day / 3600,
        (second_of_day / 60) % 60,
        second_of_day % 60
    )
}

/// `(year, month, day)` of a day count since 1970-01-01, by Howard Hinnant's `civil_from_days`.
///
/// Pure integer arithmetic: the era shift keeps every intermediate non-negative, so the 400-year
/// leap rule is evaluated exactly without a calendar crate.
fn civil_from_days(days: i64) -> (i64, u32, u32) {
    let shifted = days + 719_468;
    let era = if shifted >= 0 { shifted } else { shifted - 146_096 } / 146_097;
    let day_of_era = shifted - era * 146_097;
    let year_of_era = (day_of_era - day_of_era / 1_460 + day_of_era / 36_524 - day_of_era / 146_096) / 365;
    let year = year_of_era + era * 400;
    let day_of_year = day_of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
    // March is month 0 in this formulation; `month_index` 0..=11 comes back out as 3..=12, 1..=2.
    let month_index = (5 * day_of_year + 2) / 153;
    let day = day_of_year - (153 * month_index + 2) / 5 + 1;
    let month = if month_index < 10 { month_index + 3 } else { month_index - 9 };
    let year = if month <= 2 { year + 1 } else { year };
    (year, month as u32, day as u32)
}

fn parse_debug_id(out: &mut TagFields, tag: &Tag) {
    let key = out.next_prefix("debug_id");
    out.set(key, hex_bytes(&tag.body));
}

/// Imported symbol names are reported sorted, so an edited import list diffs per name instead
/// of per position.
fn parse_import_assets(out: &mut TagFields, r: &mut Reader, tag: &Tag) {
    let prefix = out.next_prefix("import_assets");
    let parse = |r: &mut Reader| -> crate::Result<(String, Vec<String>)> {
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
    };
    match parse(r) {
        Ok((url, symbols)) => {
            out.set(format!("{prefix}.url"), url);
            out.set(format!("{prefix}.symbols"), symbols.join(", "));
        }
        Err(_) => out.set_truncated(prefix, &tag.body),
    }
}

/// Scene and frame labels are one-based for display; the tag stores zero-based offsets.
fn parse_scene_and_frame_labels(out: &mut TagFields, r: &mut Reader, tag: &Tag) {
    let prefix = out.next_prefix("scene_frame_labels");
    let parse = |r: &mut Reader| -> crate::Result<(Vec<String>, Vec<String>)> {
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
    };
    match parse(r) {
        Ok((scenes, labels)) => {
            if !scenes.is_empty() {
                out.set(format!("{prefix}.scenes"), scenes.join("; "));
            }
            if !labels.is_empty() {
                out.set(format!("{prefix}.frame_labels"), labels.join("; "));
            }
        }
        Err(_) => out.set_truncated(prefix, &tag.body),
    }
}

// ---------------------------------------------------------------------------
// Bindings (SymbolClass + ExportAssets)

/// One binding target as a side stores it, plus the asset identity the pairing resolved it to.
#[derive(Clone, Copy)]
struct BindingTarget {
    raw: u16,
    canonical: Option<CanonicalId>,
}

impl BindingTarget {
    fn side(ids: Vec<u16>, side: Side, id_map: &IdMap) -> Vec<Self> {
        ids.into_iter()
            .map(|raw| Self { raw, canonical: id_map.get(side, raw) })
            .collect()
    }

    fn label(self) -> String {
        format!("id:{}", self.raw)
    }
}

/// Records one binding change and keeps the summary counter in step with it, so no branch can
/// push a diff without counting it.
fn record_binding(report: &mut DiffReport, kind: BindingKind, name: &str, change: BindingChange) {
    match change {
        BindingChange::Added { .. } => report.summary.added += 1,
        BindingChange::Removed { .. } => report.summary.removed += 1,
        BindingChange::Modified { .. } => report.summary.modified += 1,
    }
    report.bindings.push(BindingDiff { kind, name: name.to_string(), change });
}

/// The document class is a single root binding: it is either present or absent, and an empty
/// id list on both sides is not a change.
fn diff_document_class(
    report: &mut DiffReport,
    kind: BindingKind,
    name: &str,
    old_empty: bool,
    new_empty: bool,
) {
    match (old_empty, new_empty) {
        (false, false) | (true, true) => {}
        (true, false) => record_binding(report, kind, name, BindingChange::Added { target: "root".into() }),
        (false, true) => record_binding(report, kind, name, BindingChange::Removed { target: "root".into() }),
    }
}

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
            diff_document_class(report, kind, &name, old_ids.is_empty(), new_ids.is_empty());
        } else {
            diff_binding_targets(report, kind, &name, old_ids, new_ids, id_map, opts);
        }
    }
}

/// Pairs the targets of one symbol/export binding.
///
/// A target is matched first by exact raw id and then by the canonical asset identity the
/// pairing resolved: an id that moved with a renumbered asset must not read as a binding
/// edit, and the raw-id-only change is reported solely under ``show_non_semantic``. Whatever is
/// left pairs by position before one-sided additions and removals are reported.
fn diff_binding_targets(
    report: &mut DiffReport,
    kind: BindingKind,
    name: &str,
    old_ids: Vec<u16>,
    new_ids: Vec<u16>,
    id_map: &IdMap,
    opts: &DiffOptions,
) {
    let mut new_targets = VecDeque::from(BindingTarget::side(new_ids, Side::New, id_map));
    let mut old_left = Vec::new();
    for old_target in BindingTarget::side(old_ids, Side::Old, id_map) {
        let matched = new_targets
            .iter()
            .position(|new_target| {
                new_target.raw == old_target.raw && new_target.canonical == old_target.canonical
            })
            .or_else(|| {
                old_target.canonical.and_then(|canonical| {
                    new_targets.iter().position(|new_target| new_target.canonical == Some(canonical))
                })
            });
        match matched {
            Some(position) => {
                let new_target = new_targets.remove(position).expect("matched target");
                if old_target.raw != new_target.raw && opts.show_non_semantic {
                    record_binding(
                        report,
                        kind,
                        name,
                        BindingChange::Modified {
                            old_target: old_target.label(),
                            new_target: new_target.label(),
                        },
                    );
                }
            }
            None => old_left.push(old_target),
        }
    }

    let mut old_left = VecDeque::from(old_left);
    while !old_left.is_empty() && !new_targets.is_empty() {
        let old_target = old_left.pop_front().expect("checked non-empty");
        let new_target = new_targets.pop_front().expect("checked non-empty");
        record_binding(
            report,
            kind,
            name,
            BindingChange::Modified {
                old_target: old_target.label(),
                new_target: new_target.label(),
            },
        );
    }
    for old_target in old_left {
        record_binding(report, kind, name, BindingChange::Removed { target: old_target.label() });
    }
    for new_target in new_targets {
        record_binding(report, kind, name, BindingChange::Added { target: new_target.label() });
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
    fn bindings_diff_suppresses_non_semantic_id_shift_and_tracks_docclass() {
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

        // With show_non_semantic, the 7 -> 8 shift surfaces on both SymbolClass and ExportAsset.
        let shown = diff_swfs(
            &old,
            &new,
            &DiffOptions {
                kinds: [DiffKind::Bindings].into(),
                show_non_semantic: true,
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

    #[test]
    fn compile_date_is_rendered_with_an_iso_timestamp() {
        // `1718961065576` ms is 2024-06-21T09:11:05Z: the day count is 19 895 and the remaining
        // 33 065 seconds of that day are 09:11:05.
        assert_eq!(compile_date(1_718_961_065_576), "1718961065576 (2024-06-21T09:11:05Z)");
        assert_eq!(compile_date(0), "0 (1970-01-01T00:00:00Z)");
        // A stamp outside the plausible range keeps the bare number instead of a wrong date.
        assert_eq!(compile_date(u64::MAX), u64::MAX.to_string());
    }

    #[test]
    fn rdf_metadata_diffs_one_field_per_changed_leaf() {
        let doc = |date: &str, creator: &str| {
            format!(
                "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\">\n  <rdf:Description rdf:about=\"\">\n    <dc:date>{date}</dc:date>\n    <dc:creator>{creator}</dc:creator>\n  </rdf:Description>\n</rdf:RDF>\0"
            )
            .into_bytes()
        };
        let old = make_swf(vec![Tag::new(code::METADATA, doc("2024-6-21", "tool-a"))]);
        let new = make_swf(vec![Tag::new(code::METADATA, doc("2026-10-30", "tool-a"))]);
        let report = diff_swfs(
            &old,
            &new,
            &DiffOptions {
                kinds: [DiffKind::Swf].into(),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(report.swf.len(), 1, "{report:#?}");
        assert_eq!(report.swf[0].field, "metadata.dc:date", "{report:#?}");
        assert_eq!(
            (report.swf[0].old.as_str(), report.swf[0].new.as_str()),
            ("2024-6-21", "2026-10-30")
        );
    }

    #[test]
    fn rdf_metadata_keeps_the_raw_field_when_the_element_tree_differs() {
        let doc = |date: &str, extra: &str| {
            format!(
                "<rdf:RDF><rdf:Description><dc:date>{date}</dc:date>{extra}</rdf:Description></rdf:RDF>\0"
            )
            .into_bytes()
        };
        let old = make_swf(vec![Tag::new(code::METADATA, doc("2024-6-21", ""))]);
        let new = make_swf(vec![Tag::new(
            code::METADATA,
            doc("2024-6-21", "<dc:creator>tool-b</dc:creator>"),
        )]);
        let report = diff_swfs(
            &old,
            &new,
            &DiffOptions {
                kinds: [DiffKind::Swf].into(),
                ..Default::default()
            },
        )
        .unwrap();
        // One side has an element the other does not: the whole document stays the field, so the
        // added element cannot vanish from the report.
        assert_eq!(report.swf.len(), 1, "{report:#?}");
        assert_eq!(report.swf[0].field, "metadata", "{report:#?}");
        assert!(report.swf[0].new.contains("dc:creator"), "{report:#?}");
    }
}
