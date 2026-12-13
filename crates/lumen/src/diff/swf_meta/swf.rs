//! Diffing of the SWF-level control and metadata tags: file attributes, script limits,
//! metadata, background color, protection, product info, imports, and scene/frame labels.
//!
//! The tags are independent records, so a repeated tag of the same code is distinguished by
//! a `base #N` prefix and an unparsable body becomes a `<truncated:hex>` placeholder instead
//! of silently disappearing. The byte layouts come from [`crate::info::meta`]; only the
//! presentation (snake_case keys, value rendering) lives here.

use std::collections::BTreeMap;

use crate::info::meta;
use crate::io::Reader;
use crate::tags::{code, Tag};
use crate::Swf;

use super::super::{DiffOptions, DiffReport, FieldChange};
use super::super::util::{diff_field_maps, hex_bytes};
pub(super) fn diff(old: &Swf, new: &Swf, _opts: &DiffOptions, report: &mut DiffReport) {
    let old = collect_swf_meta_fields(old);
    let new = collect_swf_meta_fields(new);
    let mut changes = diff_field_maps(&old, &new);
    // An RDF metadata tag carries a whole XML document, so the raw field is one enormous string
    // that hides which value actually moved. When both sides hold the same element tree, one
    // field per changed leaf replaces that tag's raw field only; every other metadata tag keeps
    // its raw field, so a structural difference or a second tag's change can never disappear.
    if let Some((key, leaves)) = expand_rdf_metadata(&old, &new) {
        changes.retain(|change| change.field != key);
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

/// One `metadata.<leaf>` field per changed leaf of the two RDF documents, plus the field key
/// those leaves replace, or `None` when the documents cannot be compared leaf by leaf.
///
/// XMP metadata is a whole XML document inside one tag, so a raw comparison is a single
/// 700-character value that hides which date or generator actually moved. Comparing the same
/// element tree leaf by leaf keeps the interesting value on its own line. Any structural
/// difference — a different tree, changed attributes, text mixed into an inner element —
/// returns `None` and the raw field stays, exactly as before. Only the returned key is replaced
/// by the leaves; any other metadata tag keeps its raw field.
fn expand_rdf_metadata(
    old: &BTreeMap<String, String>,
    new: &BTreeMap<String, String>,
) -> Option<(String, Vec<FieldChange>)> {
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
    (!leaves.is_empty()).then(|| (key.clone(), leaves))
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
    let Ok(flags) = meta::file_attributes(r) else {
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
    match meta::script_limits(r) {
        Ok((max_recursion_depth, script_timeout_seconds)) => {
            out.set(format!("{prefix}.max_recursion_depth"), max_recursion_depth.to_string());
            out.set(format!("{prefix}.script_timeout_seconds"), script_timeout_seconds.to_string());
        }
        Err(_) => out.set_truncated(prefix, &tag.body),
    }
}

/// RDF metadata is compared with CRLF folded to LF: the line ending is a writer artifact, not
/// document content.
fn parse_metadata(out: &mut TagFields, r: &mut Reader) {
    let key = out.next_prefix("metadata");
    let xml = meta::metadata(r).unwrap_or_default().replace("\r\n", "\n");
    out.set(key, xml);
}

fn parse_background_color(out: &mut TagFields, r: &mut Reader, tag: &Tag) {
    let key = out.next_prefix("background_color");
    match meta::background_color(r) {
        Ok(color) => out.set(key, color.hex()),
        Err(_) => out.set_truncated(key, &tag.body),
    }
}

/// Shared rendering of `PROTECT` / `ENABLE_DEBUGGER` / `ENABLE_DEBUGGER2`: a tag without a
/// hash stays a plain status word, one with a hash reports it in parentheses.
fn protected_value(hash: Option<String>, present: &str) -> String {
    match hash {
        None => present.to_string(),
        Some(hash) if hash.is_empty() => present.to_string(),
        Some(hash) => format!("{present} ({hash})"),
    }
}

fn parse_protect(out: &mut TagFields, r: &mut Reader) {
    let key = out.next_prefix("protect");
    let value = match meta::protect_hash(r) {
        Ok(hash) => protected_value(hash, "present"),
        Err(_) => "present".to_string(),
    };
    out.set(key, value);
}

fn parse_enable_debugger(out: &mut TagFields, r: &mut Reader) {
    let key = out.next_prefix("enable_debugger");
    let value = match meta::protect_hash(r) {
        Ok(hash) => protected_value(hash, "enabled"),
        Err(_) => "enabled".to_string(),
    };
    out.set(key, value);
}

fn parse_enable_debugger2(out: &mut TagFields, r: &mut Reader, tag: &Tag) {
    let key = out.next_prefix("enable_debugger2");
    let value = match meta::debugger2_hash(r) {
        Ok(hash) => protected_value(hash, "enabled"),
        Err(_) => format!("<truncated:{}>", hex_bytes(&tag.body)),
    };
    out.set(key, value);
}

/// Telemetry carries an optional 32-byte digest after a two-byte header; a shorter tail is
/// reported as truncated rather than as a shortened digest.
fn parse_enable_telemetry(out: &mut TagFields, r: &mut Reader, tag: &Tag) {
    let key = out.next_prefix("enable_telemetry");
    let value = match meta::telemetry_digest(r) {
        Ok(Some(digest)) => format!("protected ({digest})"),
        Ok(None) => "enabled".to_string(),
        // A tail shorter than the digest cannot be told apart from a body cut off inside the
        // two-byte header; both keep the whole-body placeholder.
        Err(_) if r.remaining() > 0 => format!("<truncated:{}>", hex_bytes(r.rest())),
        Err(_) => format!("<truncated:{}>", hex_bytes(&tag.body)),
    };
    out.set(key, value);
}

fn parse_product_info(out: &mut TagFields, r: &mut Reader, tag: &Tag) {
    let prefix = out.next_prefix("product_info");
    match meta::product_info(r) {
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
pub(super) fn compile_date(ms: u64) -> String {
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
    out.set(key, meta::debug_id(&tag.body));
}

/// Imported symbol names are reported sorted, so an edited import list diffs per name instead
/// of per position.
fn parse_import_assets(out: &mut TagFields, r: &mut Reader, tag: &Tag) {
    let prefix = out.next_prefix("import_assets");
    match meta::import_assets(r, tag.code) {
        Ok((url, entries)) => {
            let mut symbols: Vec<String> = entries.into_iter().map(|e| e.name).collect();
            symbols.sort();
            out.set(format!("{prefix}.url"), url);
            out.set(format!("{prefix}.symbols"), symbols.join(", "));
        }
        Err(_) => out.set_truncated(prefix, &tag.body),
    }
}

/// Scene and frame labels are one-based for display; the tag stores zero-based offsets.
fn parse_scene_and_frame_labels(out: &mut TagFields, r: &mut Reader, tag: &Tag) {
    let prefix = out.next_prefix("scene_frame_labels");
    match meta::scene_and_frame_labels(r) {
        Ok((scenes, labels)) => {
            if !scenes.is_empty() {
                let names: Vec<String> = scenes.into_iter().map(|(offset, name)| format!("frame {}: {name}", u64::from(offset) + 1)).collect();
                out.set(format!("{prefix}.scenes"), names.join("; "));
            }
            if !labels.is_empty() {
                let names: Vec<String> = labels.into_iter().map(|(frame, name)| format!("frame {}: {name}", u64::from(frame) + 1)).collect();
                out.set(format!("{prefix}.frame_labels"), names.join("; "));
            }
        }
        Err(_) => out.set_truncated(prefix, &tag.body),
    }
}

#[cfg(test)]
mod tests {
    use super::compile_date;
    use crate::diff::{diff_swfs, write_json, DiffKind, DiffOptions, RenderOptions};
    use crate::tags::{code, Tag};
    use crate::types::Rect;
    use crate::{Compression, SaveOptions, Swf};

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

    fn rdf_metadata(date: &str) -> Vec<u8> {
        format!("<rdf:RDF><rdf:Description><dc:date>{date}</dc:date></rdf:Description></rdf:RDF>\0")
            .into_bytes()
    }

    #[test]
    fn only_the_expanded_metadata_tag_is_replaced_by_leaf_fields() {
        let old = make_swf(vec![
            Tag::new(code::METADATA, rdf_metadata("2024-6-21")),
            Tag::new(
                code::METADATA,
                b"<rdf:RDF><rdf:Description>broken\0".to_vec(),
            ),
            Tag::new(code::METADATA, b"plain old\0".to_vec()),
        ]);
        let new = make_swf(vec![
            Tag::new(code::METADATA, rdf_metadata("2026-10-30")),
            Tag::new(
                code::METADATA,
                b"<rdf:RDF><rdf:Description>broken too\0".to_vec(),
            ),
            Tag::new(code::METADATA, b"plain new\0".to_vec()),
        ]);
        let report = diff_swfs(
            &old,
            &new,
            &DiffOptions {
                kinds: [DiffKind::Swf].into(),
                ..Default::default()
            },
        )
        .unwrap();
        let fields: Vec<&str> = report
            .swf
            .iter()
            .map(|field| field.field.as_str())
            .collect();
        // Only the tag that actually expanded is replaced by its leaf fields.
        assert!(fields.contains(&"metadata.dc:date"), "{report:#?}");
        assert!(
            !fields.contains(&"metadata"),
            "the expanded raw field is replaced: {report:#?}"
        );
        // A second RDF tag and a non-RDF tag keep their raw fields, so their changes stay visible.
        assert!(fields.contains(&"metadata #2"), "{report:#?}");
        assert!(fields.contains(&"metadata #3"), "{report:#?}");
        assert_eq!(report.summary.modified, fields.len(), "{report:#?}");

        // The JSON envelope flattens the report, so the surviving keys are visible there too.
        let mut json = Vec::new();
        write_json(&report, &mut json, &RenderOptions::default()).unwrap();
        let json = String::from_utf8(json).unwrap();
        assert!(json.contains("\"metadata #2\""), "{json}");
        assert!(json.contains("\"metadata #3\""), "{json}");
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
}
