//! Compare SWF headers, assets, and scripts and render deterministic plain-text diffs.

mod ast;
mod image;
mod index;
mod line_diff;
mod match_;
mod pcode_norm;
mod render;
mod script;
mod swf_meta;

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;

use serde::Serialize;

use crate::abc::decomp::BigStackPool;
use crate::export::Kind;
use crate::{Result, Swf};

/// Top-level categories that can be included or filtered in a diff run.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum DiffKind {
    Header,
    Swf,
    Bindings,
    Abc,
    Export(Kind),
}

impl DiffKind {
    /// Canonical names of every diff category, in display order. This is the single source of
    /// truth for valid `--kinds` values: each name is accepted by [`Self::parse`], and
    /// [`Self::parse`] additionally keeps the `Kind::parse` compatibility aliases (`binary`,
    /// `video`, `morph`, `morphshape`, and singular export kinds such as `image`).
    pub fn canonical_names() -> Vec<&'static str> {
        let mut names = vec!["header", "swf", "bindings", "abc"];
        names.extend(Kind::ALL.iter().map(|kind| kind.dir()));
        names
    }

    pub fn parse(s: &str) -> Option<Self> {
        let s = s.trim();
        if s.eq_ignore_ascii_case("header") {
            Some(Self::Header)
        } else if s.eq_ignore_ascii_case("swf") {
            Some(Self::Swf)
        } else if s.eq_ignore_ascii_case("bindings") {
            Some(Self::Bindings)
        } else if s.eq_ignore_ascii_case("abc") {
            Some(Self::Abc)
        } else {
            Kind::parse(s).map(Self::Export)
        }
    }
}

/// Strategy for rendering script differences.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum ScriptMode {
    /// AST-gated `.as` when both sides are healthy; automatic normalized p-code fallback otherwise.
    #[default]
    Auto,
    /// Force normalized ActionScript `.as` output.
    As,
    /// Force normalized p-code output.
    Pcode,
    /// Emit both `.as` and normalized p-code views per changed unit.
    Both,
}

/// The phase a report was produced in, recorded in the `--format json` envelope so a
/// consumer knows whether script verdicts are semantic (AST-gated) or raw p-code verbatim.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum ReportMode {
    Semantic,
    Pcode,
}

/// Configuration for comparing two SWFs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiffOptions {
    /// Empty set means compare all kinds.
    pub kinds: BTreeSet<DiffKind>,
    pub script_mode: ScriptMode,
    /// Run deobfuscation before indexing and diffing scripts.
    pub deobfuscate: bool,
    /// Disable register, jump-offset, and debug-instruction normalization.
    pub strict: bool,
    /// Disable heuristic AST equivalence pruning for script diffs.
    pub semantic_strict: bool,
    /// Retain AST-equivalent cosmetic diffs and pure character-ID shifts.
    pub show_cosmetic: bool,
    /// Fuzzy rename threshold in basis points (`0..=10_000`, e.g. `7500` = 75.00%).
    /// `0` disables fuzzy rename matching.
    pub rename_threshold_bps: u16,
    /// Optional prefix/glob filter on script FQN or asset key.
    pub filter: Option<String>,
    /// Unified diff context lines around each hunk (default `3`).
    pub context_lines: usize,
    /// Whether line hunks are computed and retained. Reports that only need verdicts and
    /// counts (`--format stat`, `--format json-stat`) set this to `false`: the verdict logic
    /// is untouched, the `views`/`hunks` vectors stay empty, and no source text is printed.
    pub include_hunks: bool,
}

impl Default for DiffOptions {
    fn default() -> Self {
        Self {
            kinds: BTreeSet::new(),
            script_mode: ScriptMode::Auto,
            deobfuscate: false,
            strict: false,
            semantic_strict: false,
            show_cosmetic: false,
            rename_threshold_bps: 7500,
            filter: None,
            context_lines: 3,
            include_hunks: true,
        }
    }
}

/// Primary entry point: compares two parsed SWFs.
pub fn diff_swfs(old: &Swf, new: &Swf, opts: &DiffOptions) -> Result<DiffReport> {
    compare(old, new, opts, false)
}

/// Pool-backed entry point for parallel multi-core inspection (reusable by CLI and desktop).
pub fn diff_swfs_with_pool(pool: &BigStackPool, old: &Swf, new: &Swf, opts: &DiffOptions) -> Result<DiffReport> {
    pool.install(|| compare(old, new, opts, true))
}

fn compare(old: &Swf, new: &Swf, opts: &DiffOptions, parallel: bool) -> Result<DiffReport> {
    if opts.rename_threshold_bps > 10_000 {
        return Err(crate::Error::Other("rename threshold must be in 0..=10000 basis points".into()));
    }
    let mut report = DiffReport {
        summary: DiffSummary::default(),
        header: Vec::new(),
        swf: Vec::new(),
        bindings: Vec::new(),
        abc: Vec::new(),
        assets: Vec::new(),
        scripts: Vec::new(),
        warnings: Vec::new(),
        incomplete: Vec::new(),
        mode: if opts.strict && opts.script_mode == ScriptMode::Pcode {
            ReportMode::Pcode
        } else {
            ReportMode::Semantic
        },
        include_hunks: opts.include_hunks,
    };
    let id_map = index::diff_assets(old, new, opts, parallel, &mut report);
    if includes(opts, DiffKind::Swf) {
        swf_meta::diff_swf_meta(old, new, opts, &mut report);
    }
    if includes(opts, DiffKind::Bindings) {
        swf_meta::diff_bindings(old, new, &id_map, opts, &mut report);
    }
    if includes(opts, DiffKind::Abc) {
        swf_meta::diff_abc_meta(old, new, opts, &mut report);
    }
    if includes(opts, DiffKind::Export(Kind::Scripts)) {
        script::diff_scripts(old, new, &id_map, opts, parallel, &mut report);
    }
    report.header.sort_by(|a, b| a.field.cmp(&b.field));
    report.swf.sort_by(|a, b| a.field.cmp(&b.field));
    report
        .bindings
        .sort_by(|a, b| (a.kind, &a.name).cmp(&(b.kind, &b.name)));
    report.abc.sort_by(|a, b| a.location.cmp(&b.location));
    report.assets.sort_by(|a, b| (a.kind, &a.key).cmp(&(b.kind, &b.key)));
    report
        .scripts
        .sort_by(|a, b| (&a.key, a.language as u8).cmp(&(&b.key, b.language as u8)));
    report.warnings.sort();
    report.warnings.dedup();
    Ok(report)
}

fn includes(opts: &DiffOptions, kind: DiffKind) -> bool {
    opts.kinds.is_empty() || opts.kinds.contains(&kind)
}

fn matches_filter(opts: &DiffOptions, key: &str) -> bool {
    let Some(pattern) = opts.filter.as_deref() else {
        return true;
    };
    if !pattern.contains(['*', '?']) {
        return key.starts_with(pattern);
    }
    let pattern: Vec<_> = pattern.chars().collect();
    let key: Vec<_> = key.chars().collect();
    let (mut p, mut k) = (0, 0);
    let mut star = None;
    while k < key.len() {
        match pattern.get(p) {
            Some('*') => {
                star = Some((p, k));
                p += 1;
            }
            Some(&ch) if ch == '?' || ch == key[k] => {
                p += 1;
                k += 1;
            }
            _ => {
                let Some((after, start)) = star else {
                    return false;
                };
                k = start + 1;
                p = after + 1;
                star = Some((after, k));
            }
        }
    }
    pattern[p..].iter().all(|&ch| ch == '*')
}

/// Default cap on representative entries per semantic summary group (`0` shows all).
pub const DEFAULT_SUMMARY_LIMIT: usize = 100;

/// One grouped slice of a [`DiffReport`]: `total` occurrences with up to `entries.len()`
/// deterministic representative entries shown.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SemanticGroup {
    pub label: String,
    pub total: usize,
    pub entries: Vec<String>,
}

/// Pure derived overview of a report: script changes split by unit verdict, assets by kind
/// and change. Nothing here is stored on the report.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct SemanticSummary {
    pub groups: Vec<SemanticGroup>,
}

/// Representative priority for method groups: frame/button scripts first, then initializers,
/// then static members, then the rest.
fn method_rank(language: ScriptLanguage, name: &str) -> u8 {
    match language {
        ScriptLanguage::As2 => 0,
        ScriptLanguage::As3 if name.ends_with("initializer") => 1,
        ScriptLanguage::As3 if name.starts_with("static ") => 2,
        _ => 3,
    }
}

impl DiffReport {
    /// Derives the semantic summary. `limit` caps the representative entries per group
    /// (`0` shows all). Deterministic without extra state: the report vectors are already
    /// sorted by [`crate::diff::compare`], so groups and entries come out in a stable order.
    pub fn semantic_summary(&self, limit: usize) -> SemanticSummary {
        // Fixed slot order for the script verdict groups.
        const SCRIPT_LABELS: [&str; 7] = [
            "added scripts",
            "removed scripts",
            "added methods",
            "removed methods",
            "changed methods",
            "metadata only",
            "cosmetic",
        ];
        let mut script_slots: [Vec<(u8, String)>; 7] = Default::default();
        for script in &self.scripts {
            match &script.change {
                ScriptChange::Added { .. } => script_slots[0].push((0, script.key.clone())),
                ScriptChange::Removed { .. } => script_slots[1].push((0, script.key.clone())),
                ScriptChange::Modified { structure, units, .. }
                | ScriptChange::Renamed { structure, units, .. } => {
                    for unit in units {
                        // Metadata-only means exactly that: a signature change is a method
                        // change even when the body is untouched.
                        let (slot, rank) = match unit.verdict {
                            SemanticVerdict::Added => (2, method_rank(script.language, &unit.name)),
                            SemanticVerdict::Removed => (3, method_rank(script.language, &unit.name)),
                            SemanticVerdict::Changed { signature: false, metadata: true, body: false } => (5, 0),
                            SemanticVerdict::Changed { .. } => (4, 0),
                            SemanticVerdict::CosmeticOnly => (6, 0),
                        };
                        script_slots[slot].push((rank, format!("{} {}", script.key, unit.name)));
                    }
                    // Cosmetic structure drift is folded, so it leaves no unit: its fields are
                    // listed per script in the cosmetic group instead.
                    for field in structure.iter().filter(|f| f.field.ends_with(" (cosmetic)")) {
                        let name = field.field.strip_suffix(" (cosmetic)").unwrap_or(&field.field);
                        script_slots[6].push((0, format!("{} {name}", script.key)));
                    }
                }
            }
        }
        // Assets group by (kind, change); the fixed change order keeps the labels stable.
        let mut asset_groups: BTreeMap<(u8, u8), (String, Vec<String>)> = BTreeMap::new();
        for asset in &self.assets {
            let (ordinal, verb) = match &asset.change {
                AssetChange::Added { .. } => (0, "added"),
                AssetChange::Removed { .. } => (1, "removed"),
                AssetChange::Modified { .. } => (2, "modified"),
                AssetChange::IdShifted { .. } => (3, "id-shifted"),
            };
            let group = asset_groups
                .entry((asset.kind as u8, ordinal))
                .or_insert_with(|| (format!("{verb} {}", asset.kind.dir()), Vec::new()));
            group.1.push(asset.key.clone());
        }
        let mut groups = Vec::new();
        let mut push = |label: &str, mut entries: Vec<String>| {
            if entries.is_empty() {
                return;
            }
            let total = entries.len();
            if limit != 0 {
                entries.truncate(limit);
            }
            groups.push(SemanticGroup {
                label: label.to_owned(),
                total,
                entries,
            });
        };
        push(
            "header changes",
            self.header
                .iter()
                .map(|f| format!("{}: {} -> {}", f.field, f.old, f.new))
                .collect(),
        );
        push(
            "swf changes",
            self.swf
                .iter()
                .map(|f| format!("{}: {} -> {}", f.field, f.old, f.new))
                .collect(),
        );
        push(
            "binding changes",
            self.bindings
                .iter()
                .map(|b| format!("{} {}", b.kind.short_name(), b.name))
                .collect(),
        );
        push(
            "abc changes",
            self.abc.iter().map(|a| a.location.clone()).collect(),
        );
        for (_, (label, entries)) in asset_groups {
            push(&label, entries);
        }
        for (slot, label) in SCRIPT_LABELS.iter().enumerate() {
            let mut entries = std::mem::take(&mut script_slots[slot]);
            entries.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
            push(label, entries.into_iter().map(|(_, entry)| entry).collect());
        }
        // Frame-event shifts sit outside the per-unit groups: they summarize constructor
        // registrations that moved frames, keyed by class and handler.
        push(
            "shifted frame events",
            self.scripts
                .iter()
                .flat_map(|script| {
                    script.frame_event_shifts.iter().map(move |shift| {
                        format!("{}: {} ({} -> {})", shift.class, shift.method, shift.old_frame, shift.new_frame)
                    })
                })
                .collect(),
        );
        SemanticSummary { groups }
    }
}

/// Deterministic plain-text unified `+ / -` formatter (default summary limit).
pub fn write_unified(report: &DiffReport, out: &mut dyn Write) -> std::io::Result<()> {
    write_unified_with_limit(report, out, DEFAULT_SUMMARY_LIMIT)
}

/// Like [`write_unified`], with an explicit semantic-summary entry cap (`0` shows all).
pub fn write_unified_with_limit(report: &DiffReport, out: &mut dyn Write, summary_limit: usize) -> std::io::Result<()> {
    render::format_unified(report, out, summary_limit)
}

/// Deterministic plain-text summary/stat formatter (default summary limit).
pub fn write_stat(report: &DiffReport, out: &mut dyn Write) -> std::io::Result<()> {
    write_stat_with_limit(report, out, DEFAULT_SUMMARY_LIMIT)
}

/// Like [`write_stat`], with an explicit semantic-summary entry cap (`0` shows all).
pub fn write_stat_with_limit(report: &DiffReport, out: &mut dyn Write, summary_limit: usize) -> std::io::Result<()> {
    render::format_stat(report, out, summary_limit)
}

/// Schema version of the `--format json` envelope. A change here is a breaking change for
/// consumers; additive fields within the same version are not.
pub const JSON_SCHEMA_VERSION: u32 = 2;

/// Machine-readable report: the whole [`DiffReport`], the semantic summary, and the
/// envelope version. The report data is always complete; only the summary entries obey
/// `summary_limit`, exactly like the text formats.
pub fn write_json(report: &DiffReport, out: &mut dyn Write) -> std::io::Result<()> {
    write_json_with_limit(report, out, DEFAULT_SUMMARY_LIMIT)
}

/// Like [`write_json`], with an explicit semantic-summary entry cap (`0` shows all).
pub fn write_json_with_limit(report: &DiffReport, out: &mut dyn Write, summary_limit: usize) -> std::io::Result<()> {
    render::format_json(report, out, summary_limit)
}

/// Complete, deterministic, serializable diff result shared by CLI and GUI callers.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DiffReport {
    pub summary: DiffSummary,
    pub header: Vec<FieldChange>,
    pub swf: Vec<FieldChange>,
    pub bindings: Vec<BindingDiff>,
    pub abc: Vec<AbcMetaDiff>,
    pub assets: Vec<AssetDiff>,
    pub scripts: Vec<ScriptDiff>,
    pub warnings: Vec<String>,
    /// Scripts that could not be compared: the ABC failed to parse or its pack enumeration
    /// was blocked, so only the raw bytes are available. Reported explicitly instead of
    /// silently reading as "unchanged"; raw-byte equality is recorded when both sides carry
    /// bytes.
    pub incomplete: Vec<ScriptIncomplete>,
    /// The phase the report was produced in. Skipped in the report body; the JSON envelope
    /// surfaces it as `mode`.
    #[serde(skip)]
    pub mode: ReportMode,
    /// Whether hunks were computed for this run. Skipped in the report body; the JSON
    /// envelope surfaces it as `include_hunks`.
    #[serde(skip)]
    pub include_hunks: bool,
}

impl DiffReport {
    pub fn has_differences(&self) -> bool {
        !self.header.is_empty()
            || !self.swf.is_empty()
            || !self.bindings.is_empty()
            || !self.abc.is_empty()
            || !self.assets.is_empty()
            || !self.scripts.is_empty()
            || self.incomplete.iter().any(|i| i.raw_bytes_differ != Some(false))
    }

    /// Whether every script of both inputs was actually compared. `false` means at least one
    /// ABC could not be indexed (parse failure or blocked enumeration) — the run may still be
    /// free of differences (`has_differences` false), but the verdict only rests on the
    /// raw-byte comparison of that ABC, so a caller needing a certain verdict must treat it
    /// as an error.
    pub fn is_complete(&self) -> bool {
        self.incomplete.is_empty()
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct DiffSummary {
    pub added: usize,
    pub removed: usize,
    pub modified: usize,
    pub renamed: usize,
    pub cosmetic_suppressed: usize,
    pub fallback_to_pcode: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct FieldChange {
    pub field: String,
    pub old: String,
    pub new: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum BindingKind {
    DocumentClass,
    SymbolClass,
    ExportAsset,
}

impl BindingKind {
    /// Short label shared by the unified renderer and the semantic summary.
    pub fn short_name(self) -> &'static str {
        match self {
            BindingKind::DocumentClass => "docclass",
            BindingKind::SymbolClass => "symbol",
            BindingKind::ExportAsset => "export",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct BindingDiff {
    pub kind: BindingKind,
    pub name: String,
    pub change: BindingChange,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "status", rename_all = "kebab-case")]
pub enum BindingChange {
    Added { target: String },
    Removed { target: String },
    Modified { old_target: String, new_target: String },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AbcMetaDiff {
    pub location: String,
    pub change: AbcMetaChange,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "status", rename_all = "kebab-case")]
pub enum AbcMetaChange {
    Added { details: Vec<FieldChange> },
    Removed { details: Vec<FieldChange> },
    Modified { details: Vec<FieldChange> },
}

/// Binary, media, font, shape, or text asset diff.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AssetDiff {
    pub kind: Kind,
    /// Stable logical key (exported symbol name first, else deterministic kind + id).
    pub key: String,
    pub change: AssetChange,
}

/// A decoded comparison of two bitmap payloads. Computed only for paired images whose
/// encoded bytes differ (the hash-equal path never decodes), and only when both sides
/// decode; a format that cannot be decoded (`JPEG XR`) leaves this absent and adds a
/// warning instead.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ImageDiff {
    /// Decoded `(width, height)` of each side, so a re-encode is never confused with a
    /// resize.
    pub old_dimensions: (u32, u32),
    pub new_dimensions: (u32, u32),
    /// Whether the two decoded RGBA buffers are pixel-identical despite different
    /// encoding bytes (a re-compression alone).
    pub pixel_equal: bool,
    /// Pixels whose RGBA value differs; `Some` only when the dimensions match.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub changed_pixels: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub total_pixels: Option<u64>,
    /// `changed_pixels / total_pixels` in basis points (`0..=10_000`), rounded half up.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub changed_ratio_bps: Option<u16>,
}

/// The three PNGs `--export-visuals` writes for one changed image: the decoded old and new
/// pixels and a diff canvas (unchanged pixels dimmed, changed or out-of-bounds pixels
/// highlighted). Produced in memory; writing them to disk is the CLI's job.
#[derive(Debug, Clone)]
pub struct VisualDiff {
    pub key: String,
    pub old_png: Vec<u8>,
    pub new_png: Vec<u8>,
    pub diff_png: Vec<u8>,
}

pub use image::render_visual_diffs;

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "status", rename_all = "kebab-case")]
pub enum AssetChange {
    Added {
        new_id: Option<u16>,
        new_sha256: String,
        new_bytes: usize,
    },
    Removed {
        old_id: Option<u16>,
        old_sha256: String,
        old_bytes: usize,
    },
    Modified {
        old_id: Option<u16>,
        new_id: Option<u16>,
        old_sha256: String,
        new_sha256: String,
        old_bytes: usize,
        new_bytes: usize,
        /// Decoded metadata changes (dimensions, codec, sample rate, glyph count, etc.).
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        details: Vec<FieldChange>,
        /// Optional line hunks for textual assets (e.g. static/edit text, SVG).
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        text_hunks: Vec<TextHunk>,
        /// Decoded pixel comparison of two changed bitmap payloads (`Kind::Images` only).
        #[serde(default, skip_serializing_if = "Option::is_none")]
        image: Option<ImageDiff>,
    },
    /// Byte-identical asset whose character_id shifted (emitted only when `show_cosmetic` is true).
    IdShifted { old_id: u16, new_id: u16, sha256: String },
}

/// Script-level diff (AS3 pack or AS1/2 script source).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ScriptDiff {
    pub key: String,
    pub language: ScriptLanguage,
    pub change: ScriptChange,
    /// `addFrameScript` registrations that moved frames while keeping the same handler, as
    /// read from the two instance initializers. AS2 scripts never have any. Listed
    /// alongside the ordinary constructor hunk: the shift summary says which handler moved
    /// where, the hunk still shows the call itself.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub frame_event_shifts: Vec<FrameEventShift>,
}

/// One frame-event registration whose zero-based frame moved while the handler stayed the
/// same method. Derived only when both packs' frame events were fully readable
/// (`FrameEvents::Registered` on both sides); a degraded pack never asserts shifts.
///
/// `root_frame_rate` is the two sides' root-timeline frame rate, stored in the SWF's 8.8
/// fixed-point form. `Some` only when both rates are equal and non-zero, so the renderer
/// can show an approximate wall-clock gap; `None` (unequal or zero rates) renders the bare
/// frame numbers. The seconds figure is an approximation: it divides frame deltas by the
/// root rate, which is exact only for events on the root timeline — a nested MovieClip's
/// playback follows its host timeline and may run slower or be stopped entirely.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct FrameEventShift {
    /// Local name of the class whose instance initializer registers the handler.
    pub class: String,
    /// Display label of the handler: its shared event name when both bodies name the same
    /// event (`ATTACK_HIT`), its unchanged method name, or `old -> new` when the rebuild
    /// renamed the generated handler.
    pub method: String,
    pub old_frame: i32,
    pub new_frame: i32,
    /// Both sides' root frame rate in 8.8 fixed point (`u16`/256 fps), `Some` only when
    /// equal and non-zero.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub root_frame_rate: Option<u16>,
}

/// A script comparison that could not be completed: the ABC did not parse or its pack
/// enumeration was blocked, so only the raw ABC bytes are available. `side` names the side
/// the failure is on (`old`, `new`, or `both`); `location` is the ABC tag's path such as
/// `[12]`, and `reason` the parse/enumeration failure. `raw_bytes_differ` compares the exact
/// ABC payloads when both sides carry readable bytes — `Some(true)` counts as a difference
/// for exit codes, `Some(false)` keeps the run's "identical" verdict, `None` (unreadable
/// payload on one side) counts as a difference because the change cannot be ruled out.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ScriptIncomplete {
    pub side: String,
    pub location: String,
    pub reason: String,
    pub raw_bytes_differ: Option<bool>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum ScriptLanguage {
    As3,
    As2,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "status", rename_all = "kebab-case")]
pub enum ScriptChange {
    Added {
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        hunks: Vec<TextHunk>,
    },
    Removed {
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        hunks: Vec<TextHunk>,
    },
    Modified {
        /// Class/script-level structural changes (extends, implements, traits, metadata).
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        structure: Vec<FieldChange>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        units: Vec<UnitDiff>,
    },
    Renamed {
        old_key: String,
        new_key: String,
        /// Similarity score in basis points (`0..=10_000`).
        similarity_bps: u16,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        structure: Vec<FieldChange>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        units: Vec<UnitDiff>,
    },
}

/// Semantic judgment produced by AST/bytecode gating before line rendering.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum SemanticVerdict {
    Added,
    Removed,
    Changed {
        signature: bool,
        metadata: bool,
        body: bool,
    },
    /// Alpha-equivalent on normalized AST; only emitted when `show_cosmetic` is true.
    CosmeticOnly,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum CodeViewKind {
    As,
    NormalizedPcode,
    RawPcode,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum FallbackReason {
    OldDegraded,
    NewDegraded,
    BothDegraded,
    PrintPanic,
}

/// Method, initializer, or AS1/2 action-block diff.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct UnitDiff {
    /// Stable unit name (e.g. `"instance initializer"`, `"static get hp"`, `"on(release)"`).
    pub name: String,
    pub verdict: SemanticVerdict,
    /// One view in `Auto`/`As`/`Pcode` mode; up to two views in `Both` mode.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub views: Vec<CodeViewDiff>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CodeViewDiff {
    pub kind: CodeViewKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fallback: Option<FallbackReason>,
    /// Populated in basis points (`0..=10_000`) when `.as` diverges heavily while p-code stays close.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pcode_similarity_bps: Option<u16>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub hunks: Vec<TextHunk>,
}

/// Standard unified diff hunk (1-based line numbers).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TextHunk {
    pub old_start: usize,
    pub old_lines: usize,
    pub new_start: usize,
    pub new_lines: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub header_note: Option<String>,
    pub lines: Vec<DiffLine>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "op", content = "text", rename_all = "lowercase")]
pub enum DiffLine {
    Context(String),
    Delete(String),
    Insert(String),
}
