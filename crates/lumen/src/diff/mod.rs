//! Compare SWF headers, assets, and scripts and render deterministic plain-text diffs.

mod align;
mod ast;
mod image;
mod index;
mod line_diff;
mod pcode_norm;
mod render;
mod script;
mod swf_meta;
mod util;

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;

use serde::Serialize;

use crate::abc::decomp::BigStackPool;
use crate::export::Kind;
use crate::{Result, Swf};

/// Suffix appended to a structure field name that renders a folded non-semantic difference
/// (`show_non_semantic`). The semantic summary strips it back off so the bare field name is
/// listed in the non-semantic group.
pub(super) const NON_SEMANTIC_FIELD_SUFFIX: &str = " (non-semantic)";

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
        const NAMES: [(&str, DiffKind); 4] = [
            ("header", DiffKind::Header),
            ("swf", DiffKind::Swf),
            ("bindings", DiffKind::Bindings),
            ("abc", DiffKind::Abc),
        ];
        let s = s.trim();
        NAMES
            .iter()
            .find(|(name, _)| s.eq_ignore_ascii_case(name))
            .map(|&(_, kind)| kind)
            .or_else(|| Kind::parse(s).map(Self::Export))
    }
}

/// How scripts are compared and rendered. The three tiers replace the former
/// `script_mode`/`strict`/`semantic_strict` flag trio, so an illegal combination (say, raw
/// p-code with heuristic folding) is no longer representable.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum ScriptMode {
    /// Semantic. AST-gated `.as` when both bodies are healthy; automatic normalized p-code
    /// fallback when either decompiles degraded or only the normalized p-code disagrees.
    #[default]
    Auto,
    /// Semantic, ActionScript only: no p-code view and no fallback. A degraded method renders
    /// an unavailability placeholder instead.
    As,
    /// Raw p-code verbatim: no decompilation, no normalization, no non-semantic folding.
    Pcode,
}

/// The phase a report was produced in, recorded in the `--format json` envelope so a
/// consumer knows whether script verdicts are semantic (AST-gated) or raw p-code verbatim.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum ReportMode {
    #[default]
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
    /// Retain AST-equivalent non-semantic diffs and pure character-ID shifts. Never set in
    /// [`ScriptMode::Pcode`], which folds nothing and reports everything verbatim.
    pub show_non_semantic: bool,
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
            show_non_semantic: false,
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
    let mut report = DiffReport::new(opts);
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
    report.sort();
    Ok(report)
}

fn includes(opts: &DiffOptions, kind: DiffKind) -> bool {
    opts.kinds.is_empty() || opts.kinds.contains(&kind)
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

/// Fixed slot order for the script verdict groups of the semantic summary.
#[repr(u8)]
#[derive(Clone, Copy)]
enum ScriptSlot {
    AddedScript = 0,
    RemovedScript = 1,
    AddedMethod = 2,
    RemovedMethod = 3,
    ChangedMethod = 4,
    MetadataOnly = 5,
    NonSemantic = 6,
}

impl ScriptSlot {
    const COUNT: usize = 7;

    const ALL: [(Self, &'static str); Self::COUNT] = [
        (Self::AddedScript, "added scripts"),
        (Self::RemovedScript, "removed scripts"),
        (Self::AddedMethod, "added methods"),
        (Self::RemovedMethod, "removed methods"),
        (Self::ChangedMethod, "changed methods"),
        (Self::MetadataOnly, "metadata only"),
        (Self::NonSemantic, "non-semantic"),
    ];
}

impl DiffReport {
    /// Derives the semantic summary. `limit` caps the representative entries per group
    /// (`0` shows all). Deterministic without extra state: the report vectors are already
    /// sorted by [`crate::diff::compare`], so groups and entries come out in a stable order.
    pub fn semantic_summary(&self, limit: usize) -> SemanticSummary {
        let mut groups = Vec::new();
        push_group(&mut groups, "header changes", Self::field_entries(&self.header), limit);
        push_group(&mut groups, "swf changes", Self::field_entries(&self.swf), limit);
        push_group(
            &mut groups,
            "binding changes",
            self.bindings
                .iter()
                .map(|b| format!("{} {}", b.kind.short_name(), b.name))
                .collect(),
            limit,
        );
        push_group(
            &mut groups,
            "abc changes",
            self.abc.iter().map(|a| a.location.clone()).collect(),
            limit,
        );
        for (label, entries) in self.asset_groups() {
            push_group(&mut groups, &label, entries, limit);
        }
        let mut script_slots = self.script_slots();
        for (slot, label) in ScriptSlot::ALL {
            let mut entries = std::mem::take(&mut script_slots[slot as usize]);
            entries.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
            push_group(
                &mut groups,
                label,
                entries.into_iter().map(|(_, entry)| entry).collect(),
                limit,
            );
        }
        // Frame-event shifts sit outside the per-unit groups: they summarize constructor
        // registrations that moved frames, keyed by class and handler.
        push_group(&mut groups, "shifted frame events", self.frame_shift_entries(), limit);
        SemanticSummary { groups }
    }

    /// `field: old -> new` for every changed field, with each value clamped to
    /// [`SUMMARY_VALUE_LIMIT`] characters. The report keeps the full values — `--format json`
    /// publishes them verbatim — but a summary line has to stay readable, and an RDF metadata
    /// value or a descriptor list is easily hundreds of characters long.
    fn field_entries(fields: &[FieldChange]) -> Vec<String> {
        fields
            .iter()
            .map(|f| format!("{}: {} -> {}", f.field, clamp_value(&f.old), clamp_value(&f.new)))
            .collect()
    }

    /// Assets grouped by `(kind, change)`; the fixed change order keeps the labels stable.
    fn asset_groups(&self) -> Vec<(String, Vec<String>)> {
        let mut groups: BTreeMap<(u8, u8), (String, Vec<String>)> = BTreeMap::new();
        for asset in &self.assets {
            let (ordinal, verb) = match &asset.change {
                AssetChange::Added { .. } => (0, "added"),
                AssetChange::Removed { .. } => (1, "removed"),
                AssetChange::Modified { .. } => (2, "modified"),
                // A rename sits between a real edit and a pure renumbering: the bytes are
                // unchanged, but the key a consumer addresses the asset by is not.
                AssetChange::Renamed { .. } => (4, "renamed"),
                AssetChange::IdShifted { .. } => (5, "id-shifted"),
            };
            let group = groups
                .entry((asset.kind as u8, ordinal))
                .or_insert_with(|| (format!("{verb} {}", asset.kind.dir()), Vec::new()));
            group.1.push(asset.key.clone());
        }
        groups.into_values().collect()
    }

    /// One bucket per script verdict group, ranked so representative entries prefer
    /// frame/button scripts, then initializers, then static members.
    fn script_slots(&self) -> [Vec<(u8, String)>; ScriptSlot::COUNT] {
        let mut slots: [Vec<(u8, String)>; ScriptSlot::COUNT] = Default::default();
        for script in &self.scripts {
            match &script.change {
                ScriptChange::Added { .. } => {
                    slots[ScriptSlot::AddedScript as usize].push((0, script.key.clone()));
                }
                ScriptChange::Removed { .. } => {
                    slots[ScriptSlot::RemovedScript as usize].push((0, script.key.clone()));
                }
                ScriptChange::Modified { structure, units, .. }
                | ScriptChange::Renamed { structure, units, .. } => {
                    for unit in units {
                        // Metadata-only means exactly that: a signature change is a method
                        // change even when the body is untouched.
                        let (slot, rank) = match unit.verdict {
                            SemanticVerdict::Added => {
                                (ScriptSlot::AddedMethod, method_rank(script.language, &unit.name))
                            }
                            SemanticVerdict::Removed => {
                                (ScriptSlot::RemovedMethod, method_rank(script.language, &unit.name))
                            }
                            SemanticVerdict::Changed { signature: false, metadata: true, body: false } => {
                                (ScriptSlot::MetadataOnly, 0)
                            }
                            SemanticVerdict::Changed { .. } => (ScriptSlot::ChangedMethod, 0),
                            SemanticVerdict::NonSemantic => (ScriptSlot::NonSemantic, 0),
                        };
                        slots[slot as usize].push((rank, format!("{} {}", script.key, unit.name)));
                    }
                    // Non-semantic structure drift is folded, so it leaves no unit: its fields
                    // are listed per script in the non-semantic group instead.
                    for name in structure
                        .iter()
                        .filter_map(|f| f.field.strip_suffix(NON_SEMANTIC_FIELD_SUFFIX))
                    {
                        slots[ScriptSlot::NonSemantic as usize]
                            .push((0, format!("{} {name}", script.key)));
                    }
                }
            }
        }
        slots
    }

    /// One entry per moved frame-event registration, keyed by class and handler.
    fn frame_shift_entries(&self) -> Vec<String> {
        self.scripts
            .iter()
            .flat_map(|script| {
                script.frame_event_shifts.iter().map(move |shift| {
                    format!("{}: {} ({} -> {})", shift.class, shift.method, shift.old_frame, shift.new_frame)
                })
            })
            .collect()
    }
}

/// Longest `old`/`new` value a semantic-summary entry shows before it is cut on a character
/// boundary and marked with an ellipsis. Everything in the report itself stays untouched.
pub const SUMMARY_VALUE_LIMIT: usize = 120;

/// Clamps one rendered value to [`SUMMARY_VALUE_LIMIT`] characters, keeping it on a character
/// boundary and flagging the cut with `…` so a truncated value never reads as the whole one.
fn clamp_value(value: &str) -> String {
    let mut chars = value.chars();
    let head: String = chars.by_ref().take(SUMMARY_VALUE_LIMIT).collect();
    if chars.next().is_none() {
        return head;
    }
    format!("{head}…")
}

/// Appends one summary group unless it is empty, truncating the representative entries to
/// `limit` (`0` keeps them all).
fn push_group(groups: &mut Vec<SemanticGroup>, label: &str, mut entries: Vec<String>, limit: usize) {
    if entries.is_empty() {
        return;
    }
    let total = entries.len();
    if limit != 0 {
        entries.truncate(limit);
    }
    groups.push(SemanticGroup { label: label.to_owned(), total, entries });
}

/// Presentation options for the unified text renderer.
///
/// Everything here changes how the report is printed and nothing changes what it contains:
/// color never reaches `--format json`, the labels only name the inputs in copy-pasteable
/// hints, and the summary limit is the same knob `--summary-limit` exposes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RenderOptions {
    pub summary_limit: usize,
    pub color: bool,
    /// How the old/new inputs are named in copy-pasteable hints.
    pub old_label: Option<String>,
    pub new_label: Option<String>,
}

impl Default for RenderOptions {
    fn default() -> Self {
        Self { summary_limit: DEFAULT_SUMMARY_LIMIT, color: false, old_label: None, new_label: None }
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

/// Like [`write_unified`], with color, input labels, and the summary limit taken from `opts`.
pub fn write_unified_with_options(report: &DiffReport, out: &mut dyn Write, opts: &RenderOptions) -> std::io::Result<()> {
    render::format_unified_with_options(report, out, opts)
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
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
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
    /// An empty report recording the phase and hunk policy of this run.
    fn new(opts: &DiffOptions) -> Self {
        Self {
            mode: if opts.script_mode == ScriptMode::Pcode {
                ReportMode::Pcode
            } else {
                ReportMode::Semantic
            },
            include_hunks: opts.include_hunks,
            ..Self::default()
        }
    }

    /// Canonical section order, so text/JSON output is deterministic regardless of the
    /// comparison order or parallelism that produced the entries.
    fn sort(&mut self) {
        self.header.sort_by(|a, b| a.field.cmp(&b.field));
        self.swf.sort_by(|a, b| a.field.cmp(&b.field));
        self.bindings
            .sort_by(|a, b| (a.kind, &a.name).cmp(&(b.kind, &b.name)));
        self.abc.sort_by(|a, b| a.location.cmp(&b.location));
        self.assets
            .sort_by(|a, b| (a.kind, &a.key).cmp(&(b.kind, &b.key)));
        self.scripts
            .sort_by(|a, b| (&a.key, a.language as u8).cmp(&(&b.key, b.language as u8)));
        self.warnings.sort();
        self.warnings.dedup();
    }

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
    pub non_semantic_suppressed: usize,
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
        new_hash: String,
        new_bytes: usize,
    },
    Removed {
        old_id: Option<u16>,
        old_hash: String,
        old_bytes: usize,
    },
    Modified {
        old_id: Option<u16>,
        new_id: Option<u16>,
        old_hash: String,
        new_hash: String,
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
    /// Byte-identical asset whose character_id shifted (emitted only when `show_non_semantic` is true).
    IdShifted { old_id: u16, new_id: u16, hash: String },
    /// The same payload (identical stripped hash) under a different key: an anonymous asset that
    /// gained a symbol/export name, or a rename that kept the bytes. Ids may also have moved.
    Renamed {
        old_key: String,
        new_key: String,
        old_id: Option<u16>,
        new_id: Option<u16>,
        hash: String,
        bytes: usize,
    },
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
    /// Alpha-equivalent on normalized AST; only emitted when `show_non_semantic` is true.
    NonSemantic,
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
    /// One view per changed unit, selected by the run's [`ScriptMode`].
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
