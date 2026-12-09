//! Compare SWF headers, assets, and scripts and render deterministic plain-text diffs.

mod ast;
mod index;
mod line_diff;
mod match_;
mod pcode_norm;
mod render;
mod script;
mod swf_meta;

use std::collections::BTreeSet;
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

/// Deterministic plain-text unified `+ / -` formatter.
pub fn write_unified(report: &DiffReport, out: &mut dyn Write) -> std::io::Result<()> {
    render::format_unified(report, out)
}

/// Deterministic plain-text summary/stat formatter.
pub fn write_stat(report: &DiffReport, out: &mut dyn Write) -> std::io::Result<()> {
    render::format_stat(report, out)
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
        details: Vec<FieldChange>,
        /// Optional line hunks for textual assets (e.g. static/edit text, SVG).
        text_hunks: Vec<TextHunk>,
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
        hunks: Vec<TextHunk>,
    },
    Removed {
        hunks: Vec<TextHunk>,
    },
    Modified {
        /// Class/script-level structural changes (extends, implements, traits, metadata).
        structure: Vec<FieldChange>,
        units: Vec<UnitDiff>,
    },
    Renamed {
        old_key: String,
        new_key: String,
        /// Similarity score in basis points (`0..=10_000`).
        similarity_bps: u16,
        structure: Vec<FieldChange>,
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
    pub views: Vec<CodeViewDiff>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CodeViewDiff {
    pub kind: CodeViewKind,
    pub fallback: Option<FallbackReason>,
    /// Populated in basis points (`0..=10_000`) when `.as` diverges heavily while p-code stays close.
    pub pcode_similarity_bps: Option<u16>,
    pub hunks: Vec<TextHunk>,
}

/// Standard unified diff hunk (1-based line numbers).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TextHunk {
    pub old_start: usize,
    pub old_lines: usize,
    pub new_start: usize,
    pub new_lines: usize,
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
