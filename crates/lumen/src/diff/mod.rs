//! Compare SWF headers, assets, and scripts and render deterministic plain-text diffs.

mod align;
mod ast;
mod frame_events;
mod hungarian;
mod image;
mod index;
mod line_diff;
mod pcode_norm;
mod render;
mod report;
mod script;
mod swf_meta;
mod util;

use std::collections::BTreeSet;
use std::io::Write;

use serde::Serialize;

use crate::abc::decomp::BigStackPool;
use crate::export::Kind;
use crate::{Result, Swf};

pub use report::*;

pub use image::render_visual_diffs;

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
    /// truth for valid `--kinds` values: each name is the only spelling [`Self::parse`]
    /// accepts, and the help text is generated from the same list.
    pub fn canonical_names() -> Vec<&'static str> {
        let mut names = vec!["header", "swf", "bindings", "abc", "binaryData"];
        names.extend(
            Kind::ALL
                .iter()
                .map(|kind| kind.dir())
                .filter(|name| *name != "binaryData"),
        );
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
            .or_else(|| {
                Kind::ALL
                    .iter()
                    .find(|kind| kind.dir().eq_ignore_ascii_case(s))
                    .map(|&kind| Self::Export(kind))
            })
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
    /// counts (`--format stat`) set this to `false`: the verdict logic is untouched, the
    /// `views`/`hunks` vectors stay empty, and no source text is printed.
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
pub fn diff_swfs_with_pool(
    pool: &BigStackPool,
    old: &Swf,
    new: &Swf,
    opts: &DiffOptions,
) -> Result<DiffReport> {
    pool.install(|| compare(old, new, opts, true))
}

fn compare(old: &Swf, new: &Swf, opts: &DiffOptions, parallel: bool) -> Result<DiffReport> {
    if opts.rename_threshold_bps > 10_000 {
        return Err(crate::Error::Other(
            "rename threshold must be in 0..=10000 basis points".into(),
        ));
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

pub fn includes(opts: &DiffOptions, kind: DiffKind) -> bool {
    opts.kinds.is_empty() || opts.kinds.contains(&kind)
}

/// Default cap on representative entries per semantic summary group (`0` shows all).
pub use report::DEFAULT_SUMMARY_LIMIT;

/// Presentation options for the unified text renderer.
///
/// The labels only name the inputs in copy-pasteable hints, and the summary limit is the same
/// knob `--summary-limit` exposes. Output is always plain text: color never reaches any
/// format, so a pipe, a file, or a diff tool reading this command gets exactly the same bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RenderOptions {
    pub summary_limit: usize,
    /// How the old/new inputs are named in copy-pasteable hints.
    pub old_label: Option<String>,
    pub new_label: Option<String>,
}

impl Default for RenderOptions {
    fn default() -> Self {
        Self {
            summary_limit: DEFAULT_SUMMARY_LIMIT,
            old_label: None,
            new_label: None,
        }
    }
}

/// Deterministic plain-text unified `+ / -` formatter.
pub fn write_unified(
    report: &DiffReport,
    out: &mut dyn Write,
    opts: &RenderOptions,
) -> std::io::Result<()> {
    render::format_unified(report, out, opts)
}

/// Deterministic plain-text summary/stat formatter.
pub fn write_stat(
    report: &DiffReport,
    out: &mut dyn Write,
    opts: &RenderOptions,
) -> std::io::Result<()> {
    render::format_stat(report, out, opts)
}

/// Schema version of the `--format json` envelope. A change here is a breaking change for
/// consumers; additive fields within the same version are not.
pub const JSON_SCHEMA_VERSION: u32 = 2;

/// Machine-readable report: the whole [`DiffReport`], the semantic summary, and the
/// envelope version. The report data is always complete; only the summary entries obey
/// `summary_limit`, exactly like the text formats.
pub fn write_json(
    report: &DiffReport,
    out: &mut dyn Write,
    opts: &RenderOptions,
) -> std::io::Result<()> {
    render::format_json(report, out, opts)
}
