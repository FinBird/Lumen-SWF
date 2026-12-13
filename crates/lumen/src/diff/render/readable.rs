//! The report and DIFF renderers: JSON, stat, and the unified `+ / -` output, plus the
//! report-driven text cleanup that semantic mode applies to ActionScript-facing text.

use std::io::{self, Write};

use serde::Serialize;

use super::super::{
    AbcMetaChange, AssetChange, BindingChange, CodeViewKind, DiffLine, DiffReport, FallbackReason,
    FieldChange, ImageDiff, RenderOptions, ReportMode, ScriptChange, ScriptDiff, ScriptLanguage,
    SemanticSummary, SemanticVerdict, TextHunk, UnitDiff,
};
use super::style::{id, percent, plain, DigestStyle};
pub(super) use super::style::{short_hash, shorten_blake3};

/// How the old input is named when no caller supplied a real path.
const DEFAULT_OLD_LABEL: &str = "OLD.swf";

/// The `--format json` envelope: the version tag first, then the run's mode and whether
/// hunks were computed, the derived semantic summary, then every field of the report
/// flattened beside them. Flattening keeps the report's own field names (`summary`,
/// `header`, `swf`, `bindings`, `abc`, `assets`, `scripts`, `warnings`, `incomplete`) so
/// consumers can address parts directly.
#[derive(Serialize)]
struct JsonEnvelope<'a> {
    schema_version: u32,
    mode: ReportMode,
    include_hunks: bool,
    semantic_summary: SemanticSummary,
    #[serde(flatten)]
    report: &'a DiffReport,
}

pub(crate) fn format_json(
    report: &DiffReport,
    out: &mut dyn Write,
    opts: &RenderOptions,
) -> io::Result<()> {
    let envelope = JsonEnvelope {
        schema_version: super::super::JSON_SCHEMA_VERSION,
        mode: report.mode,
        include_hunks: report.include_hunks,
        semantic_summary: report.semantic_summary(opts.summary_limit),
        report,
    };
    serde_json::to_writer_pretty(&mut *out, &envelope).map_err(io::Error::other)?;
    writeln!(out)
}

pub(crate) fn format_stat(
    report: &DiffReport,
    out: &mut dyn Write,
    opts: &RenderOptions,
) -> io::Result<()> {
    let s = &report.summary;
    writeln!(
        out,
        "# Summary: {} added, {} removed, {} modified, {} renamed, {} non-semantic suppressed, {} p-code fallbacks",
        s.added, s.removed, s.modified, s.renamed, s.non_semantic_suppressed, s.fallback_to_pcode
    )?;
    if !report.incomplete.is_empty() {
        writeln!(
            out,
            "# Incomplete: {} uncomparable script{}",
            report.incomplete.len(),
            if report.incomplete.len() == 1 {
                ""
            } else {
                "s"
            }
        )?;
    }
    write_semantic_summary(report, opts.summary_limit, out)
}

/// The derived semantic overview: a `# Changes` count line, then one block per non-empty
/// group with deterministic representative entries and a "... and M more" tail when capped.
fn write_semantic_summary(
    report: &DiffReport,
    limit: usize,
    out: &mut dyn Write,
) -> io::Result<()> {
    let summary = report.semantic_summary(limit);
    if summary.groups.is_empty() {
        return Ok(());
    }
    let counts = summary
        .groups
        .iter()
        .map(|group| {
            let label = if group.total == 1 {
                group.label.strip_suffix('s').unwrap_or(&group.label)
            } else {
                group.label.as_str()
            };
            format!("{} {}", group.total, label)
        })
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(out, "# Changes: {counts}")?;
    for group in &summary.groups {
        writeln!(out, "    {} ({})", group.label, group.total)?;
        for entry in &group.entries {
            writeln!(out, "      {}", plain(entry))?;
        }
        let shown = group.entries.len();
        if group.total > shown {
            writeln!(out, "      ... and {} more", group.total - shown)?;
        }
    }
    Ok(())
}

/// The frame-event shift lines of one script, rendered before its structure fields:
/// `frame event <class>: <old> -> <new>` plus, when both root frame rates agree and are
/// non-zero, the approximate wall-clock gap `(~N.NNNs @ Rfps root timeline)`. The seconds
/// figure divides the frame delta by the root rate and is only exact for events on the
/// root timeline: a nested MovieClip's playback follows its host timeline, so a shifted
/// frame on one may fire later or never. Frame rates that disagree render the bare frame
/// numbers rather than a misleading seconds figure.
fn write_frame_event_shifts(script: &ScriptDiff, out: &mut dyn Write) -> io::Result<()> {
    for shift in &script.frame_event_shifts {
        write!(
            out,
            "frame event {}: {} -> {}",
            plain(&shift.class),
            shift.old_frame,
            shift.new_frame
        )?;
        if let Some(rate_8_8) = shift.root_frame_rate {
            let rate = f64::from(rate_8_8) / 256.0;
            let seconds = (shift.new_frame - shift.old_frame).abs() as f64 / rate;
            write!(out, " (~{seconds:.3}s @ {rate:.2}fps root timeline)")?;
        }
        if !shift.method.is_empty() {
            write!(out, " [{}]", plain(&shift.method))?;
        }
        writeln!(out)?;
    }
    Ok(())
}

/// The unified renderer: the stat block first, then one section per compared kind.
///
/// Presentation lives entirely here: `opts` carries the summary cap and the labels the hints
/// name the inputs by, while [`TextMode`] decides whether ActionScript-facing text is cleaned
/// up or printed verbatim. Output is plain text on every path — no ANSI escapes are ever
/// emitted — and the report itself is only ever read.
pub(crate) fn format_unified(
    report: &DiffReport,
    out: &mut dyn Write,
    opts: &RenderOptions,
) -> io::Result<()> {
    let mut out = out as &mut dyn Write;
    let mode = TextMode::for_report(report);
    format_stat(report, out, opts)?;
    if !report.header.is_empty() {
        writeln!(out, "\n[header]")?;
        write_fields(&report.header, &mut out, TextMode::Raw, DigestStyle::Full)?;
    }
    if !report.swf.is_empty() {
        writeln!(out, "\n[swf]")?;
        write_fields(&report.swf, &mut out, TextMode::Raw, DigestStyle::Full)?;
    }
    if !report.bindings.is_empty() {
        writeln!(out, "\n[bindings]")?;
    }
    for binding in &report.bindings {
        let kind = binding.kind.short_name();
        let name = plain(&binding.name);
        match &binding.change {
            BindingChange::Added { target } => {
                writeln!(out, "+ {kind} {name} -> {}", plain(target))?;
            }
            BindingChange::Removed { target } => {
                writeln!(out, "- {kind} {name} -> {}", plain(target))?;
            }
            BindingChange::Modified {
                old_target,
                new_target,
            } => {
                writeln!(
                    out,
                    "~ {kind} {name}: {} -> {}",
                    plain(old_target),
                    plain(new_target)
                )?;
            }
        }
    }
    if !report.abc.is_empty() {
        writeln!(out, "\n[abc]")?;
    }
    for abc in &report.abc {
        let loc = plain(&abc.location);
        match &abc.change {
            AbcMetaChange::Added { details } => {
                writeln!(out, "+ abc {loc}")?;
                for field in details {
                    writeln!(
                        out,
                        "+ {}: {}",
                        plain(&field.field),
                        mode.field(&field.field, &field.new, DigestStyle::Full)
                    )?;
                }
            }
            AbcMetaChange::Removed { details } => {
                writeln!(out, "- abc {loc}")?;
                for field in details {
                    writeln!(
                        out,
                        "- {}: {}",
                        plain(&field.field),
                        mode.field(&field.field, &field.old, DigestStyle::Full)
                    )?;
                }
            }
            AbcMetaChange::Modified { details } => {
                writeln!(out, "~ abc {loc}")?;
                write_fields(details, &mut out, mode, DigestStyle::Full)?;
            }
        }
    }
    if !report.assets.is_empty() {
        writeln!(out, "\n[assets]")?;
    }
    for asset in &report.assets {
        let kind = asset.kind.dir();
        let key = plain(&asset.key);
        match &asset.change {
            AssetChange::Added {
                new_id,
                new_hash,
                new_bytes,
            } => {
                writeln!(
                    out,
                    "+ {kind} {key} ({} bytes, blake3 {}, id {})",
                    new_bytes,
                    short_hash(&plain(new_hash)),
                    id(*new_id)
                )?;
            }
            AssetChange::Removed {
                old_id,
                old_hash,
                old_bytes,
            } => {
                writeln!(
                    out,
                    "- {kind} {key} ({} bytes, blake3 {}, id {})",
                    old_bytes,
                    short_hash(&plain(old_hash)),
                    id(*old_id)
                )?;
            }
            AssetChange::Modified {
                old_id,
                new_id,
                old_hash,
                new_hash,
                old_bytes,
                new_bytes,
                details,
                text_hunks,
                image,
            } => {
                writeln!(out, "~ {kind} {key}")?;
                writeln!(
                    out,
                    "- {} bytes, blake3 {}, id {}",
                    old_bytes,
                    short_hash(&plain(old_hash)),
                    id(*old_id)
                )?;
                writeln!(
                    out,
                    "+ {} bytes, blake3 {}, id {}",
                    new_bytes,
                    short_hash(&plain(new_hash)),
                    id(*new_id)
                )?;
                write_fields(details, &mut out, TextMode::Raw, DigestStyle::Short)?;
                write_hunks(text_hunks, &mut out, TextMode::Raw)?;
                write_image(image.as_ref(), &mut out)?;
            }
            AssetChange::IdShifted {
                old_id,
                new_id,
                hash,
            } => {
                writeln!(
                    out,
                    "~ {kind} {key} (id {old_id} -> {new_id}, blake3 {})",
                    short_hash(&plain(hash))
                )?;
            }
            AssetChange::Renamed {
                old_key,
                new_key,
                old_id,
                new_id,
                hash,
                bytes,
            } => {
                // One line, both keys: the payload is byte-identical, so a two-line
                // `-`/`+` pair would only restate the same digest twice.
                let id_text = if old_id == new_id {
                    id(*old_id)
                } else {
                    format!("{} -> {}", id(*old_id), id(*new_id))
                };
                writeln!(
                    out,
                    "> {kind} {} -> {} ({bytes} bytes, blake3 {}, id {id_text})",
                    plain(old_key),
                    plain(new_key),
                    short_hash(&plain(hash))
                )?;
            }
        }
    }
    if !report.scripts.is_empty() {
        writeln!(out, "\n[scripts]")?;
        write_scripts(report, &mut out, mode, opts)?;
    }
    if !report.incomplete.is_empty() {
        writeln!(out, "\n[incomplete]")?;
        for entry in &report.incomplete {
            let bytes = match entry.raw_bytes_differ {
                Some(true) => "raw ABC bytes differ",
                Some(false) => "raw ABC bytes identical",
                None => "raw ABC bytes unavailable on one side",
            };
            writeln!(
                out,
                "! {} {}: {} ({})",
                entry.side,
                plain(&entry.location),
                plain(&entry.reason),
                bytes
            )?;
        }
    }
    if !report.warnings.is_empty() {
        writeln!(out, "\n[warnings]")?;
        for warning in &report.warnings {
            writeln!(out, "{}", plain(warning))?;
        }
    }
    Ok(())
}

/// The `[scripts]` section: one buffered block per script, a blank line between consecutive
/// blocks, and at most one closing hint. Buffering is what makes the visual separation
/// possible without threading state through every write of a script body.
fn write_scripts(
    report: &DiffReport,
    out: &mut impl Write,
    mode: TextMode,
    opts: &RenderOptions,
) -> io::Result<()> {
    let mut emitted = false;
    let mut per_unit_hint = false;
    for script in &report.scripts {
        let block = render_script(script, mode, opts)?;
        if block.bytes.is_empty() {
            continue;
        }
        if emitted {
            writeln!(out)?;
        }
        out.write_all(&block.bytes)?;
        emitted = true;
        per_unit_hint |= block.per_unit_hint;
    }
    // One hint is enough to find the bytecode: repeating it per method buried the diff it is
    // supposed to explain, so an ordinary unit gets none and the section closes with one line.
    let tip = (!per_unit_hint).then(|| footer_tip(report, opts)).flatten();
    if let Some(tip) = tip {
        writeln!(out, "{tip}")?;
    }
    Ok(())
}

/// One script's rendered block and the fact the section footer needs: whether a unit already
/// printed its own inspect hint.
struct ScriptBlock {
    bytes: Vec<u8>,
    per_unit_hint: bool,
}

fn render_script(
    script: &ScriptDiff,
    mode: TextMode,
    opts: &RenderOptions,
) -> io::Result<ScriptBlock> {
    let mut bytes = Vec::new();
    let language = match script.language {
        ScriptLanguage::As2 => "as2",
        ScriptLanguage::As3 => "as3",
    };
    // The descriptor cleanup is ABC-specific: AS2 units are verbatim source text, so a literal
    // such as `trace("[flags 00]")` must survive untouched.
    let mode = match script.language {
        ScriptLanguage::As2 => TextMode::Raw,
        ScriptLanguage::As3 => mode,
    };
    let key = plain(&script.key);
    let (structure, units) = match &script.change {
        ScriptChange::Added { hunks } => {
            writeln!(bytes, "+ {language} {key}")?;
            write_whole_script_hunks(hunks, &mut bytes, mode)?;
            return Ok(ScriptBlock {
                bytes,
                per_unit_hint: false,
            });
        }
        ScriptChange::Removed { hunks } => {
            writeln!(bytes, "- {language} {key}")?;
            write_whole_script_hunks(hunks, &mut bytes, mode)?;
            return Ok(ScriptBlock {
                bytes,
                per_unit_hint: false,
            });
        }
        ScriptChange::Modified { structure, units } => {
            writeln!(bytes, "~ {language} {key}")?;
            (structure, units)
        }
        ScriptChange::Renamed {
            old_key,
            new_key,
            similarity_bps,
            structure,
            units,
        } => {
            writeln!(
                bytes,
                "> {language} {} -> {} (rename match {})",
                plain(old_key),
                plain(new_key),
                percent(*similarity_bps)
            )?;
            (structure, units)
        }
    };
    write_frame_event_shifts(script, &mut bytes)?;
    write_fields(structure, &mut bytes, mode, DigestStyle::Full)?;
    let mut per_unit_hint = false;
    for unit in units {
        write!(bytes, "  {} (", plain(&unit.name))?;
        match unit.verdict {
            SemanticVerdict::Added => write!(bytes, "added")?,
            SemanticVerdict::Removed => write!(bytes, "removed")?,
            SemanticVerdict::NonSemantic => write!(bytes, "non-semantic")?,
            SemanticVerdict::Changed {
                signature,
                metadata,
                body,
            } => {
                let changed = [
                    (signature, "signature"),
                    (metadata, "metadata"),
                    (body, "body"),
                ];
                write!(
                    bytes,
                    "{} changed",
                    changed
                        .into_iter()
                        .filter_map(|(yes, label)| yes.then_some(label))
                        .collect::<Vec<_>>()
                        .join(", ")
                )?;
            }
        }
        writeln!(bytes, ")")?;
        if write_inspect_hint(script, unit, &mut bytes, opts)? {
            per_unit_hint = true;
        }
        for view in &unit.views {
            let label = match view.kind {
                CodeViewKind::As => "as",
                CodeViewKind::NormalizedPcode => "normalized p-code",
                CodeViewKind::RawPcode => "raw p-code",
            };
            write!(bytes, "    {label}")?;
            if let Some(reason) = view.fallback {
                let reason = match reason {
                    FallbackReason::OldDegraded => "old body degraded",
                    FallbackReason::NewDegraded => "new body degraded",
                    FallbackReason::BothDegraded => "both bodies degraded",
                    FallbackReason::PrintPanic => "source rendering panicked",
                };
                write!(bytes, " (fallback: {reason})")?;
            }
            if let Some(bps) = view.pcode_similarity_bps {
                write!(bytes, " (p-code similarity {})", percent(bps))?;
            }
            writeln!(bytes)?;
            write_hunks(&view.hunks, &mut bytes, mode)?;
        }
    }
    Ok(ScriptBlock {
        bytes,
        per_unit_hint,
    })
}

/// The per-unit inspect hint. An ordinary semantic unit gets none — the section footer already
/// names one command — but a unit that actually fell back to p-code keeps its own line here,
/// because that is the only unit whose change the rendered text cannot show.
fn write_inspect_hint(
    script: &ScriptDiff,
    unit: &UnitDiff,
    out: &mut dyn Write,
    opts: &RenderOptions,
) -> io::Result<bool> {
    if script.language != ScriptLanguage::As3
        || !unit.views.iter().any(|view| view.fallback.is_some())
    {
        return Ok(false);
    }
    let Some(class) = unit_class(&script.key, &unit.name) else {
        return Ok(false);
    };
    let old = opts.old_label.as_deref().unwrap_or(DEFAULT_OLD_LABEL);
    writeln!(
        out,
        "    # inspect: {}",
        inspect_command(old, class, &unit.name)
    )?;
    Ok(true)
}

/// The one hint that closes `[scripts]`: a copy-pasteable command for the first changed AS3
/// method whose label can name a `pcode` selector. The new side is named too when the caller
/// passed a real path that differs from the old one.
pub(super) fn footer_tip(report: &DiffReport, opts: &RenderOptions) -> Option<String> {
    let (class, method) = report.scripts.iter().find_map(|script| {
        if script.language != ScriptLanguage::As3 {
            return None;
        }
        let units = match &script.change {
            ScriptChange::Modified { units, .. } | ScriptChange::Renamed { units, .. } => units,
            _ => return None,
        };
        units.iter().find_map(|unit| {
            unit_class(&script.key, &unit.name).map(|class| (class, unit.name.as_str()))
        })
    })?;
    let old = opts.old_label.as_deref().unwrap_or(DEFAULT_OLD_LABEL);
    let new = opts.new_label.as_deref().filter(|new| *new != old);
    let mut tip = format!(
        "# Tip: inspect bytecode with: {}",
        inspect_command(old, class, method)
    );
    if let Some(new) = new {
        tip.push_str(&format!(
            " (new side: {})",
            inspect_command(new, class, method)
        ));
    }
    Some(tip)
}

/// One copy-pasteable `pcode` command. The class and method are always double-quoted (they can
/// contain spaces), and a file argument that a shell would split or expand is single-quoted;
/// a plain file name stays bare so the common case reads as before.
pub(super) fn inspect_command(file: &str, class: &str, method: &str) -> String {
    format!(
        "lumen-swf-cli pcode {} \"{}\" --method \"{}\"",
        shell_file_arg(&plain(file)),
        plain(class),
        plain(method)
    )
}

/// The file argument as a POSIX shell literal: bare when it is a plain name, otherwise
/// single-quoted. A single quote inside cannot appear in a single-quoted string, so each one is
/// closed, emitted as `\'`, and reopened (`'it'\''s.swf'`). Double quotes are safe inside the
/// single quotes but are not themselves escaping-safe under every shell.
fn shell_file_arg(file: &str) -> String {
    let plain_name = file
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '-' | '+' | '/'));
    if plain_name {
        return file.to_owned();
    }
    format!("'{}'", file.replace('\'', "'\\''"))
}

/// The class that owns an AS3 unit: a trait label carries it in the diff key, while an
/// initializer label carries its own owner. `None` for the disambiguated labels (`#2`,
/// `"QName (trade)"`, `on(release)`) that a `pcode` selector cannot address.
fn unit_class<'a>(key: &'a str, label: &'a str) -> Option<&'a str> {
    if label.contains('#') || label.contains(" (") || label.contains("::") || label.ends_with(')') {
        return None;
    }
    Some(
        label
            .strip_suffix(" initializer")
            .map_or(key, |prefix| match prefix {
                "" => key,
                _ => prefix.strip_suffix('.').unwrap_or(key),
            }),
    )
}

fn write_fields(
    fields: &[FieldChange],
    out: &mut dyn Write,
    mode: TextMode,
    digests: DigestStyle,
) -> io::Result<()> {
    for field in fields {
        let name = plain(&field.field);
        let old = mode.field(&field.field, &field.old, digests);
        let new = mode.field(&field.field, &field.new, digests);
        // A one-sided change prints only the side that exists: an added trait, or an empty
        // `implements` list, otherwise reads as the removal of something that never existed.
        if mode.is_semantic() && field.old.is_empty() {
            writeln!(out, "+ {name}: {new}")?;
        } else if mode.is_semantic() && field.new.is_empty() {
            writeln!(out, "- {name}: {old}")?;
        } else {
            writeln!(out, "- {name}: {old}")?;
            writeln!(out, "+ {name}: {new}")?;
        }
    }
    Ok(())
}

/// The decoded image comparison of one changed bitmap, nested under its asset entry. The
/// line never repeats the encoded sizes above it; it says only what the bytes cannot: the
/// decoded dimensions, whether the pixels are identical across a re-encode, and how much of
/// the image actually changed when the sizes line up.
fn write_image(image: Option<&ImageDiff>, out: &mut dyn Write) -> io::Result<()> {
    let Some(image) = image else { return Ok(()) };
    let (old_width, old_height) = image.old_dimensions;
    let (new_width, new_height) = image.new_dimensions;
    if (old_width, old_height) != (new_width, new_height) {
        writeln!(
            out,
            "  image: {old_width}x{old_height} -> {new_width}x{new_height} (dimensions changed)"
        )?;
    } else if image.pixel_equal {
        writeln!(out, "  image: {old_width}x{old_height} (pixels identical)")?;
    } else if let (Some(changed), Some(total), Some(ratio_bps)) = (
        image.changed_pixels,
        image.total_pixels,
        image.changed_ratio_bps,
    ) {
        writeln!(
            out,
            "  image: {old_width}x{old_height} ({changed}/{total} pixels changed, {:.2}%)",
            f64::from(ratio_bps) / 100.0
        )?;
    } else {
        writeln!(out, "  image: {old_width}x{old_height}")?;
    }
    Ok(())
}

fn write_hunks(hunks: &[TextHunk], out: &mut dyn Write, mode: TextMode) -> io::Result<()> {
    for h in hunks {
        write!(
            out,
            "@@ -{},{} +{},{} @@",
            h.old_start, h.old_lines, h.new_start, h.new_lines
        )?;
        if let Some(note) = &h.header_note {
            write!(out, " {}", plain(note))?;
        }
        writeln!(out)?;
        for line in &h.lines {
            let (prefix, text) = split_line(line);
            writeln!(out, "{prefix}{}", mode.line(text))?;
        }
    }
    Ok(())
}

/// The body of an added or removed script: structure fields and unit hunks flattened into one
/// list of one-sided lines. In a semantic report the two lines that carry no information — an
/// empty `implements` value and an initializer hunk whose body is only the default
/// `() -> *` signature — are dropped, and the hunk counts are recomputed so they still
/// describe what is printed.
fn write_whole_script_hunks(
    hunks: &[TextHunk],
    out: &mut dyn Write,
    mode: TextMode,
) -> io::Result<()> {
    for hunk in hunks {
        if mode.is_semantic() && trivial_initializer(hunk) {
            continue;
        }
        let body: Vec<(char, String)> = hunk
            .lines
            .iter()
            .filter_map(|line| {
                let (prefix, text) = split_line(line);
                if mode.is_semantic()
                    && matches!(prefix, '-' | '+')
                    && text.trim_end() == "implements:"
                {
                    return None;
                }
                Some((prefix, mode.line(text)))
            })
            .collect();
        if mode.is_semantic() && body.is_empty() {
            continue;
        }
        let (old_lines, new_lines) = if mode.is_semantic() {
            line_counts(&body)
        } else {
            (hunk.old_lines, hunk.new_lines)
        };
        write!(
            out,
            "@@ -{},{} +{},{} @@",
            hunk.old_start, old_lines, hunk.new_start, new_lines
        )?;
        if let Some(note) = &hunk.header_note {
            write!(out, " {}", plain(note))?;
        }
        writeln!(out)?;
        for (prefix, text) in &body {
            writeln!(out, "{prefix}{text}")?;
        }
    }
    Ok(())
}

fn split_line(line: &DiffLine) -> (char, &str) {
    match line {
        DiffLine::Context(text) => (' ', text),
        DiffLine::Delete(text) => ('-', text),
        DiffLine::Insert(text) => ('+', text),
    }
}

/// Both sides' line counts for the lines that are actually printed; a context line counts on
/// both sides, exactly as the unified format defines it.
fn line_counts(body: &[(char, String)]) -> (usize, usize) {
    let mut old_lines = 0;
    let mut new_lines = 0;
    for (prefix, _) in body {
        match prefix {
            '-' => old_lines += 1,
            '+' => new_lines += 1,
            _ => {
                old_lines += 1;
                new_lines += 1;
            }
        }
    }
    (old_lines, new_lines)
}

/// An initializer whose hunk body is only the default `() -> *` signature repeats the class
/// name from its own header and says nothing else.
pub(super) fn trivial_initializer(hunk: &TextHunk) -> bool {
    let Some(note) = hunk.header_note.as_deref() else {
        return false;
    };
    let name = note.split(" [").next().unwrap_or_default();
    if !matches!(
        name,
        "class initializer" | "script initializer" | "instance initializer"
    ) || hunk.lines.len() != 1
    {
        return false;
    }
    let (prefix, text) = split_line(&hunk.lines[0]);
    matches!(prefix, '-' | '+')
        && matches!(
            text.trim(),
            "signature () -> * [flags 00]" | "signature () -> *"
        )
}

/// Report-driven text cleanup. `Semantic` reports drop the ABC descriptor noise from the
/// ActionScript-facing text; `Raw` — a p-code report, AS2 source, the asset hunks, and the plain
/// `write_unified` entry points — keeps every byte, so raw ABC descriptors stay reachable.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum TextMode {
    Raw,
    Semantic,
}

impl TextMode {
    pub(super) fn for_report(report: &DiffReport) -> Self {
        if report.mode == ReportMode::Semantic {
            Self::Semantic
        } else {
            Self::Raw
        }
    }

    pub(super) fn is_semantic(self) -> bool {
        self == Self::Semantic
    }

    /// One `name: value` field's value, escaped and cleaned for this mode.
    pub(super) fn field(self, name: &str, value: &str, digests: DigestStyle) -> String {
        let value = plain(value);
        let value = match self {
            Self::Raw => value.into_owned(),
            Self::Semantic => readable_field(name, &value),
        };
        match digests {
            DigestStyle::Full => value,
            DigestStyle::Short => shorten_blake3(&value),
        }
    }

    /// One line of a script or ABC hunk, escaped and cleaned for this mode.
    pub(super) fn line(self, text: &str) -> String {
        let text = plain(text);
        match self {
            Self::Raw => text.into_owned(),
            Self::Semantic => readable_line(&text),
        }
    }
}

/// A whole rendered line. A structure line is `name: value`, so the trait rule can take the
/// trait's owner from the field name; every other line gets the plain descriptor cleanup.
pub(super) fn readable_line(line: &str) -> String {
    match line.split_once(": ") {
        Some((name, value)) if trait_owner(name).is_some() => {
            format!("{name}: {}", readable_field(name, value))
        }
        _ => readable_text(line),
    }
}

/// A field value. The trait rule needs the field name, which already names the trait: the
/// repeated `QName(...)` in front of the value is exactly that name again.
fn readable_field(name: &str, value: &str) -> String {
    let value = match trait_owner(name) {
        Some(owner) => drop_owner_prefix(owner, value),
        None => value.to_owned(),
    };
    readable_text(&value)
}

/// The trait a structure field names: `trait <owner> (<kind>)`, with the owner being whatever
/// precedes the bracketed kind. `None` for anything that is not such a field.
fn trait_owner(name: &str) -> Option<&str> {
    let owner = name.strip_prefix("trait ")?.strip_suffix(')')?;
    Some(owner.rsplit_once('(')?.0.trim())
}

/// Drops the leading `QName(...)` descriptor of a trait value when it names the very trait the
/// field already names; the bracketed owner is the owned name, so the descriptor is redundant.
fn drop_owner_prefix(owner: &str, value: &str) -> String {
    let Some((end, local)) = split_qname(value) else {
        return value.to_owned();
    };
    if !owner.contains(&local) {
        return value.to_owned();
    }
    value[end..].trim_start().to_owned()
}

/// Descriptor- and signature-level cleanup shared by every semantic-mode line: a `QName(...)`
/// descriptor collapses to the plain dotted name, a protected-namespace descriptor becomes the
/// `protected` prefix the language uses, and the default trait shape (`[attributes 0]`,
/// `method` in front of the parameter list, `[flags 00]`) drops out. Anything that does not
/// match one of those shapes is left exactly as it was.
fn readable_text(text: &str) -> String {
    let text = rewrite_qnames(text);
    let text = rewrite_namespace_descriptors(&text);
    let text = text.replace(" [attributes 0]", "");
    let text = match text.strip_prefix("signature method ") {
        Some(rest) => format!("signature {rest}"),
        None => text,
    };
    text.replace(" [flags 00]", "")
}

/// Rewrites every `QName(...)` descriptor that names a plain package, private, or protected
/// member. A descriptor whose namespace does not fit one of those shapes stays verbatim rather
/// than turning into a half-plain name.
fn rewrite_qnames(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find("QName(") {
        out.push_str(&rest[..at]);
        let after = &rest[at + "QName(".len()..];
        let Some(close) = close_paren(after) else {
            out.push_str(&rest[at..]);
            return out;
        };
        match readable_qname(&after[..close]) {
            Some(name) => out.push_str(&name),
            None => {
                out.push_str("QName(");
                out.push_str(&after[..close]);
                out.push(')');
            }
        }
        rest = &after[close + 1..];
    }
    out.push_str(rest);
    out
}

/// Rewrites the protected-namespace descriptors the `QName` pass left behind: a
/// `ProtectedNamespace("pkg:Cls")` value is just the qualified class it names.
fn rewrite_namespace_descriptors(text: &str) -> String {
    const KINDS: [&str; 2] = ["ProtectedNamespace(", "StaticProtectedNs("];
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    loop {
        let hit = KINDS
            .iter()
            .filter_map(|kind| rest.find(*kind).map(|at| (at, *kind)))
            .min_by_key(|(at, _)| *at);
        let Some((at, kind)) = hit else {
            out.push_str(rest);
            return out;
        };
        out.push_str(&rest[..at]);
        let after = &rest[at + kind.len()..];
        match close_paren(after)
            .and_then(|close| unquote(after[..close].trim()).map(|name| (close, name)))
        {
            Some((close, name)) => {
                out.push_str(&name);
                rest = &after[close + 1..];
            }
            None => {
                out.push_str(kind);
                rest = after;
            }
        }
    }
}

/// The ActionScript name a `QName(...)` body stands for: `QName(PackageNamespace("a.b"),
/// "Foo")` is `a.b.Foo`, `QName(PrivateNamespace(null,"4"),"_x")` is `private _x`, and
/// `QName(ProtectedNamespace("pkg:Cls"),"x")` is `protected x`.
fn readable_qname(inner: &str) -> Option<String> {
    let (ns, name) = split_last_comma(inner)?;
    let name = unquote(name.trim())?;
    match qname_access(ns.trim())? {
        (Some(access), _) => Some(format!("{access} {name}")),
        (None, Some(package)) => Some(format!("{package}.{name}")),
        (None, None) => Some(name),
    }
}

/// How a `QName`'s namespace reads: an access keyword, a package prefix, or neither for the
/// top-level package. `None` keeps the descriptor verbatim.
fn qname_access(ns: &str) -> Option<(Option<&'static str>, Option<String>)> {
    if let Some(package) = strip_call(ns, "PackageNamespace") {
        let package = unquote(package.trim())?;
        return Some((None, (!package.is_empty()).then_some(package)));
    }
    if let Some(inner) = strip_call(ns, "PrivateNamespace") {
        let inner = inner.trim();
        return (inner == "null" || inner.starts_with("null,")).then_some((Some("private"), None));
    }
    if strip_call(ns, "ProtectedNamespace").is_some()
        || strip_call(ns, "StaticProtectedNs").is_some()
    {
        return Some((Some("protected"), None));
    }
    None
}

/// Splits a leading `QName(...)` descriptor off `text`: the byte offset just past it (and past
/// the single space that follows it) and the quoted local name inside it.
fn split_qname(text: &str) -> Option<(usize, String)> {
    let start = text.len() - text.trim_start().len();
    let rest = text[start..].strip_prefix("QName(")?;
    let close = close_paren(rest)?;
    let local = last_quoted(&rest[..close])?;
    let end = start + "QName(".len() + close + 1;
    let end = end + usize::from(text[end..].starts_with(' '));
    Some((end, local))
}

/// The byte index of the `)` closing a group whose `(` was already consumed, skipping
/// parentheses inside quoted strings and honouring backslash escapes.
fn close_paren(text: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut depth = 1usize;
    let mut quoted = false;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' if quoted => i += 1,
            b'"' => quoted = !quoted,
            b'(' if !quoted => depth += 1,
            b')' if !quoted => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// The last quoted string in `text`. It is returned raw: only plain names are ever compared, so
/// a backslash escape keeps the descriptor instead of producing a mangled name.
fn last_quoted(text: &str) -> Option<String> {
    let bytes = text.as_bytes();
    let mut quoted: Option<(usize, usize)> = None;
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] != b'"' {
            i += 1;
            continue;
        }
        let start = i + 1;
        let mut end = start;
        while end < bytes.len() && bytes[end] != b'"' {
            end += if bytes[end] == b'\\' { 2 } else { 1 };
        }
        if end >= bytes.len() {
            return None;
        }
        quoted = Some((start, end));
        i = end + 1;
    }
    let (start, end) = quoted?;
    Some(text[start..end].to_owned())
}

/// Splits at the last comma outside a quoted string.
fn split_last_comma(text: &str) -> Option<(&str, &str)> {
    let bytes = text.as_bytes();
    let mut quoted = false;
    let mut last = None;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' if quoted => i += 1,
            b'"' => quoted = !quoted,
            b',' if !quoted => last = Some(i),
            _ => {}
        }
        i += 1;
    }
    let at = last?;
    Some((&text[..at], &text[at + 1..]))
}

/// `text` as a quoted string literal, or `None` when it is not exactly one plain literal.
fn unquote(text: &str) -> Option<String> {
    let inner = text.strip_prefix('"')?.strip_suffix('"')?;
    if inner.contains(['"', '\\']) {
        return None;
    }
    Some(inner.to_owned())
}

/// The inside of `Name(inner)`, or `None` when `text` is not exactly that call.
fn strip_call<'a>(text: &'a str, name: &str) -> Option<&'a str> {
    text.strip_prefix(name)?
        .strip_prefix('(')?
        .strip_suffix(')')
}
