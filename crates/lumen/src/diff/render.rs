use std::borrow::Cow;
use std::io::{self, Write};

use serde::Serialize;

use super::{
    AbcMetaChange, AssetChange, BindingChange, CodeViewKind, DiffLine, DiffReport, FallbackReason, FieldChange, ImageDiff, ScriptChange, ScriptDiff, ScriptLanguage,
    SemanticSummary, SemanticVerdict, TextHunk, UnitDiff,
};

/// The `--format json` envelope: the version tag first, then the run's mode and whether
/// hunks were computed, the derived semantic summary, then every field of the report
/// flattened beside them. Flattening keeps the report's own field names (`summary`,
/// `header`, `swf`, `bindings`, `abc`, `assets`, `scripts`, `warnings`, `incomplete`) so
/// consumers can address parts directly.
#[derive(Serialize)]
struct JsonEnvelope<'a> {
    schema_version: u32,
    mode: super::ReportMode,
    include_hunks: bool,
    semantic_summary: SemanticSummary,
    #[serde(flatten)]
    report: &'a DiffReport,
}

pub(super) fn format_json(report: &DiffReport, out: &mut dyn Write, summary_limit: usize) -> io::Result<()> {
    let envelope = JsonEnvelope {
        schema_version: super::JSON_SCHEMA_VERSION,
        mode: report.mode,
        include_hunks: report.include_hunks,
        semantic_summary: report.semantic_summary(summary_limit),
        report,
    };
    serde_json::to_writer_pretty(&mut *out, &envelope).map_err(io::Error::other)?;
    writeln!(out)
}

pub(super) fn format_stat(report: &DiffReport, out: &mut dyn Write, summary_limit: usize) -> io::Result<()> {
    let s = &report.summary;
    writeln!(
        out,
        "# Summary: {} added, {} removed, {} modified, {} renamed, {} cosmetic suppressed, {} p-code fallbacks",
        s.added, s.removed, s.modified, s.renamed, s.cosmetic_suppressed, s.fallback_to_pcode
    )?;
    if !report.incomplete.is_empty() {
        writeln!(out, "# Incomplete: {} uncomparable script{}", report.incomplete.len(), if report.incomplete.len() == 1 { "" } else { "s" })?;
    }
    write_semantic_summary(report, summary_limit, out)
}

/// The derived semantic overview: a `# Changes` count line, then one block per non-empty
/// group with deterministic representative entries and a "... and M more" tail when capped.
fn write_semantic_summary(report: &DiffReport, limit: usize, out: &mut dyn Write) -> io::Result<()> {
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
        write!(out, "frame event {}: {} -> {}", plain(&shift.class), shift.old_frame, shift.new_frame)?;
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

pub(super) fn format_unified(report: &DiffReport, out: &mut dyn Write, summary_limit: usize) -> io::Result<()> {
    format_stat(report, out, summary_limit)?;
    if !report.header.is_empty() {
        writeln!(out, "\n[header]")?;
        write_fields(&report.header, out)?;
    }
    if !report.swf.is_empty() {
        writeln!(out, "\n[swf]")?;
        write_fields(&report.swf, out)?;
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
            BindingChange::Modified { old_target, new_target } => {
                writeln!(out, "~ {kind} {name}: {} -> {}", plain(old_target), plain(new_target))?;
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
                    writeln!(out, "+ {}: {}", plain(&field.field), plain(&field.new))?;
                }
            }
            AbcMetaChange::Removed { details } => {
                writeln!(out, "- abc {loc}")?;
                for field in details {
                    writeln!(out, "- {}: {}", plain(&field.field), plain(&field.old))?;
                }
            }
            AbcMetaChange::Modified { details } => {
                writeln!(out, "~ abc {loc}")?;
                write_fields(details, out)?;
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
                new_sha256,
                new_bytes,
            } => {
                writeln!(
                    out,
                    "+ {kind} {key} ({} bytes, sha256 {}, id {})",
                    new_bytes,
                    plain(new_sha256),
                    id(*new_id)
                )?;
            }
            AssetChange::Removed {
                old_id,
                old_sha256,
                old_bytes,
            } => {
                writeln!(
                    out,
                    "- {kind} {key} ({} bytes, sha256 {}, id {})",
                    old_bytes,
                    plain(old_sha256),
                    id(*old_id)
                )?;
            }
            AssetChange::Modified {
                old_id,
                new_id,
                old_sha256,
                new_sha256,
                old_bytes,
                new_bytes,
                details,
                text_hunks,
                image,
            } => {
                writeln!(out, "~ {kind} {key}")?;
                writeln!(out, "- {} bytes, sha256 {}, id {}", old_bytes, plain(old_sha256), id(*old_id))?;
                writeln!(out, "+ {} bytes, sha256 {}, id {}", new_bytes, plain(new_sha256), id(*new_id))?;
                write_fields(details, out)?;
                write_hunks(text_hunks, out)?;
                write_image(image.as_ref(), out)?;
            }
            AssetChange::IdShifted { old_id, new_id, sha256 } => {
                writeln!(out, "~ {kind} {key} (id {old_id} -> {new_id}, sha256 {})", plain(sha256))?;
            }
        }
    }
    if !report.scripts.is_empty() {
        writeln!(out, "\n[scripts]")?;
    }    for script in &report.scripts {
        let language = match script.language {
            ScriptLanguage::As2 => "as2",
            ScriptLanguage::As3 => "as3",
        };
        let key = plain(&script.key);
        let (structure, units) = match &script.change {
            ScriptChange::Added { hunks } => {
                writeln!(out, "+ {language} {key}")?;
                write_hunks(hunks, out)?;
                continue;
            }
            ScriptChange::Removed { hunks } => {
                writeln!(out, "- {language} {key}")?;
                write_hunks(hunks, out)?;
                continue;
            }
            ScriptChange::Modified { structure, units } => {
                writeln!(out, "~ {language} {key}")?;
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
                    out,
                    "> {language} {} -> {} (rename match {})",
                    plain(old_key),
                    plain(new_key),
                    percent(*similarity_bps)
                )?;
                (structure, units)
            }
        };
        write_frame_event_shifts(script, out)?;
        write_fields(structure, out)?;
        for unit in units {
            write!(out, "  {} (", plain(&unit.name))?;
            match unit.verdict {
                SemanticVerdict::Added => write!(out, "added")?,
                SemanticVerdict::Removed => write!(out, "removed")?,
                SemanticVerdict::CosmeticOnly => write!(out, "cosmetic")?,
                SemanticVerdict::Changed { signature, metadata, body } => {
                    let changed = [(signature, "signature"), (metadata, "metadata"), (body, "body")];
                    write!(
                        out,
                        "{} changed",
                        changed
                            .into_iter()
                            .filter_map(|(yes, label)| yes.then_some(label))
                            .collect::<Vec<_>>()
                            .join(", ")
                    )?;
                }
            }
            writeln!(out, ")")?;
            write_method_hints(&script.key, script.language, &script.change, unit, out)?;
            for view in &unit.views {
                let label = match view.kind {
                    CodeViewKind::As => "as",
                    CodeViewKind::NormalizedPcode => "normalized p-code",
                    CodeViewKind::RawPcode => "raw p-code",
                };
                write!(out, "    {label}")?;
                if let Some(reason) = view.fallback {
                    let reason = match reason {
                        FallbackReason::OldDegraded => "old body degraded",
                        FallbackReason::NewDegraded => "new body degraded",
                        FallbackReason::BothDegraded => "both bodies degraded",
                        FallbackReason::PrintPanic => "source rendering panicked",
                    };
                    write!(out, " (fallback: {reason})")?;
                }
                if let Some(bps) = view.pcode_similarity_bps {
                    write!(out, " (p-code similarity {})", percent(bps))?;
                }
                writeln!(out)?;
                write_hunks(&view.hunks, out)?;
            }
        }
    }
    if !report.incomplete.is_empty() {
        writeln!(out, "\n[incomplete]")?;
        for entry in &report.incomplete {
            let bytes = match entry.raw_bytes_differ {
                Some(true) => "raw ABC bytes differ",
                Some(false) => "raw ABC bytes identical",
                None => "raw ABC bytes unavailable on one side",
            };
            writeln!(out, "! {} {}: {} ({})", entry.side, plain(&entry.location), plain(&entry.reason), bytes)?;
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

/// For an AS3 unit whose `pcode` label is trusted to be identical (no diff-side
/// disambiguation suffix and no namespace qualifier), prints a copy-pasteable hint naming
/// the method, the class full name, and placeholder file arguments. AS1/2 units and
/// ambiguous labels get no hint rather than a misleading one.
fn write_method_hints(key: &str, language: ScriptLanguage, change: &ScriptChange, unit: &UnitDiff, out: &mut dyn Write) -> io::Result<()> {
    if language != ScriptLanguage::As3 {
        return Ok(());
    }
    let label = &unit.name;
    let ambiguous = label.contains('#') || label.contains(" (") || label.contains("::") || label.ends_with(')');
    if ambiguous {
        return Ok(());
    }
    // Initializers carry the class in their own label; trait units carry it in the diff key.
    let class = label.strip_suffix(" initializer").map_or(key, |prefix| match prefix {
        "" => key,
        _ => prefix.strip_suffix('.').unwrap_or(key),
    });
    let renamed_or_modified = matches!(change, ScriptChange::Modified { .. } | ScriptChange::Renamed { .. });
    if renamed_or_modified && !matches!(unit.verdict, SemanticVerdict::Added | SemanticVerdict::Removed) {
        writeln!(
            out,
            "    (compare with: lumen-swf-cli pcode OLD.swf \"{class}\" --method \"{label}\" and lumen-swf-cli pcode NEW.swf \"{class}\" --method \"{label}\")"
        )?;
    }
    Ok(())
}

fn write_fields(fields: &[FieldChange], out: &mut dyn Write) -> io::Result<()> {
    for field in fields {
        let name = plain(&field.field);
        writeln!(out, "- {name}: {}", plain(&field.old))?;
        writeln!(out, "+ {name}: {}", plain(&field.new))?;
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
    } else if let (Some(changed), Some(total), Some(ratio_bps)) =
        (image.changed_pixels, image.total_pixels, image.changed_ratio_bps)
    {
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

fn write_hunks(hunks: &[TextHunk], out: &mut dyn Write) -> io::Result<()> {
    for h in hunks {
        write!(out, "@@ -{},{} +{},{} @@", h.old_start, h.old_lines, h.new_start, h.new_lines)?;
        if let Some(note) = &h.header_note {
            write!(out, " {}", plain(note))?;
        }
        writeln!(out)?;
        for line in &h.lines {
            let (prefix, text) = match line {
                DiffLine::Context(text) => (' ', text),
                DiffLine::Delete(text) => ('-', text),
                DiffLine::Insert(text) => ('+', text),
            };
            writeln!(out, "{prefix}{}", plain(text))?;
        }
    }
    Ok(())
}

fn percent(bps: u16) -> String {
    format!("{}.{:02}%", bps / 100, bps % 100)
}

fn id(id: Option<u16>) -> String {
    id.map_or_else(|| "-".into(), |id| id.to_string())
}

fn plain(s: &str) -> Cow<'_, str> {
    let control = |c: char| c.is_control() && c != '\t';
    let Some(start) = s.find(control) else {
        return s.into();
    };
    let mut escaped = s[..start].to_owned();
    for c in s[start..].chars() {
        if control(c) {
            escaped.extend(c.escape_debug());
        } else {
            escaped.push(c);
        }
    }
    escaped.into()
}
