use std::borrow::Cow;
use std::io::{self, Write};

use super::{
    AbcMetaChange, AssetChange, BindingChange, BindingKind, CodeViewKind, DiffLine, DiffReport, FallbackReason, FieldChange, ScriptChange,
    ScriptLanguage, SemanticVerdict, TextHunk,
};

pub(super) fn format_stat(report: &DiffReport, out: &mut dyn Write) -> io::Result<()> {
    let s = &report.summary;
    writeln!(
        out,
        "# Summary: {} added, {} removed, {} modified, {} renamed, {} cosmetic suppressed, {} p-code fallbacks",
        s.added, s.removed, s.modified, s.renamed, s.cosmetic_suppressed, s.fallback_to_pcode
    )?;
    if !report.incomplete.is_empty() {
        writeln!(out, "# Incomplete: {} uncomparable script{}", report.incomplete.len(), if report.incomplete.len() == 1 { "" } else { "s" })?;
    }
    Ok(())
}

pub(super) fn format_unified(report: &DiffReport, out: &mut dyn Write) -> io::Result<()> {
    format_stat(report, out)?;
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
        let kind = match binding.kind {
            BindingKind::DocumentClass => "docclass",
            BindingKind::SymbolClass => "symbol",
            BindingKind::ExportAsset => "export",
        };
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
            } => {
                writeln!(out, "~ {kind} {key}")?;
                writeln!(out, "- {} bytes, sha256 {}, id {}", old_bytes, plain(old_sha256), id(*old_id))?;
                writeln!(out, "+ {} bytes, sha256 {}, id {}", new_bytes, plain(new_sha256), id(*new_id))?;
                write_fields(details, out)?;
                write_hunks(text_hunks, out)?;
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
                    "> {language} {} -> {} ({} similar)",
                    plain(old_key),
                    plain(new_key),
                    percent(*similarity_bps)
                )?;
                (structure, units)
            }
        };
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

fn write_fields(fields: &[FieldChange], out: &mut dyn Write) -> io::Result<()> {
    for field in fields {
        let name = plain(&field.field);
        writeln!(out, "- {name}: {}", plain(&field.old))?;
        writeln!(out, "+ {name}: {}", plain(&field.new))?;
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
