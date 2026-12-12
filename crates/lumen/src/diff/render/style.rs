//! Formatting helpers shared by the diff renderers: terminal styling, control-character
//! escaping, and the small value shorthands (`percent`, `id`, `short_hash`).

use std::borrow::Cow;
use std::io::{self, Write};

/// Whether a field's rendering keeps its whole content digest. Only the `[assets]` section
/// shortens them; every other section prints the value exactly as the report stores it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum DigestStyle {
    Full,
    Short,
}

pub(super) fn percent(bps: u16) -> String {
    format!("{}.{:02}%", bps / 100, bps % 100)
}

pub(super) fn id(id: Option<u16>) -> String {
    id.map_or_else(|| "-".into(), |id| id.to_string())
}

/// The first 12 hex digits of a content digest. A 64-character hash pushes an `[assets]` line
/// past every terminal width, and twelve are still enough to tell two assets apart; the report
/// and its JSON keep the whole digest.
pub(super) fn short_hash(hash: &str) -> String {
    hash.get(..12).unwrap_or(hash).to_owned()
}

pub(super) fn plain(s: &str) -> Cow<'_, str> {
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

/// Replaces a `blake3 <hex>` digest with its first 12 hex digits.
pub(super) fn shorten_blake3(value: &str) -> String {
    let mut out = String::with_capacity(value.len());
    let mut rest = value;
    while let Some(at) = rest.find("blake3 ") {
        out.push_str(&rest[..at + "blake3 ".len()]);
        rest = &rest[at + "blake3 ".len()..];
        let hex_len = rest.bytes().take_while(|b| b.is_ascii_hexdigit()).count();
        if hex_len >= 12 {
            out.push_str(&rest[..12]);
            rest = &rest[hex_len..];
        }
    }
    out.push_str(rest);
    out
}

/// True when the ANSI paint is on. A color choice and a terminal check decide it; while it is
/// off every helper below returns its input untouched, so a file or a pipe keeps receiving
/// exactly the bytes it always has.
#[derive(Clone, Copy)]
struct Paint {
    on: bool,
}

impl Paint {
    fn wrap(self, sgr: &str, text: &str) -> String {
        if self.on { format!("\x1b[{sgr}m{text}\x1b[0m") } else { text.to_owned() }
    }

    fn bold_cyan(self, text: &str) -> String {
        self.wrap("1;36", text)
    }

    fn green(self, text: &str) -> String {
        self.wrap("32", text)
    }

    fn red(self, text: &str) -> String {
        self.wrap("31", text)
    }

    fn cyan(self, text: &str) -> String {
        self.wrap("36", text)
    }

    fn bold_yellow(self, text: &str) -> String {
        self.wrap("1;33", text)
    }

    fn bold(self, text: &str) -> String {
        self.wrap("1", text)
    }

    fn dim(self, text: &str) -> String {
        self.wrap("2", text)
    }

    /// The style one complete line gets, or `None` for context and summary lines: those keep
    /// their exact bytes so a reader can still copy them out.
    fn line(self, line: &str) -> Option<String> {
        if !self.on || line.is_empty() {
            return None;
        }
        let trimmed = line.trim_start();
        if line.starts_with('[') && line.ends_with(']') {
            Some(self.bold_cyan(line))
        } else if line.starts_with("# Tip:") || trimmed.starts_with("# inspect:") {
            Some(self.dim(line))
        } else if line.starts_with("# Summary:") || line.starts_with("# Changes:") || line.starts_with("# Incomplete:") {
            Some(self.bold(line))
        } else if line.starts_with("@@ ") {
            Some(self.cyan(line))
        } else if line.starts_with('+') {
            Some(self.green(line))
        } else if line.starts_with('-') {
            Some(self.red(line))
        } else if line.starts_with("~ ") || line.starts_with("> ") {
            Some(self.bold_yellow(line))
        } else {
            None
        }
    }
}

/// Colors whole lines as they are written. The renderer emits every line with `writeln!`, so
/// classifying here keeps the styling out of the call sites that produce the text, and the
/// escape pair wraps the line as a whole — never the text inside it.
pub(super) struct StyledWriter<'a> {
    inner: &'a mut dyn Write,
    paint: Paint,
    pending: String,
}

impl<'a> StyledWriter<'a> {
    pub(super) fn new(inner: &'a mut dyn Write, color: bool) -> Self {
        Self { inner, paint: Paint { on: color }, pending: String::new() }
    }

    fn emit(&mut self, line: &str, terminate: bool) -> io::Result<()> {
        match self.paint.line(line) {
            Some(styled) => self.inner.write_all(styled.as_bytes())?,
            None => self.inner.write_all(line.as_bytes())?,
        }
        if terminate {
            self.inner.write_all(b"\n")?;
        }
        Ok(())
    }
}

impl Write for StyledWriter<'_> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let text = std::str::from_utf8(buf).map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err))?;
        let mut rest = text;
        while let Some(end) = rest.find('\n') {
            let mut line = std::mem::take(&mut self.pending);
            line.push_str(&rest[..end]);
            self.emit(&line, true)?;
            rest = &rest[end + 1..];
        }
        self.pending.push_str(rest);
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        if !self.pending.is_empty() {
            let line = std::mem::take(&mut self.pending);
            self.emit(&line, false)?;
        }
        self.inner.flush()
    }
}
