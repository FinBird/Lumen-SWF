//! Formatting helpers shared by the diff renderers: control-character escaping and the small
//! value shorthands (`percent`, `id`, `short_hash`).

use std::borrow::Cow;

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
