//! Cosmetic folding: which rendered differences do not change program behaviour.
//!
//! Every heuristic here answers one question for a single rendered line or declaration:
//! would this difference survive a re-compile of the same source? The implicit `this`
//! receiver, standalone `++`/`--` spellings, exact numeric default equivalence, instance slot
//! renumbering, and compiler position metadata are all rebuild noise; everything else is
//! semantic. The predicates are pure and symmetric, so a swapped pair folds the same way.

use std::collections::BTreeSet;

use super::*;

/// One parsed `{name} keys=[..] values=[..]` entry of the rendered trait metadata text.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct MetadataEntry<'a> {
    name: &'a str,
    keys: Vec<&'a str>,
    values: Vec<&'a str>,
}

/// Splits the rendered metadata text (joined entries of `{name} keys={keys:?} values={values:?}`)
/// into entries. List items are rendered pool strings (an escaped quoted literal, `null`, or
/// `UnknownString(N)`). Anything that does not fit that shape parses as `None`, and every
/// caller treats unparsable text as semantic.
pub(super) fn parse_metadata_entries(text: &str) -> Option<Vec<MetadataEntry<'_>>> {
    let mut entries = Vec::new();
    let mut rest = text;
    while !rest.is_empty() {
        let (name, after) = rest.split_once(" keys=[")?;
        let (keys, after) = scan_string_list(after)?;
        let after = after.strip_prefix(" values=[")?;
        let (values, after) = scan_string_list(after)?;
        entries.push(MetadataEntry { name, keys, values });
        rest = if after.is_empty() { after } else { after.strip_prefix(' ')? };
    }
    Some(entries)
}

/// Scans one rendered `Debug` string list *after its opening bracket*, returning the raw item
/// tokens and the remainder. Tokens are compared verbatim by the caller: the rendering is
/// injective (each token kind and escape is unambiguous), so raw token equality is exactly
/// parsed-value equality.
pub(super) fn scan_string_list(mut rest: &str) -> Option<(Vec<&str>, &str)> {
    let mut items = Vec::new();
    if let Some(after) = rest.strip_prefix(']') {
        return Some((items, after));
    }
    loop {
        let (item, after) = scan_pool_text(rest)?;
        items.push(item);
        if let Some(next) = after.strip_prefix(',') {
            rest = next.strip_prefix(' ')?;
        } else {
            return Some((items, after.strip_prefix(']')?));
        }
    }
}

/// Scans one rendered pool-string token: a quoted `escape_as` literal (escapes are ASCII, so
/// a byte scan cannot split a multi-byte character or miss the closing quote), the implicit
/// `null`, or `UnknownString(N)` for an out-of-bounds index.
pub(super) fn scan_pool_text(rest: &str) -> Option<(&str, &str)> {
    if let Some(after) = rest.strip_prefix('"') {
        let bytes = after.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            match bytes[i] {
                b'\\' => i += 2,
                b'"' => return Some((&rest[..i + 2], &after[i + 1..])),
                _ => i += 1,
            }
        }
        None
    } else if let Some(after) = rest.strip_prefix("null") {
        Some((&rest[..4], after))
    } else if let Some(after) = rest.strip_prefix("UnknownString(") {
        let end = after.find(')')? + 1;
        Some((&rest[..rest.len() - after.len() + end], &after[end..]))
    } else {
        None
    }
}

/// Resolves one rendered pool-string token back to its text. The rendering is two layers:
/// `escape_as` quotes every pool string (and escapes `\` and `"` inside), and the key/value
/// lists wrap those literals in `Debug` quotes. `null` decodes to the empty text. `None`
/// means the token could not be cleanly decoded, which every caller treats as semantic.
pub(super) fn unquote_pool_text(token: &str) -> Option<String> {
    if token == "null" {
        return Some(String::new());
    }
    let body = token.strip_prefix('"')?.strip_suffix('"')?;
    // A Debug-wrapped literal starts and ends with an escaped quote; the bare escape_as
    // rendering used for the entry name does not.
    let inner = if body.starts_with("\\\"") && body.ends_with("\\\"") {
        body.strip_prefix("\\\"")?.strip_suffix("\\\"")?
    } else {
        body
    };
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => match chars.next()? {
                '\\' => out.push('\\'),
                '"' => out.push('"'),
                // Any other escape cannot be inverted cheaply here.
                _ => return None,
            },
            '"' => return None,
            c => out.push(c),
        }
    }
    Some(out)
}

/// Whether two rendered trait-metadata texts differ only by compiler position noise: both
/// sides hold the same compiler-location entries (`classify_metadata`), under the same name
/// and keys, and only the value strings differ. Entry adds/removes, other names or keys,
/// mixed metadata, and unparsable text stay fully semantic. The check is a pure equality
/// comparison, so old/new results mirror.
pub(super) fn is_compiler_position_metadata_drift(old: &str, new: &str) -> bool {
    let (Some(old), Some(new)) = (parse_metadata_entries(old), parse_metadata_entries(new)) else {
        return false;
    };
    if old.len() != new.len() {
        return false;
    }
    let mut drifted = false;
    for (a, b) in old.iter().zip(&new) {
        if a.name != b.name || a.keys != b.keys {
            return false;
        }
        // Both sides agree here, so one decode per field suffices; an undecodable name or
        // key leaves the entry semantic.
        let Some(name) = unquote_pool_text(a.name) else {
            return false;
        };
        let keys: Option<Vec<String>> = a.keys.iter().map(|k| unquote_pool_text(k)).collect();
        let Some(keys) = keys else {
            return false;
        };
        let key_refs: Vec<&str> = keys.iter().map(String::as_str).collect();
        if !crate::abc::metadata::classify_metadata(&name, &key_refs).is_compiler_location() {
            return false;
        }
        drifted |= a.values != b.values;
    }
    drifted
}

/// Whether a one-sided-matched structure pair is layout noise: compiler position metadata
/// drift, an instance slot id that merely moved with the declaration order, or the same
/// exact integer default spelled in another number domain.
pub(super) fn is_cosmetic_structure_change(
    key: &str,
    old: &str,
    new: &str,
    a: Option<&PackEntry>,
    b: Option<&PackEntry>,
) -> bool {
    if key.ends_with(" metadata") && is_compiler_position_metadata_drift(old, new) {
        return true;
    }
    let is_instance_slot = a.is_some_and(|pack| pack.instance_slot_keys.contains(key))
        && b.is_some_and(|pack| pack.instance_slot_keys.contains(key));
    if is_instance_slot && is_slot_renumber_only(old, new) {
        return true;
    }
    is_numeric_default_equiv(old, new, is_instance_slot)
}

/// Two rendered slot/const diagnostics whose initializer is the same integer value written
/// in two number domains (`double(<bits>)` vs `Integer(...)`/`UInteger(...)`), with an
/// identical declared type. A non-integral, negative zero, NaN, or inexact `double` never
/// matches, so a real default change still surfaces. `allow_slot_renumber` lets an instance
/// field whose automatic id moved in the same edit still fold; a missing id on either side,
/// or a static/script slot (where the id is part of the layout contract), never does.
pub(super) fn is_numeric_default_equiv(old: &str, new: &str, allow_slot_renumber: bool) -> bool {
    let (Some((old_prefix, old_value)), Some((new_prefix, new_value))) =
        (old.rsplit_once(" = "), new.rsplit_once(" = "))
    else {
        return false;
    };
    if old_prefix != new_prefix {
        return false;
    }
    let (old_token, old_slot) = split_slot_suffix(old_value);
    let (new_token, new_slot) = split_slot_suffix(new_value);
    if old_slot != new_slot {
        let both_carry_ids = old_slot.is_some() && new_slot.is_some();
        if !(allow_slot_renumber && both_carry_ids) {
            return false;
        }
    }
    match (integer_value(old_token), integer_value(new_token)) {
        (Some(a), Some(b)) => a == b,
        _ => false,
    }
}

pub(super) fn split_slot_suffix(value: &str) -> (&str, Option<&str>) {
    match value.rsplit_once(" [slot ") {
        Some((head, tail))
            if tail
                .strip_suffix(']')
                .is_some_and(|digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())) =>
        {
            (head, Some(tail))
        }
        _ => (value, None),
    }
}

/// The exact integer a rendered default token denotes, when it denotes one: integer-pool
/// literals directly, and finite integral `double` bit patterns that round-trip through f64.
pub(super) fn integer_value(token: &str) -> Option<i128> {
    if let Some(inner) = token.strip_prefix("Integer(").and_then(|rest| rest.strip_suffix(')')) {
        return inner.parse::<i64>().ok().map(i128::from);
    }
    if let Some(inner) = token.strip_prefix("UInteger(").and_then(|rest| rest.strip_suffix(')')) {
        return inner.parse::<u64>().ok().map(i128::from);
    }
    let inner = token.strip_prefix("double(")?.strip_suffix(')')?;
    let bits = u64::from_str_radix(inner, 16).ok()?;
    let value = f64::from_bits(bits);
    if !value.is_finite() || value.fract() != 0.0 || (value == 0.0 && value.is_sign_negative()) {
        return None;
    }
    if value < i64::MIN as f64 || value > i64::MAX as f64 {
        return None;
    }
    let exact = value as i128;
    ((exact as f64) == value).then_some(exact)
}

/// Two rendered slot diagnostics that differ only by their trailing ` [slot N]` id: the
/// surrounding type/default text is identical and both sides carry an id, but the ids
/// differ. A missing id (one side has no `[slot ...]` suffix) is a real layout difference.
pub(super) fn is_slot_renumber_only(old: &str, new: &str) -> bool {
    let (old_prefix, Some(old_id)) = split_slot_suffix(old) else {
        return false;
    };
    let (new_prefix, Some(new_id)) = split_slot_suffix(new) else {
        return false;
    };
    old_prefix == new_prefix && old_id != new_id
}

pub(super) fn equivalent(a: &Unit<'_>, b: &Unit<'_>, ast_healthy: bool, normalized: Option<bool>) -> bool {
    if normalized == Some(false) || (normalized.is_none() && a.code.normalized == b.code.normalized) {
        return true;
    }
    if !ast_healthy
        || (a.source(false) != b.source(false)
            && !as_lines_eq_ignoring_this(
                a.signature,
                b.signature,
                a.source(false),
                b.source(false),
            ))
    {
        return false;
    }
    structural_eq(&a.code.normalized, &b.code.normalized)
}

/// Identifiers a method body declares locally: `var` bindings and every quoted parameter
/// name of the rendered signature (`("a": QName(...), "state": QName(...))`). Locals the
/// decompiler generates are `local<N>` and `param<N>`; the stripper keeps those names
/// untouched without listing them here.
pub(super) fn declared_identifiers(signature: &str, lines: &[String]) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    // Parameter names are every `"<ident>":` in the signature (after the first one, the
    // following parameters are preceded by `, ` rather than `(`, so the scan is quote-based).
    let mut offset = 0;
    while let Some(index) = signature[offset..].find('"') {
        let start = offset + index;
        let after = &signature[start + 1..];
        let Some(end) = after.find('"') else {
            break;
        };
        let ident = &after[..end];
        let tail = after[end + 1..].trim_start();
        if tail.starts_with(':') && is_plain_identifier(ident) {
            names.insert(ident.to_owned());
        }
        offset = start + 1;
    }
    for line in lines {
        let mut rest = line.as_str();
        let mut previous: Option<char> = None;
        while let Some(ch) = rest.chars().next() {
            if rest.starts_with("//") || rest.starts_with("/*") {
                break;
            }
            if matches!(ch, '\'' | '"' | '§') {
                let mut escaped = false;
                let len = rest
                    .char_indices()
                    .skip(1)
                    .find_map(|(index, c)| {
                        let end = !escaped && c == ch;
                        escaped = !escaped && c == '\\';
                        end.then_some(index + c.len_utf8())
                    })
                    .unwrap_or(rest.len());
                rest = &rest[len..];
                previous = Some(ch);
                continue;
            }
            if ch.is_alphanumeric() || matches!(ch, '_' | '$') {
                let len = identifier_prefix(rest).len();
                let word = &rest[..len];
                let after = &rest[len..];
                let starts_token =
                    previous.is_none_or(|c| !(c.is_alphanumeric() || matches!(c, '_' | '$')));
                if word == "var" && starts_token {
                    let ident = identifier_prefix(after.trim_start());
                    if !ident.is_empty() {
                        names.insert(ident.to_owned());
                    }
                }
                rest = after;
                previous = word.chars().last();
                continue;
            }
            rest = &rest[ch.len_utf8()..];
            if !ch.is_whitespace() {
                previous = Some(ch);
            }
        }
    }
    names
}

pub(super) fn identifier_prefix(text: &str) -> &str {
    text.find(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '$')))
        .map_or(text, |index| &text[..index])
}

pub(super) fn is_plain_identifier(text: &str) -> bool {
    !text.is_empty() && text.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '$'))
}

pub(super) fn is_generated_local(name: &str) -> bool {
    let digits = |suffix: &str| !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit());
    ["local", "param"]
        .iter()
        .any(|prefix| name.strip_prefix(prefix).is_some_and(digits))
}

/// Rewrites one rendered AS3 line for the implicit receiver: `this.<member>` becomes
/// `<member>` when the member is not a declared local or parameter (a shadowed name would
/// change meaning). String literals, comments, and `obj.this` are untouched, so the rewrite
/// stays textual, symmetric, and blind to formatting.
pub(super) fn strip_implicit_this(line: &str, shadowed: &BTreeSet<String>) -> String {
    let mut out = String::with_capacity(line.len());
    let mut rest = line;
    let mut previous: Option<char> = None;
    let mut block_comment = false;
    while let Some(ch) = rest.chars().next() {
        if block_comment {
            let len = rest.find("*/").map_or(rest.len(), |index| index + 2);
            out.push_str(&rest[..len]);
            block_comment = len == rest.len();
            rest = &rest[len..];
            continue;
        }
        if rest.starts_with("//") {
            out.push_str(rest);
            break;
        }
        if rest.starts_with("/*") {
            out.push_str("/*");
            rest = &rest[2..];
            block_comment = true;
            continue;
        }
        if matches!(ch, '\'' | '"' | '§') {
            let mut escaped = false;
            let len = rest
                .char_indices()
                .skip(1)
                .find_map(|(index, c)| {
                    let end = !escaped && c == ch;
                    escaped = !escaped && c == '\\';
                    end.then_some(index + c.len_utf8())
                })
                .unwrap_or(rest.len());
            out.push_str(&rest[..len]);
            rest = &rest[len..];
            previous = Some(ch);
            continue;
        }
        if ch.is_alphanumeric() || matches!(ch, '_' | '$') {
            let len = identifier_prefix(rest).len();
            let word = &rest[..len];
            let after = &rest[len..];
            if word == "this" && previous != Some('.') {
                if let Some(after_dot) = after.strip_prefix('.') {
                    let ident_len = identifier_prefix(after_dot).len();
                    let ident = &after_dot[..ident_len];
                    if !ident.is_empty() && !is_generated_local(ident) && !shadowed.contains(ident) {
                        out.push_str(ident);
                        rest = &after_dot[ident_len..];
                        previous = ident.chars().last();
                        continue;
                    }
                }
            }
            out.push_str(word);
            rest = after;
            previous = word.chars().last().or(Some(ch));
            continue;
        }
        out.push(ch);
        rest = &rest[ch.len_utf8()..];
        if !ch.is_whitespace() {
            previous = Some(ch);
        }
    }
    out
}

/// The comparison keys of one rendered view: the implicit receiver folded and every
/// standalone update spelled as its canonical marker. Used only as alignment keys, never as
/// output text.
pub(super) fn canonical_lines(lines: &[String], shadowed: &BTreeSet<String>) -> Vec<String> {
    lines
        .iter()
        .map(|line| canonicalize_update(&strip_implicit_this(line, shadowed)))
        .collect()
}

/// Symmetric AST-text equality modulo the implicit receiver. Declared locals/parameters are
/// collected from both signatures and both bodies, so a name that is shadowed anywhere is
/// never stripped.
///
/// Standalone `++x`/`x++`/`--x`/`x--`/`x += 1`/`x = x + 1` statements are canonicalized so
/// their prefix/postfix/compound spellings compare equal **at the same position**. The
/// comparison stays positional: that is what proves the bytecode order is unchanged (a
/// statement moved across a branch is a real difference, not cosmetic noise).
pub(super) fn as_lines_eq_ignoring_this(a_signature: &str, b_signature: &str, a: &[String], b: &[String]) -> bool {
    if a.len() != b.len() || a.is_empty() {
        return false;
    }
    let mut shadowed = declared_identifiers(a_signature, a);
    shadowed.extend(declared_identifiers(b_signature, b));
    a.iter().zip(b).all(|(left, right)| {
        canonicalize_update(&strip_implicit_this(left, &shadowed))
            == canonicalize_update(&strip_implicit_this(right, &shadowed))
    })
}

/// Rewrites a standalone update statement to an order-independent marker:
/// `++x;`, `x++;`, `x += 1;`, `x = x + 1;` -> `inc(x)`; the decrement forms -> `dec(x)`.
/// Every other line is returned unchanged (including `y = x++;`, `if (x--)`, and indexed or
/// called l-values), so a value-consuming update is never folded.
pub(super) fn canonicalize_update(line: &str) -> String {
    const MARK: char = '\u{1}';
    let indent_len = line.len() - line.trim_start().len();
    let indent = &line[..indent_len];
    let Some(inner) = line.trim_start().strip_suffix(';') else {
        return line.to_owned();
    };
    let inner = inner.trim();
    let marker = |kind: &str, lhs: &str| format!("{indent}{MARK}{kind}({lhs});");
    let inc = |lhs: &str| pure_lvalue(lhs).then(|| marker("inc", lhs));
    let dec = |lhs: &str| pure_lvalue(lhs).then(|| marker("dec", lhs));
    if let Some(lhs) = inner.strip_prefix("--").map(str::trim) {
        if let Some(canonical) = dec(lhs) {
            return canonical;
        }
    }
    if let Some(lhs) = inner.strip_suffix("--").map(str::trim) {
        if let Some(canonical) = dec(lhs) {
            return canonical;
        }
    }
    if let Some(lhs) = inner.strip_prefix("++").map(str::trim) {
        if let Some(canonical) = inc(lhs) {
            return canonical;
        }
    }
    if let Some(lhs) = inner.strip_suffix("++").map(str::trim) {
        if let Some(canonical) = inc(lhs) {
            return canonical;
        }
    }
    if let Some(lhs) = inner.strip_suffix("-= 1").map(str::trim) {
        if let Some(canonical) = dec(lhs) {
            return canonical;
        }
    }
    if let Some(lhs) = inner.strip_suffix("+= 1").map(str::trim) {
        if let Some(canonical) = inc(lhs) {
            return canonical;
        }
    }
    if let Some((left, right)) = inner.split_once(" = ") {
        let left = left.trim();
        if !pure_lvalue(left) {
            return line.to_owned();
        }
        let right = right.trim();
        if right.strip_suffix(" - 1").map(str::trim) == Some(left) {
            return marker("dec", left);
        }
        if right.strip_suffix(" + 1").map(str::trim) == Some(left) {
            return marker("inc", left);
        }
    }
    line.to_owned()
}

/// A plain member chain (`x`, `this.x`, `a.b.c`) that can be updated without a call or an
/// index expression: the only shapes whose prefix/postfix/compound spellings are the same
/// operation.
pub(super) fn pure_lvalue(text: &str) -> bool {
    !text.is_empty()
        && text.split('.').all(|part| {
            let mut chars = part.chars();
            let starts = chars
                .next()
                .is_some_and(|c| c.is_alphabetic() || matches!(c, '_' | '$'));
            starts && chars.all(|c| c.is_alphanumeric() || matches!(c, '_' | '$'))
        })
}

pub(super) fn structural_eq(a_lines: &[String], b_lines: &[String]) -> bool {
    fn is_non_catch_structural(line: &str) -> bool {
        line.starts_with("scope ")
            || line.starts_with("activation ")
            || line.starts_with("referenced method ")
            || line.starts_with("callstatic ")
            || line.starts_with("getslot ")
            || line.starts_with("setslot ")
            || line.starts_with("getglobalslot ")
            || line.starts_with("setglobalslot ")
            || line.starts_with("callmethod ")
            || line.starts_with("ConstantPool ")
            || line.starts_with("Unknown(")
            || line.starts_with("; undecoded bytecode")
            || line.contains("UnknownString(")
            || line.starts_with("Jump invalid-")
            || line.starts_with("If invalid-")
    }

    if !a_lines
        .iter()
        .filter(|l| is_non_catch_structural(l))
        .eq(b_lines.iter().filter(|l| is_non_catch_structural(l)))
    {
        return false;
    }

    // Gap 3.8: canonicalize `L<id>` tokens across `catch` lines so pure label renumbering
    // (`L0 -> L1`) does not break AST equivalence, while semantic changes to catch count,
    // type, var, or relative label topology are still caught.
    fn canonical_catches(lines: &[String]) -> Vec<String> {
        let mut label_map: std::collections::HashMap<&str, usize> = std::collections::HashMap::new();
        let mut out = Vec::new();
        for line in lines {
            if !line.starts_with("catch ") {
                continue;
            }
            let mut canon = String::with_capacity(line.len());
            for (i, tok) in line.split(' ').enumerate() {
                if i > 0 {
                    canon.push(' ');
                }
                if let Some(rest) = tok.strip_prefix('L') {
                    if !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()) {
                        let next = label_map.len();
                        let id = *label_map.entry(tok).or_insert(next);
                        canon.push('C');
                        canon.push_str(&id.to_string());
                        continue;
                    }
                }
                canon.push_str(tok);
            }
            out.push(canon);
        }
        out
    }

    canonical_catches(a_lines) == canonical_catches(b_lines)
}

#[cfg(test)]
mod cosmetic_tests {
    use std::collections::BTreeSet;

    use super::{as_lines_eq_ignoring_this, canonical_lines, diff_lines_by_key, is_slot_renumber_only};
    use crate::diff::DiffLine;

    fn lines(values: &[&str]) -> Vec<String> {
        values.iter().copied().map(str::to_owned).collect()
    }

    fn eq(one: &[&str], two: &[&str]) -> bool {
        as_lines_eq_ignoring_this("", "", &lines(one), &lines(two))
    }

    fn eq_sig(signature: &str, one: &[&str], two: &[&str]) -> bool {
        as_lines_eq_ignoring_this(signature, signature, &lines(one), &lines(two))
    }

    #[test]
    fn implicit_and_explicit_receivers_compare_equal() {
        assert!(eq(&["return audioPlayer;"], &["return this.audioPlayer;"]));
        assert!(eq(
            &["this._state = CombatStates.WAITING_CALL;"],
            &["_state = CombatStates.WAITING_CALL;"],
        ));
        assert!(eq(
            &["this._openCombatData.handler.call(this.resultInfo.finished);"],
            &["_openCombatData.handler.call(resultInfo.finished);"],
        ));
    }

    #[test]
    fn receiver_rewrite_is_symmetric() {
        let explicit = ["this.cache.put(this.key, this.value);"];
        let implicit = ["cache.put(key, value);"];
        assert!(eq(&explicit, &implicit));
        assert!(eq(&implicit, &explicit));
        assert!(!eq(&explicit, &["cache.put(otherKey, value);"]));
    }

    #[test]
    fn shadowed_or_generated_names_keep_the_receiver() {
        // A parameter named like the field: `this.state` means the field and `state` the
        // parameter, so the receiver must not be stripped.
        let single =
            "method [attributes 0] \"demo:Demo/run\" (\"state\": QName(PackageNamespace(\"\"),\"String\")) -> * [flags 08]";
        assert!(!eq_sig(single, &["return this.state;"], &["return state;"]), "a shadowed field name cannot be folded");

        // Every parameter in a multi-parameter signature shadows, not just the first.
        let multi = "method [attributes 0] \"demo:Demo/run\" (\"a\": QName(PackageNamespace(\"\"),\"int\"), \"state\": QName(PackageNamespace(\"\"),\"String\")) -> * [flags 08]";
        assert!(!eq_sig(multi, &["return this.state;"], &["return state;"]), "the second parameter must shadow too");
        // A member no parameter names still folds.
        assert!(eq_sig(multi, &["return this.alpha;"], &["return alpha;"]));

        // Generated locals are always local<N>; keep them as written.
        assert!(!eq(&["return this.local0;"], &["return local0;"]));
    }

    #[test]
    fn strings_comments_and_member_chains_are_untouched() {
        assert!(!eq(&["trace(\"this.value\");"], &["trace(\"value\");"]));
        assert!(!eq(&["// this.value stays"], &["// value stays"]));
        assert!(!eq(&["obj.this.value;"], &["obj.value;"]));
    }

    #[test]
    fn var_declarations_shadow_members_with_token_boundaries() {
        assert!(!eq(
            &["var state:String;", "return this.state;"],
            &["var state:String;", "return state;"],
        ));
        // `myvar` is not a `var` declaration; it must not shadow the field.
        assert!(eq(&["myvar(state);", "return this.state;"], &["myvar(state);", "return state;"]));
        // A `var` inside a string is not a declaration either.
        assert!(eq(
            &["trace(\"var state\");", "return this.state;"],
            &["trace(\"var state\");", "return state;"],
        ));
    }

    #[test]
    fn different_line_counts_are_not_equivalent() {
        assert!(!eq(&["return this.a;"], &["return a;", "return b;"]));
        assert!(!eq(&[], &[]));
    }

    #[test]
    fn slot_renumbering_is_layout_noise_only() {
        assert!(is_slot_renumber_only(
            "QName(PrivateNamespace(null,\"4\"),\"_combatData\") slot [attributes 0] QName(...CombatData) [slot 10]",
            "QName(PrivateNamespace(null,\"4\"),\"_combatData\") slot [attributes 0] QName(...CombatData) [slot 13]",
        ));
        // Same id is not a renumbering (and would have compared equal already).
        assert!(!is_slot_renumber_only("QName(Pkg,\"Object\") [slot 10]", "QName(Pkg,\"Object\") [slot 10]"));
        // Different payload text is a real change, even if both carry ids.
        assert!(!is_slot_renumber_only(
            "QName(PackageNamespace(\"\"),\"Object\") [slot 7]",
            "QName(PackageNamespace(\"\"),\"String\") [slot 9]",
        ));
        // A missing id on either side is a real layout difference.
        assert!(!is_slot_renumber_only("no layout", "[slot 9]"));
        assert!(!is_slot_renumber_only("[slot 7]", "no layout"));
    }

    #[test]
    fn canonical_keys_fold_in_hunk_noise_but_keep_real_edits() {
        let old = lines(&["  if (x.id == _data.id) {", "    effectnm = effectnm - 1;", "  }"]);
        let new = lines(&[
            "  if (x.id == this._data.id) {",
            "    --this.effectnm;",
            "    trace(1);",
            "  }",
        ]);
        let shadowed = BTreeSet::new();
        let old_keys = canonical_lines(&old, &shadowed);
        let new_keys = canonical_lines(&new, &shadowed);
        let hunks = diff_lines_by_key(&old, &new, &old_keys, &new_keys, 0, None);
        let shown: Vec<_> = hunks.iter().flat_map(|hunk| &hunk.lines).collect();
        // Only the inserted statement survives; the receiver and update spellings are context.
        assert_eq!(shown.len(), 1, "{hunks:?}");
        assert!(
            matches!(shown[0], DiffLine::Insert(text) if text.contains("trace(1)")),
            "{hunks:?}"
        );
    }
}

#[cfg(test)]
mod numeric_and_update_tests {
    use super::{as_lines_eq_ignoring_this, canonicalize_update, is_numeric_default_equiv};

    fn lines(values: &[&str]) -> Vec<String> {
        values.iter().copied().map(str::to_owned).collect()
    }

    #[test]
    fn standalone_updates_fold_at_the_same_position_and_reject_reordering() {
        let eq = |one: &[&str], two: &[&str]| {
            as_lines_eq_ignoring_this("", "", &lines(one), &lines(two))
        };
        // Same statement position, different update spelling: the bytecode order is unchanged.
        assert!(eq(
            &["effectnm = effectnm - 1;", "if(this.effectnm <= 0)"],
            &["--this.effectnm;", "if(this.effectnm <= 0)"],
        ));
        assert!(eq(
            &["   this.totalCount = this.totalCount - 1;", "if(this.totalCount == 0)"],
            &["   --this.totalCount;", "if(this.totalCount == 0)"],
        ));
        // A moved update changes execution order: it stays a real difference.
        assert!(!eq(&["--x;", "if(x <= 0)"], &["if(x <= 0)", "--x;"]));
        // A different target, a different magnitude, or an added update stays real.
        assert!(!eq(&["x = x - 1;"], &["--y;"]));
        assert!(!eq(&["x = x - 2;"], &["--x;"]));
        assert!(!eq(&["--x;", "return;"], &["return;"]));
        // Value-consuming updates are not standalone statements.
        assert!(!eq(&["if(--x <= 0)"], &["if(x-- <= 0)"]));
        assert!(!eq(&["y = x++;"], &["y = ++x;"]));
        assert!(!eq(&["arr[i]++;", "return;"], &["--arr[i];", "return;"]));
    }

    #[test]
    fn update_spellings_canonicalize_to_the_same_marker() {
        for spelling in ["--this.effectnm;", "this.effectnm--;", "this.effectnm -= 1;", "this.effectnm = this.effectnm - 1;"] {
            assert_eq!(
                canonicalize_update(&super::strip_implicit_this(spelling, &Default::default())),
                "\u{1}dec(effectnm);",
                "{spelling}"
            );
        }
        for spelling in ["++this.totalCount;", "this.totalCount++;", "this.totalCount += 1;", "this.totalCount = this.totalCount + 1;"] {
            assert_eq!(
                canonicalize_update(&super::strip_implicit_this(spelling, &Default::default())),
                "\u{1}inc(totalCount);",
                "{spelling}"
            );
        }
        assert_eq!(canonicalize_update("x = y - 1;"), "x = y - 1;");
        assert_eq!(canonicalize_update("x = x - 1"), "x = x - 1");
    }

    #[test]
    fn exact_integral_double_matches_the_integer_pool() {
        let prefix = "QName(PrivateNamespace(null,\"4\"),\"ballId\") slot [attributes 0] QName(PackageNamespace(\"\"),\"int\")";
        let as_double = format!("{prefix} = double({:016x}) [slot 5]", 17039362.0f64.to_bits());
        let as_int = format!("{prefix} = Integer(17039362) [slot 5]");
        assert!(is_numeric_default_equiv(&as_double, &as_int, false));
        assert!(is_numeric_default_equiv(&as_int, &as_double, false));

        let non_integral = format!("{prefix} = double({:016x}) [slot 5]", 1.5f64.to_bits());
        assert!(!is_numeric_default_equiv(&non_integral, &as_int, false));
        let negative_zero = format!("{prefix} = double({:016x}) [slot 5]", (-0.0f64).to_bits());
        let zero = format!("{prefix} = Integer(0) [slot 5]");
        assert!(!is_numeric_default_equiv(&negative_zero, &zero, false));
        // A different declared type (even with the same value) is a real layout change.
        let other_type = "QName(PrivateNamespace(null,\"4\"),\"ballId\") slot [attributes 0] QName(PackageNamespace(\"\"),\"Number\")";
        let as_number = format!("{other_type} = Integer(17039362) [slot 5]");
        assert!(!is_numeric_default_equiv(&as_number, &as_int, false));
        // Different slot ids alone are not folded unless the caller allows an instance renumber.
        let other_slot = format!("{prefix} = Integer(17039362) [slot 6]");
        assert!(!is_numeric_default_equiv(&other_slot, &as_int, false));
        assert!(is_numeric_default_equiv(&other_slot, &as_int, true), "combined instance renumber");
        // A missing id on either side is a real layout difference, even for an instance slot.
        let no_slot = format!("{prefix} = Integer(17039362)");
        assert!(!is_numeric_default_equiv(&no_slot, &as_int, true));
        // Different values stay real.
        let other_value = format!("{prefix} = Integer(17039363) [slot 5]");
        assert!(!is_numeric_default_equiv(&other_value, &as_int, false));
    }
}
