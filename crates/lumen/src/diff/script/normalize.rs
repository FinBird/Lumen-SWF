//! Display and structure normalization: which rendered differences do not change program
//! behaviour.
//!
//! Every heuristic here answers one question for a single rendered line or declaration:
//! would this difference survive a re-compile of the same source? The implicit `this`
//! receiver, standalone `++`/`--` spellings, exact numeric default equivalence, instance slot
//! renumbering, and compiler position metadata are all rebuild noise; everything else is
//! semantic. The predicates and the canonical forms are pure and symmetric, so a swapped pair
//! normalizes the same way. This is the AS3 counterpart of `pcode_norm`, which normalizes the
//! p-code views.

use std::collections::BTreeSet;

use super::*;

/// Whether a one-sided-matched structure pair is layout noise: compiler position metadata
/// drift, an instance slot id that merely moved with the declaration order, or the same
/// exact integer default spelled in another number domain.
pub(super) fn is_non_semantic_structure_change(
    key: &str,
    old: &str,
    new: &str,
    a: Option<&PackEntry>,
    b: Option<&PackEntry>,
) -> bool {
    if key.ends_with(" metadata") {
        let semantic = |pack: Option<&PackEntry>| {
            pack.and_then(|pack| pack.structure_drift_key.get(key))
                .cloned()
                .unwrap_or_default()
        };
        // A one-sided entry never reaches here (`old.zip(new)` is required), so both packs
        // carry the same field. Equal semantic halves mean only position markers moved.
        if semantic(a) == semantic(b) {
            return true;
        }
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

/// Identifiers a method body declares locally: every quoted parameter name of the rendered
/// signature (`("a": QName(...), "state": QName(...))`), `var`/`const` bindings (including the
/// second and later declarators of `var a, b`), `catch` bindings, and the parameters of nested
/// `function` literals. Locals the decompiler generates are `local<N>` and `param<N>`; the
/// stripper keeps those names untouched without listing them here.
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
    let mut in_block_comment = false;
    for line in lines {
        scan_declarations(line, &mut in_block_comment, &mut names);
    }
    names
}

/// Adds the local bindings one rendered line introduces. Only keywords at a token boundary
/// count, so `myvar(...)` and a `var` inside a string are not declarations. Block comment
/// state is carried across lines, so a declaration inside a `/* ... */` span is not counted.
fn scan_declarations(line: &str, in_block_comment: &mut bool, names: &mut BTreeSet<String>) {
    let mut rest = line;
    let mut previous: Option<char> = None;
    while let Some(ch) = rest.chars().next() {
        if *in_block_comment {
            match rest.find("*/") {
                Some(at) => {
                    rest = &rest[at + 2..];
                    *in_block_comment = false;
                }
                None => return,
            }
            continue;
        }
        if rest.starts_with("//") {
            return;
        }
        if rest.starts_with("/*") {
            *in_block_comment = true;
            rest = &rest[2..];
            continue;
        }
        if matches!(ch, '\'' | '"' | '§') {
            rest = skip_quoted(rest);
            previous = Some(ch);
            continue;
        }
        if ch.is_alphanumeric() || matches!(ch, '_' | '$') {
            let len = identifier_prefix(rest).len();
            let word = &rest[..len];
            let after = &rest[len..];
            let starts_token =
                previous.is_none_or(|c| !(c.is_alphanumeric() || matches!(c, '_' | '$')));
            if starts_token {
                match word {
                    "var" | "const" => {
                        rest = collect_declarators(after, in_block_comment, names);
                        previous = Some(';');
                        continue;
                    }
                    "catch" => {
                        rest = collect_catch_binding(after, names);
                        previous = Some(')');
                        continue;
                    }
                    "function" => {
                        rest = collect_function_params(after, in_block_comment, names);
                        previous = Some(')');
                        continue;
                    }
                    _ => {}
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

/// The remainder after a quoted literal that starts at `text`'s first character. The opening
/// quote may be `§` for an escaped identifier; a backslash escape keeps the closing quote from
/// ending the literal.
fn skip_quoted(text: &str) -> &str {
    let Some(quote) = text.chars().next() else { return text };
    let mut escaped = false;
    let len = text
        .char_indices()
        .skip(1)
        .find_map(|(index, c)| {
            let end = !escaped && c == quote;
            escaped = !escaped && c == '\\';
            end.then_some(index + c.len_utf8())
        })
        .unwrap_or(text.len());
    &text[len..]
}

/// A declaration starts at a token boundary and with a name character (a digit-led run is
/// not a declared name).
fn is_declaration_start(text: &str) -> bool {
    text.chars()
        .next()
        .is_some_and(|c| c.is_alphabetic() || matches!(c, '_' | '$'))
}

/// Collects the declarators of a `var`/`const` statement: a name, then an initializer/type up
/// to the next top-level comma. The declaration ends at a top-level `;`, at the `)`/`}` of the
/// construct the declaration sits in (a `for (var i = 0; ...)` header), or at the line end.
fn collect_declarators<'a>(
    text: &'a str,
    in_block_comment: &mut bool,
    names: &mut BTreeSet<String>,
) -> &'a str {
    let mut rest = text;
    loop {
        rest = rest.trim_start();
        if !is_declaration_start(rest) {
            return rest;
        }
        let ident = identifier_prefix(rest);
        names.insert(ident.to_owned());
        rest = skip_initializer(&rest[ident.len()..], in_block_comment, names);
        match rest.trim_start().strip_prefix(',') {
            Some(after_comma) => rest = after_comma,
            None => return rest,
        }
    }
}

/// Skips a declarator's type and initializer, honouring nested calls, literals, and comments,
/// and stops at a top-level `,` or at the `;`/`)`/`}` that ends the declaration. A `function`
/// literal inside the initializer (the common `var cb = function (state:String) {...}` form)
/// still declares its parameters, so its list is collected while the rest is skipped.
fn skip_initializer<'a>(
    text: &'a str,
    in_block_comment: &mut bool,
    names: &mut BTreeSet<String>,
) -> &'a str {
    let mut rest = text;
    let mut depth = 0i32;
    let mut previous: Option<char> = None;
    loop {
        if *in_block_comment {
            match rest.find("*/") {
                Some(at) => {
                    rest = &rest[at + 2..];
                    *in_block_comment = false;
                }
                None => return rest,
            }
            continue;
        }
        if rest.starts_with("//") {
            return rest;
        }
        if rest.starts_with("/*") {
            *in_block_comment = true;
            rest = &rest[2..];
            continue;
        }
        let Some(ch) = rest.chars().next() else { return rest };
        if ch.is_alphanumeric() || matches!(ch, '_' | '$') {
            let ident = identifier_prefix(rest);
            let after = &rest[ident.len()..];
            let starts_token =
                previous.is_none_or(|c| !(c.is_alphanumeric() || matches!(c, '_' | '$')));
            if ident == "function" && starts_token {
                rest = collect_function_params(after, in_block_comment, names);
                previous = Some(')');
                continue;
            }
            rest = after;
            previous = ident.chars().last();
            continue;
        }
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => {
                if depth == 0 {
                    return rest;
                }
                depth -= 1;
            }
            ',' | ';' if depth == 0 => return rest,
            '\'' | '"' | '§' => {
                rest = skip_quoted(rest);
                previous = Some(ch);
                continue;
            }
            _ => {}
        }
        rest = &rest[ch.len_utf8()..];
        if !ch.is_whitespace() {
            previous = Some(ch);
        }
    }
}

/// Collects the binding of a `catch (`clause: `catch (e:Type)` declares `e`.
fn collect_catch_binding<'a>(text: &'a str, names: &mut BTreeSet<String>) -> &'a str {
    let rest = text.trim_start();
    let Some(inner) = rest.strip_prefix('(') else { return rest };
    let binding = inner.trim_start();
    if !is_declaration_start(binding) {
        return rest;
    }
    let ident = identifier_prefix(binding);
    let tail = binding[ident.len()..].trim_start();
    if tail.starts_with(':') {
        names.insert(ident.to_owned());
    }
    binding
}

/// Collects the parameters of a nested `function` literal: an optional name, then a
/// parenthesized parameter list whose names precede their declared `:Type`.
fn collect_function_params<'a>(
    text: &'a str,
    in_block_comment: &mut bool,
    names: &mut BTreeSet<String>,
) -> &'a str {
    let mut rest = text.trim_start();
    if is_declaration_start(rest) {
        let ident = identifier_prefix(rest);
        rest = rest[ident.len()..].trim_start();
    }
    let Some(inner) = rest.strip_prefix('(') else { return rest };
    collect_parameter_list(inner, in_block_comment, names)
        .map_or(rest, |after| after)
}

/// Walks a parameter list up to its closing parenthesis and records the names that precede a
/// declared type. Nested groups (a default value's call or object literal) are skipped so only
/// depth-one names count; a `...` rest marker marks the following name as a parameter even
/// though the decompiler prints it without a type.
fn collect_parameter_list<'a>(
    text: &'a str,
    in_block_comment: &mut bool,
    names: &mut BTreeSet<String>,
) -> Option<&'a str> {
    let mut rest = text;
    let mut depth = 1i32;
    let mut at_start = true;
    while let Some(ch) = rest.chars().next() {
        if *in_block_comment {
            let at = rest.find("*/")?;
            rest = &rest[at + 2..];
            *in_block_comment = false;
            continue;
        }
        if rest.starts_with("//") {
            return None;
        }
        if rest.starts_with("/*") {
            *in_block_comment = true;
            rest = &rest[2..];
            continue;
        }
        if matches!(ch, '\'' | '"' | '§') {
            rest = skip_quoted(rest);
            at_start = false;
            continue;
        }
        if depth == 1 && at_start && (ch.is_alphabetic() || matches!(ch, '_' | '$')) {
            let ident = identifier_prefix(rest);
            let after = &rest[ident.len()..];
            let tail = after.trim_start();
            if tail.starts_with(':') {
                names.insert(ident.to_owned());
            }
            rest = after;
            at_start = false;
            continue;
        }
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => {
                depth -= 1;
                rest = &rest[ch.len_utf8()..];
                if depth == 0 {
                    return Some(rest);
                }
                at_start = false;
                continue;
            }
            ',' if depth == 1 => {
                rest = &rest[1..];
                at_start = true;
                continue;
            }
            '.' if depth == 1 && rest.starts_with("...") => {
                rest = &rest[3..];
                at_start = true;
                continue;
            }
            c if c.is_whitespace() => {
                rest = &rest[c.len_utf8()..];
                continue;
            }
            _ => {}
        }
        rest = &rest[ch.len_utf8()..];
        at_start = false;
    }
    None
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

/// One rendered line with every generated `local<N>` identifier replaced by `local#`, plus the
/// numbers in appearance order; the block-comment state carries from line to line. `None` when
/// no generated local appears outside a string literal or a comment: such a line needs no
/// register-specific alignment.
///
/// This is only a secondary alignment key, used when a whole function's registers shifted
/// (`localN` became `local(N+1)` after a temp appeared at the top of the body). A member after
/// `.` that merely happens to be named `local<N>` is left alone, and the caller still decides
/// whether the aligned pairs prove one global renumbering before folding anything.
#[derive(Default)]
pub(in crate::diff) struct LocalMasker {
    block_comment: bool,
}

impl LocalMasker {
    pub(in crate::diff) fn line(&mut self, line: &str) -> Option<(String, Vec<u32>)> {
        let mut out = String::with_capacity(line.len());
        let mut numbers = Vec::new();
        let mut rest = line;
        let mut previous: Option<char> = None;
        while let Some(ch) = rest.chars().next() {
            if self.block_comment {
                let len = rest.find("*/").map_or(rest.len(), |index| index + 2);
                out.push_str(&rest[..len]);
                self.block_comment = len == rest.len();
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
                self.block_comment = true;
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
                if previous != Some('.') {
                    if let Some(digits) = word
                        .strip_prefix("local")
                        .filter(|suffix| !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit()))
                    {
                        if let Ok(number) = digits.parse::<u32>() {
                            out.push_str("local#");
                            numbers.push(number);
                            rest = after;
                            previous = Some('#');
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
        (!numbers.is_empty()).then_some((out, numbers))
    }
}

/// Implicit-receiver folding: `this.<member>` becomes `<member>` when the member is not a
/// declared local or parameter (a shadowed name would change meaning). String literals,
/// comments, and `obj.this` are untouched, so the rewrite stays textual, symmetric, and blind
/// to formatting.
///
/// The open block-comment state is carried from line to line. A rendered view is one text
/// block, so a block comment opened on one line and closed on a later one must not be re-read
/// as code in between: its text is documentation, and a `this.` inside it stays as written.
/// Callers fold a whole view with one instance; a single line is just a one-line view.
pub(super) struct LineStripper<'a> {
    shadowed: &'a BTreeSet<String>,
    block_comment: bool,
}

impl<'a> LineStripper<'a> {
    pub(super) fn new(shadowed: &'a BTreeSet<String>) -> Self {
        Self { shadowed, block_comment: false }
    }

    pub(super) fn line(&mut self, line: &str) -> String {
        let mut out = String::with_capacity(line.len());
        let mut rest = line;
        let mut previous: Option<char> = None;
        while let Some(ch) = rest.chars().next() {
            if self.block_comment {
                let len = rest.find("*/").map_or(rest.len(), |index| index + 2);
                out.push_str(&rest[..len]);
                self.block_comment = len == rest.len();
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
                self.block_comment = true;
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
                        if !ident.is_empty() && !is_generated_local(ident) && !self.shadowed.contains(ident) {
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
}

/// The comparison keys of one rendered view: the implicit receiver folded and every
/// standalone update spelled as its canonical marker. Used only as alignment keys, never as
/// output text.
pub(super) fn canonical_lines(lines: &[String], shadowed: &BTreeSet<String>) -> Vec<String> {
    let mut stripper = LineStripper::new(shadowed);
    lines
        .iter()
        .map(|line| canonicalize_update(&stripper.line(line)))
        .collect()
}

/// Symmetric AST-text equality modulo the implicit receiver. Declared locals/parameters are
/// collected from both signatures and both bodies, so a name that is shadowed anywhere is
/// never stripped.
///
/// Standalone `++x`/`x++`/`--x`/`x--`/`x += 1`/`x = x + 1` statements are canonicalized so
/// their prefix/postfix/compound spellings compare equal **at the same position**. The
/// comparison stays positional: that is what proves the bytecode order is unchanged (a
/// statement moved across a branch is a real difference, not non-semantic noise).
pub(super) fn as_lines_eq_ignoring_this(a_signature: &str, b_signature: &str, a: &[String], b: &[String]) -> bool {
    if a.len() != b.len() || a.is_empty() {
        return false;
    }
    let mut shadowed = declared_identifiers(a_signature, a);
    shadowed.extend(declared_identifiers(b_signature, b));
    let mut a_stripper = LineStripper::new(&shadowed);
    let mut b_stripper = LineStripper::new(&shadowed);
    a.iter().zip(b).all(|(left, right)| {
        canonicalize_update(&a_stripper.line(left)) == canonicalize_update(&b_stripper.line(right))
    })
}

/// The shadowed-identifier set two rendered units share: the declared locals/parameters of
/// both signatures and both bodies. Equivalence and hunk alignment fold the same spellings,
/// so both passes take this set from one computation.
pub(super) fn shared_shadowed(a_signature: &str, a: &[String], b_signature: &str, b: &[String]) -> BTreeSet<String> {
    let mut shadowed = declared_identifiers(a_signature, a);
    shadowed.extend(declared_identifiers(b_signature, b));
    shadowed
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
mod non_semantic_tests {
    use std::collections::BTreeSet;

    use super::{as_lines_eq_ignoring_this, canonical_lines, diff_lines_by_key, is_slot_renumber_only, LocalMasker};
    use crate::diff::DiffLine;

    fn lines(values: &[&str]) -> Vec<String> {
        values.iter().copied().map(str::to_owned).collect()
    }

    /// Masks one line as a one-line view.
    fn mask(line: &str) -> Option<(String, Vec<u32>)> {
        LocalMasker::default().line(line)
    }

    #[test]
    fn generated_locals_are_masked_outside_literals_comments_and_members() {
        // A plain body: every number is kept in appearance order, and the line gets one key.
        let (masked, numbers) = mask("   use(local2, local7);").expect("two generated locals");
        assert_eq!(masked, "   use(local#, local#);");
        assert_eq!(numbers, vec![2, 7]);

        // Nothing generated: the caller must not use a mask key.
        assert!(mask("   use(param1);").is_none());
        assert!(mask("   trace(\"local3\");").is_none());
        assert!(mask("   // local3 stays").is_none());
        assert!(mask("   /** local3 */").is_none());

        // A member that happens to be named `localN` is not a register.
        assert!(mask("   obj.local3;").is_none());
        // ... but a register next to one is still masked.
        let (mixed, numbers) = mask("   obj.local3 = local4;").expect("one register");
        assert_eq!(mixed, "   obj.local3 = local#;");
        assert_eq!(numbers, vec![4]);

        // A string next to a register keeps its text.
        let (quoted, numbers) = mask("   trace(\"local9\", local5);").expect("one register");
        assert_eq!(quoted, "   trace(\"local9\", local#);");
        assert_eq!(numbers, vec![5]);

        // A block comment opened on one line is documentation through the next: a `localN`
        // inside it is not a register, so neither line contributes a mask key.
        let mut masker = LocalMasker::default();
        assert!(masker.line("   /* local3 here").is_none());
        assert!(masker.line("      local4 too */").is_none());
        // After the comment closes, a register on the same line is masked again.
        let (closed, numbers) = masker.line("   /* x */ use(local6);").expect("one register");
        assert_eq!(closed, "   /* x */ use(local#);");
        assert_eq!(numbers, vec![6]);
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
    fn every_local_binding_form_shadows_members() {
        // `const` declares a local exactly as `var` does.
        assert!(!eq(
            &["const state:String = \"a\";", "return this.state;"],
            &["const state:String = \"a\";", "return state;"],
        ));
        // A `catch (`e:Type)` binding shadows.
        assert!(!eq(
            &["try {", "} catch(error:Error) {", "   return this.error;", "}"],
            &["try {", "} catch(error:Error) {", "   return error;", "}"],
        ));
        // Only a binding with a type is a catch binding.
        assert!(eq(&["catch(e);"], &["catch(e);"]));
        // The second declarator of `var a, b` shadows too.
        assert!(!eq(
            &["var first:int, state:String;", "return this.state;"],
            &["var first:int, state:String;", "return state;"],
        ));
        // An initializer containing a comma or a call does not hide the next declarator.
        assert!(!eq(
            &["var a:int = f(1, 2), state:String = g(3);", "return this.state;"],
            &["var a:int = f(1, 2), state:String = g(3);", "return state;"],
        ));
        // A nested function literal's parameter shadows inside its own body (and anywhere in
        // the unit, which is the conservative direction).
        assert!(!eq(
            &["var cb = function (state:String):void {", "   return this.state;", "};"],
            &["var cb = function (state:String):void {", "   return state;", "};"],
        ));
        // A `for (var i = 0; ...)` header declares `i`.
        assert!(!eq(
            &["for (var index:int = 0; index < 3; index++) {", "   return this.index;", "}"],
            &["for (var index:int = 0; index < 3; index++) {", "   return index;", "}"],
        ));
    }

    #[test]
    fn block_comments_keep_their_state_across_lines() {
        // Comment text is documentation and stays verbatim: a `this.` inside a multi-line
        // block comment is not an implicit receiver to fold, so a comment that differs from
        // the other side stays a real difference.
        assert!(eq(
            &["/* explain", "this.value;", "*/"],
            &["/* explain", "this.value;", "*/"],
        ));
        assert!(!eq(
            &["/* explain", "this.value;", "*/"],
            &["/* explain", "value;", "*/"],
        ));
        // A closed comment resumes normal scanning, so code after `*/` still folds.
        assert!(eq(
            &["/* note */ return this.audioPlayer;"],
            &["/* note */ return audioPlayer;"],
        ));

        // The same holds for the line-by-line key view used by alignment.
        let old = lines(&["/* note", "this.value;", "*/", "return this.audioPlayer;"]);
        let new = lines(&["/* note", "value;", "*/", "return audioPlayer;"]);
        let keys_old = super::canonical_lines(&old, &BTreeSet::new());
        let keys_new = super::canonical_lines(&new, &BTreeSet::new());
        assert_ne!(keys_old, keys_new, "{keys_old:?} vs {keys_new:?}");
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
        let hunks = diff_lines_by_key(&old, &new, &old_keys, &new_keys, 0, None, true);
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
                canonicalize_update(&super::LineStripper::new(&Default::default()).line(spelling)),
                "\u{1}dec(effectnm);",
                "{spelling}"
            );
        }
        for spelling in ["++this.totalCount;", "this.totalCount++;", "this.totalCount += 1;", "this.totalCount = this.totalCount + 1;"] {
            assert_eq!(
                canonicalize_update(&super::LineStripper::new(&Default::default()).line(spelling)),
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
