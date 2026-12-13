//! Script-text lexing for the secondary alignment pass: generated register names (`local<N>`)
//! are erased into comparison keys so the line differ can realign a whole-body renumbering.
//!
//! Only the lexical primitives the mask needs live here; `normalize` keeps the display and
//! structure normalization heuristics and reuses [`identifier_prefix`] from this module.

/// The leading identifier of `text`: every alphanumeric, `_`, or `$` character up to the first
/// other character.
pub(super) fn identifier_prefix(text: &str) -> &str {
    text.find(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '$')))
        .map_or(text, |index| &text[..index])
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

impl crate::diff::line_diff::LocalRegisterMask for LocalMasker {
    fn mask_line(&mut self, line: &str) -> Option<(String, Vec<u32>)> {
        self.line(line)
    }
}

/// The secondary-alignment masks of the AS3 semantic view: generated `local<N>` registers
/// erased, block-comment state carried across lines. Handed to `diff_lines_by_key` so the
/// line differ can realign generated-name renumbering without knowing AS3 lexing itself.
pub(in crate::diff) fn local_register_mask() -> Box<dyn crate::diff::line_diff::LocalRegisterMask> {
    Box::new(LocalMasker::default())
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
                    if let Some(digits) = word.strip_prefix("local").filter(|suffix| {
                        !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit())
                    }) {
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
