use std::collections::HashMap;

use super::{DiffLine, TextHunk};

#[derive(Clone, Copy)]
enum Edit {
    Equal,
    Delete,
    Insert,
}

// The trace stores one entry per reachable diagonal. Cap it at about 8.4 MiB (`u32` flat trace).
const MAX_DISTANCE: usize = 2048;

/// Whether the path into `diagonal` came from the layer above (a delete) rather than from
/// the diagonal to its left (an insert).
#[inline]
fn moves_down(layer: &[u32], diagonal: usize) -> bool {
    diagonal == 0 || (diagonal < layer.len() && layer[diagonal - 1] < layer[diagonal])
}

/// Start index of Myers layer `d` in the flat trace (`0 + 1 + ... + d`).
#[inline]
fn layer_offset(d: usize) -> usize {
    d * (d + 1) / 2
}

/// The `d`-th layer of the flat trace: one furthest-`x` entry per reachable diagonal.
#[inline]
fn layer(trace: &[u32], d: usize) -> &[u32] {
    let start = layer_offset(d);
    &trace[start..start + d + 1]
}

fn intern_lines(old: &[String], new: &[String]) -> (Vec<u32>, Vec<u32>) {
    let mut ids: HashMap<&str, u32> = HashMap::with_capacity(old.len() + new.len());
    let mut next_id = 0u32;
    let old_ids = intern_slice(old, &mut ids, &mut next_id);
    let new_ids = intern_slice(new, &mut ids, &mut next_id);
    (old_ids, new_ids)
}

fn intern_slice<'s>(
    lines: &'s [String],
    ids: &mut HashMap<&'s str, u32>,
    next_id: &mut u32,
) -> Vec<u32> {
    lines
        .iter()
        .map(|s| {
            *ids.entry(s.as_str()).or_insert_with(|| {
                let id = *next_id;
                *next_id += 1;
                id
            })
        })
        .collect()
}

/// Rebuild the edit script from the recorded trace. `(end_x, end_y, end_diagonal)` is the
/// point where the forward pass reached the end of both inputs; walking the layers back
/// from there recovers each step in reverse order.
fn backtrack(
    trace: &[u32],
    distance: usize,
    end_diagonal: usize,
    end_x: usize,
    end_y: usize,
) -> Vec<Edit> {
    let mut edits = Vec::with_capacity(end_x + end_y);
    let (mut x, mut y, mut diagonal) = (end_x, end_y, end_diagonal);
    for d in (0..distance).rev() {
        let prev = layer(trace, d);
        let insert = moves_down(prev, diagonal);
        let prev_diagonal = if insert { diagonal } else { diagonal - 1 };
        let prev_x = prev[prev_diagonal] as usize;
        let prev_y = prev_x + d - 2 * prev_diagonal;
        while x > prev_x && y > prev_y {
            edits.push(Edit::Equal);
            x -= 1;
            y -= 1;
        }
        edits.push(if insert { Edit::Insert } else { Edit::Delete });
        (x, y, diagonal) = (prev_x, prev_y, prev_diagonal);
    }
    edits.extend(std::iter::repeat_n(Edit::Equal, x));
    edits.reverse();
    edits
}

fn myers(old: &[u32], new: &[u32]) -> Option<Vec<Edit>> {
    let max_d = old.len().saturating_add(new.len()).min(MAX_DISTANCE);
    let mut trace: Vec<u32> = Vec::with_capacity(layer_offset(max_d.min(64) + 1));
    for distance in 0..=max_d {
        for diagonal in 0..=distance {
            let mut x = if distance > 0 {
                let prev = layer(&trace, distance - 1);
                if moves_down(prev, diagonal) {
                    prev[diagonal] as usize
                } else {
                    prev[diagonal - 1] as usize + 1
                }
            } else {
                0
            };
            let mut y = (x + distance).checked_sub(2 * diagonal).expect("valid Myers diagonal");
            while x < old.len() && y < new.len() && old[x] == new[y] {
                x += 1;
                y += 1;
            }
            if x == old.len() && y == new.len() {
                return Some(backtrack(&trace, distance, diagonal, x, y));
            }
            trace.push(x as u32);
        }
    }
    None
}

pub(super) fn diff_lines(old: &[String], new: &[String], context_lines: usize, header_note: Option<String>) -> Vec<TextHunk> {
    diff_lines_by_key(old, new, old, new, context_lines, header_note)
}

/// Like [`diff_lines`], but pairs lines on separate comparison keys. The emitted text always
/// comes from `old`/`new`; only the equality test that drives Myers sees the keys, so a
/// spelling-only rewrite (`this.x` vs `x`, `x = x - 1;` vs `--x;`) whose keys match lines up
/// as context instead of a `- / +` pair. Callers must pass exactly one key per line; equal
/// context renders the new side's spelling.
pub(super) fn diff_lines_by_key(
    old: &[String],
    new: &[String],
    old_keys: &[String],
    new_keys: &[String],
    context_lines: usize,
    header_note: Option<String>,
) -> Vec<TextHunk> {
    assert_eq!(old.len(), old_keys.len(), "one old key per old line");
    assert_eq!(new.len(), new_keys.len(), "one new key per new line");
    let (prefix, suffix) = trim_common_edges(old_keys, new_keys);
    let old_middle = &old_keys[prefix..old_keys.len() - suffix];
    let new_middle = &new_keys[prefix..new_keys.len() - suffix];
    if old_middle.is_empty() && new_middle.is_empty() {
        return Vec::new();
    }
    let (edits, header_note) = compute_middle_edits(old_middle, new_middle, header_note);
    let before = prefix.min(context_lines);
    let after = suffix.min(context_lines);
    let edits: Vec<_> = std::iter::repeat_n(Edit::Equal, before)
        .chain(edits)
        .chain(std::iter::repeat_n(Edit::Equal, after))
        .collect();
    let ranges = group_hunk_ranges(&edits, context_lines);
    build_hunks(old, new, &edits, ranges, prefix - before, header_note)
}

/// Lengths of the identical key prefix and suffix shared by both sides.
fn trim_common_edges(old_keys: &[String], new_keys: &[String]) -> (usize, usize) {
    let prefix = old_keys.iter().zip(new_keys).take_while(|(a, b)| a == b).count();
    let suffix = old_keys[prefix..]
        .iter()
        .rev()
        .zip(new_keys[prefix..].iter().rev())
        .take_while(|(a, b)| a == b)
        .count();
    (prefix, suffix)
}

/// The edit script for the differing middle. When the Myers trace cap is reached, every line
/// of the middle becomes a delete followed by an insert and the hunk header says so.
fn compute_middle_edits(
    old_middle: &[String],
    new_middle: &[String],
    header_note: Option<String>,
) -> (Vec<Edit>, Option<String>) {
    if old_middle.is_empty() {
        return (vec![Edit::Insert; new_middle.len()], header_note);
    }
    if new_middle.is_empty() {
        return (vec![Edit::Delete; old_middle.len()], header_note);
    }
    let (old_ids, new_ids) = intern_lines(old_middle, new_middle);
    if let Some(edits) = myers(&old_ids, &new_ids) {
        return (edits, header_note);
    }
    let mut edits = vec![Edit::Delete; old_middle.len()];
    edits.extend(std::iter::repeat_n(Edit::Insert, new_middle.len()));
    const NOTE: &str = "edit distance limit reached";
    let note = Some(header_note.map_or_else(|| NOTE.to_owned(), |header| format!("{header} ({NOTE})")));
    (edits, note)
}

/// Contiguous edit ranges, padded by `context_lines` and merged where they touch.
fn group_hunk_ranges(edits: &[Edit], context_lines: usize) -> Vec<std::ops::Range<usize>> {
    let mut ranges: Vec<std::ops::Range<usize>> = Vec::new();
    for (index, edit) in edits.iter().enumerate() {
        if matches!(edit, Edit::Equal) {
            continue;
        }
        let start = index.saturating_sub(context_lines);
        let end = index.saturating_add(context_lines).saturating_add(1).min(edits.len());
        if let Some(last) = ranges.last_mut().filter(|range| start <= range.end) {
            last.end = end;
        } else {
            ranges.push(start..end);
        }
    }
    ranges
}

/// One [`TextHunk`] per range. `start` is the line index of `edits[0]` on both sides; the
/// running `x`/`y` counters stay aligned with the untouched prefix skipped this way.
fn build_hunks(
    old: &[String],
    new: &[String],
    edits: &[Edit],
    ranges: Vec<std::ops::Range<usize>>,
    start: usize,
    header_note: Option<String>,
) -> Vec<TextHunk> {
    let (mut x, mut y, mut pos) = (start, start, 0);
    let mut hunks = Vec::with_capacity(ranges.len());
    for range in ranges {
        for edit in &edits[pos..range.start] {
            x += usize::from(!matches!(edit, Edit::Insert));
            y += usize::from(!matches!(edit, Edit::Delete));
        }
        let (old_offset, new_offset) = (x, y);
        let lines = edits[range.clone()]
            .iter()
            .map(|edit| match edit {
                Edit::Equal => {
                    x += 1;
                    y += 1;
                    DiffLine::Context(new[y - 1].clone())
                }
                Edit::Delete => {
                    x += 1;
                    DiffLine::Delete(old[x - 1].clone())
                }
                Edit::Insert => {
                    y += 1;
                    DiffLine::Insert(new[y - 1].clone())
                }
            })
            .collect();
        pos = range.end;
        let (old_lines, new_lines) = (x - old_offset, y - new_offset);
        hunks.push(TextHunk {
            old_start: old_offset + usize::from(old_lines != 0),
            old_lines,
            new_start: new_offset + usize::from(new_lines != 0),
            new_lines,
            header_note: header_note.clone(),
            lines,
        });
    }
    hunks
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lines(text: &str) -> Vec<String> {
        text.lines().map(str::to_owned).collect()
    }

    #[test]
    fn splits_and_merges_context() {
        let old = lines("a\nb\nc\nd\ne\nf\ng");
        let new = lines("a\nB\nc\nd\ne\nF\ng");
        let split = diff_lines(&old, &new, 1, None);
        assert_eq!(split.len(), 2);
        assert_eq!((split[1].old_start, split[1].old_lines), (5, 3));
        let merged = diff_lines(&old, &new, 2, None);
        assert_eq!(merged.len(), 1);
        assert_eq!(merged[0].old_lines, 7);
        let insertion = diff_lines(&[], &new, 0, None);
        assert_eq!((insertion[0].old_start, insertion[0].new_start), (0, 1));
    }

    #[test]
    fn bounds_the_trace_for_disjoint_rewrites() {
        let count = MAX_DISTANCE / 2 + 1;
        let old = vec!["old".into(); count];
        let new = vec!["new".into(); count];
        let hunks = diff_lines(&old, &new, 0, None);
        let [hunk] = hunks.as_slice() else {
            panic!("expected one replacement hunk")
        };
        assert_eq!((hunk.old_lines, hunk.new_lines), (count, count));
        assert_eq!(hunk.header_note.as_deref(), Some("edit distance limit reached"));
        assert!(hunk.lines[..count].iter().all(|line| matches!(line, DiffLine::Delete(_))));
        assert!(hunk.lines[count..].iter().all(|line| matches!(line, DiffLine::Insert(_))));
    }

    #[test]
    fn myers_matches_small_lcs_distances() {
        for a in 0..32 {
            for b in 0..32 {
                let make = |n: usize| format!("{n:b}").chars().map(|c| c.to_string()).collect::<Vec<_>>();
                let (old, new) = (make(a), make(b));
                let mut lcs = vec![vec![0; new.len() + 1]; old.len() + 1];
                for (i, x) in old.iter().enumerate() {
                    for (j, y) in new.iter().enumerate() {
                        lcs[i + 1][j + 1] = if x == y { lcs[i][j] + 1 } else { lcs[i][j + 1].max(lcs[i + 1][j]) };
                    }
                }
                let (old_ids, new_ids) = intern_lines(&old, &new);
                let edits = myers(&old_ids, &new_ids).unwrap();
                let (mut i, mut j, mut equal) = (0, 0, 0);
                for edit in edits {
                    match edit {
                        Edit::Equal => {
                            assert_eq!(old[i], new[j]);
                            i += 1;
                            j += 1;
                            equal += 1;
                        }
                        Edit::Delete => i += 1,
                        Edit::Insert => j += 1,
                    }
                }
                assert_eq!((i, j, equal), (old.len(), new.len(), lcs[old.len()][new.len()]));
            }
        }
    }

    #[test]
    fn keyed_equality_folds_rewritten_lines_into_context() {
        // Textual rewrites the caller considers equivalent get equal keys, so Myers aligns
        // them as context and only the genuine edit stays a - / + pair.
        let old = lines("if(a) {\n  x = x - 1;\n  real();\n}");
        let new = lines("if(this.a) {\n  --this.x;\n  other();\n}");
        let old_keys = lines("if(a) {\n  dec(x);\n  real();\n}");
        let new_keys = lines("if(a) {\n  dec(x);\n  other();\n}");
        let hunks = diff_lines_by_key(&old, &new, &old_keys, &new_keys, 0, None);
        let [hunk] = hunks.as_slice() else {
            panic!("expected one hunk: {hunks:?}")
        };
        assert_eq!(
            hunk.lines,
            vec![
                DiffLine::Delete("  real();".into()),
                DiffLine::Insert("  other();".into()),
            ]
        );
        // Without keys the same inputs keep their spelling noise.
        let plain = diff_lines(&old, &new, 0, None);
        assert!(
            plain.iter().flat_map(|hunk| &hunk.lines).any(|line| {
                matches!(line, DiffLine::Delete(text) if text.contains("x = x - 1"))
            }),
            "{plain:?}"
        );
    }
}
