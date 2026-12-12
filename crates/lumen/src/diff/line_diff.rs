use std::collections::{BTreeSet, HashMap};

use super::script::normalize::LocalMasker;
use super::{DiffLine, TextHunk};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Edit {
    Equal,
    Delete,
    Insert,
}

// The trace stores one entry per reachable diagonal. Cap it at about 8.4 MiB (`u32` flat trace).
const MAX_DISTANCE: usize = 2048;
// A combined middle length at or above this gets a second, proportional distance cap.
const PROPORTIONAL_CAP_MIN: usize = 256;
// The proportional cap is this fraction of the combined length: tracing past it only pays for a
// rewrite whose edit distance is already that wide, which the whole-block fallback handles better.
const PROPORTIONAL_CAP_NUMERATOR: usize = 2;
const PROPORTIONAL_CAP_DENOMINATOR: usize = 5;
const DISTANCE_LIMIT_NOTE: &str = "edit distance limit reached";
// A change footprint this wide (a fraction of the longer side) is a rewrite, not an incremental
// edit: the generated-local realignment gets a chance at it.
const REALIGN_RATIO_NUMERATOR: usize = 2;
const REALIGN_RATIO_DENOMINATOR: usize = 5;
// A global renumbering must be evidenced by several pairs covering several distinct registers;
// one variable renamed at its declaration and uses stays visible as edits.
const MIN_SHIFT_PAIRS: usize = 3;
const MIN_SHIFT_REGISTERS: usize = 3;
// Sliding only looks this far for a better boundary. Repetitive code can make a legal range
// arbitrarily long, and a change belongs near where the alignment put it anyway.
const MAX_SLIDE: usize = 64;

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
    let old_refs: Vec<&str> = old.iter().map(String::as_str).collect();
    let new_refs: Vec<&str> = new.iter().map(String::as_str).collect();
    intern_strs(&old_refs, &new_refs)
}

fn intern_strs<'s>(old: &[&'s str], new: &[&'s str]) -> (Vec<u32>, Vec<u32>) {
    let mut ids: HashMap<&'s str, u32> = HashMap::with_capacity(old.len() + new.len());
    let mut next_id = 0u32;
    let old_ids = intern_refs(old, &mut ids, &mut next_id);
    let new_ids = intern_refs(new, &mut ids, &mut next_id);
    (old_ids, new_ids)
}

fn intern_refs<'s>(lines: &[&'s str], ids: &mut HashMap<&'s str, u32>, next_id: &mut u32) -> Vec<u32> {
    lines
        .iter()
        .map(|s| {
            *ids.entry(*s).or_insert_with(|| {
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

/// The Myers distance cap for one middle: the absolute trace limit, tightened to a fraction of
/// the combined length once the input grows past `PROPORTIONAL_CAP_MIN`. Tracing past the
/// proportional limit only pays for a rewrite that is already distance-wide, which the
/// whole-block fallback (or the register realignment) handles more usefully.
fn distance_cap(old_len: usize, new_len: usize) -> usize {
    let combined = old_len.saturating_add(new_len);
    let absolute = combined.min(MAX_DISTANCE);
    if combined < PROPORTIONAL_CAP_MIN {
        return absolute;
    }
    absolute.min(combined * PROPORTIONAL_CAP_NUMERATOR / PROPORTIONAL_CAP_DENOMINATOR)
}

fn myers_with_cap(old: &[u32], new: &[u32], max_d: usize) -> Option<Vec<Edit>> {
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

fn myers(old: &[u32], new: &[u32]) -> Option<Vec<Edit>> {
    myers_with_cap(old, new, distance_cap(old.len(), new.len()))
}

pub(super) fn diff_lines(old: &[String], new: &[String], context_lines: usize, header_note: Option<String>) -> Vec<TextHunk> {
    diff_lines_by_key(old, new, old, new, context_lines, header_note, false)
}

/// Like [`diff_lines`], but pairs lines on separate comparison keys. The emitted text always
/// comes from `old`/`new`; only the equality test that drives Myers sees the keys, so a
/// spelling-only rewrite (`this.x` vs `x`, `x = x - 1;` vs `--x;`) whose keys match lines up
/// as context instead of a `- / +` pair. Callers must pass exactly one key per line; equal
/// context renders the new side's spelling.
///
/// `align_locals` asks for the generated-register realignment on every change, not only when
/// the plain alignment is a rewrite or hits the distance cap. The semantic `.as` view passes
/// `true` so a function whose registers all shifted by one keeps its unchanged lines anchored.
/// A line pair that differs only in `local<N>` numbers is still emitted as `Delete` + `Insert`
/// unless `MIN_SHIFT_PAIRS` pairs over `MIN_SHIFT_REGISTERS` registers prove one consistent
/// global offset.
pub(super) fn diff_lines_by_key(
    old: &[String],
    new: &[String],
    old_keys: &[String],
    new_keys: &[String],
    context_lines: usize,
    header_note: Option<String>,
    align_locals: bool,
) -> Vec<TextHunk> {
    assert_eq!(old.len(), old_keys.len(), "one old key per old line");
    assert_eq!(new.len(), new_keys.len(), "one new key per new line");
    let (prefix, suffix) = trim_common_edges(old_keys, new_keys);
    let old_middle = &old_keys[prefix..old_keys.len() - suffix];
    let new_middle = &new_keys[prefix..new_keys.len() - suffix];
    if old_middle.is_empty() && new_middle.is_empty() {
        return Vec::new();
    }
    let middle = Middle { old_keys: old_middle, new_keys: new_middle };
    let (edits, header_note) = compute_middle_edits(&middle, align_locals, header_note);
    let edits: Vec<Edit> = std::iter::repeat_n(Edit::Equal, prefix)
        .chain(edits)
        .chain(std::iter::repeat_n(Edit::Equal, suffix))
        .collect();
    let edits = slide_hunks(old_keys, new_keys, edits);
    let ranges = group_hunk_ranges(&edits, context_lines);
    build_hunks(old, new, &edits, ranges, header_note)
}

/// The differing middle of a keyed diff: the keys Myers aligns and the keys the register
/// realignment re-examines.
struct Middle<'a> {
    old_keys: &'a [String],
    new_keys: &'a [String],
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

/// The edit script for the differing middle. A plain alignment that is a rewrite (or that hits
/// the distance cap) is retried with generated register names masked; only when that also fails
/// does every line of the middle become a delete followed by an insert and the hunk header say
/// the limit was reached.
fn compute_middle_edits(middle: &Middle<'_>, align_locals: bool, header_note: Option<String>) -> (Vec<Edit>, Option<String>) {
    if middle.old_keys.is_empty() {
        return (vec![Edit::Insert; middle.new_keys.len()], header_note);
    }
    if middle.new_keys.is_empty() {
        return (vec![Edit::Delete; middle.old_keys.len()], header_note);
    }
    let (old_ids, new_ids) = intern_lines(middle.old_keys, middle.new_keys);
    if let Some(edits) = myers(&old_ids, &new_ids) {
        let widened = align_locals || is_wide_change(&edits, middle.old_keys.len(), middle.new_keys.len());
        if widened {
            if let Some(realigned) = align_generated_locals(middle) {
                if changed_edits(&realigned) < changed_edits(&edits) {
                    return (realigned, header_note);
                }
            }
        }
        return (edits, header_note);
    }
    if let Some(realigned) = align_generated_locals(middle) {
        // The plain pass bought nothing; a register-anchored script at any cost is the better
        // answer, and the limit note no longer describes it.
        return (realigned, header_note);
    }
    let mut edits = vec![Edit::Delete; middle.old_keys.len()];
    edits.extend(std::iter::repeat_n(Edit::Insert, middle.new_keys.len()));
    let note = Some(header_note.map_or_else(
        || DISTANCE_LIMIT_NOTE.to_owned(),
        |header| format!("{header} ({DISTANCE_LIMIT_NOTE})"),
    ));
    (edits, note)
}

fn changed_edits(edits: &[Edit]) -> usize {
    edits.iter().filter(|edit| !matches!(edit, Edit::Equal)).count()
}

/// Whether the script's footprint is so wide that the plain alignment rewrote the middle
/// instead of patching it.
fn is_wide_change(edits: &[Edit], old_len: usize, new_len: usize) -> bool {
    let longest = old_len.max(new_len);
    longest > 0 && changed_edits(edits) * REALIGN_RATIO_DENOMINATOR >= longest * REALIGN_RATIO_NUMERATOR
}

/// Second alignment pass with generated register numbers erased. A temporary inserted at the
/// top of a function renumbers every later `local<N>`; masking those numbers lets Myers anchor
/// on the unchanged skeleton instead of exploding into per-line `- / +` pairs.
///
/// A shift only folds when the line counts explain it: the new side must have gained at least
/// `shift` lines, because registers renumber when something was inserted before them. A body
/// that grew nothing but happens to renumber several statements is a set of real edits, not a
/// cascade, and stays `- / +` throughout.
///
/// `old_keys` (the primary comparison keys) still decide which pairs were context before
/// masking; only pairs the masks newly aligned are re-examined, so an unchanged line whose
/// key already matched is never re-read as an edit.
fn align_generated_locals(middle: &Middle<'_>) -> Option<Vec<Edit>> {
    // One masker per side so an open block comment carries across lines.
    let mut old_masker = LocalMasker::default();
    let masked_old: Vec<Option<(String, Vec<u32>)>> = middle.old_keys.iter().map(|key| old_masker.line(key)).collect();
    let mut new_masker = LocalMasker::default();
    let masked_new: Vec<Option<(String, Vec<u32>)>> = middle.new_keys.iter().map(|key| new_masker.line(key)).collect();
    if masked_old.iter().chain(masked_new.iter()).all(Option::is_none) {
        return None;
    }
    let key = |line: &str, masked: &Option<(String, Vec<u32>)>| masked.as_ref().map_or_else(|| line.to_owned(), |(masked, _)| masked.clone());
    let old_masked_keys: Vec<String> = middle.old_keys.iter().zip(&masked_old).map(|(line, masked)| key(line, masked)).collect();
    let new_masked_keys: Vec<String> = middle.new_keys.iter().zip(&masked_new).map(|(line, masked)| key(line, masked)).collect();
    let (old_ids, new_ids) = intern_lines(&old_masked_keys, &new_masked_keys);
    let edits = myers(&old_ids, &new_ids)?;
    let candidates: Vec<(usize, usize)> = equal_pairs(&edits)
        .filter(|&(x, y)| middle.old_keys[x] != middle.new_keys[y])
        .collect();
    let Some(shift) = dominant_local_shift(&candidates, &masked_old, &masked_new) else {
        // Nothing proves a whole-function renumbering: every masked match that changed is a
        // real difference and stays a - / + pair.
        let split: BTreeSet<(usize, usize)> = candidates.into_iter().collect();
        return Some(split_aligned_pairs(&edits, &split));
    };
    let grown = middle.new_keys.len() as i64 - middle.old_keys.len() as i64;
    if grown < shift {
        // The lines to absorb a shift of this size were never added, so the renumbering is the
        // change itself: keep every renumbered pair visible.
        let split: BTreeSet<(usize, usize)> = candidates.into_iter().collect();
        return Some(split_aligned_pairs(&edits, &split));
    }
    // The dominant shift folds; a pair that shifts by any other amount is a genuine edit and
    // stays visible even alongside the renumbering.
    let split: BTreeSet<(usize, usize)> = candidates
        .into_iter()
        .filter(|&(x, y)| pair_shift(x, y, &masked_old, &masked_new) != Some(shift))
        .collect();
    if split.is_empty() {
        return Some(edits);
    }
    Some(split_aligned_pairs(&edits, &split))
}

/// The register offset every member of a differing pair shares, when this one pair has one.
fn pair_shift(
    x: usize,
    y: usize,
    masked_old: &[Option<(String, Vec<u32>)>],
    masked_new: &[Option<(String, Vec<u32>)>],
) -> Option<i64> {
    let (Some((old_masked, old_numbers)), Some((new_masked, new_numbers))) = (&masked_old[x], &masked_new[y]) else {
        return None;
    };
    if old_masked != new_masked || old_numbers.is_empty() || old_numbers.len() != new_numbers.len() {
        return None;
    }
    let delta = i64::from(new_numbers[0]) - i64::from(old_numbers[0]);
    if delta == 0
        || old_numbers
            .iter()
            .zip(new_numbers)
            .any(|(from, to)| i64::from(*to) - i64::from(*from) != delta)
    {
        return None;
    }
    Some(delta)
}

fn equal_pairs(edits: &[Edit]) -> impl Iterator<Item = (usize, usize)> + '_ {
    let mut position = (0usize, 0usize);
    edits.iter().filter_map(move |edit| match edit {
        Edit::Equal => {
            let pair = position;
            position = (position.0 + 1, position.1 + 1);
            Some(pair)
        }
        Edit::Insert => {
            position.1 += 1;
            None
        }
        Edit::Delete => {
            position.0 += 1;
            None
        }
    })
}

/// Rewrite each split-aligned pair as a deletion followed by an insertion. Every equal pair
/// consumes one line of each side, so the replacement consumes the same pair and the script
/// still reconstructs the new side exactly.
fn split_aligned_pairs(edits: &[Edit], split: &BTreeSet<(usize, usize)>) -> Vec<Edit> {
    let mut out = Vec::with_capacity(edits.len() + split.len());
    let mut position = (0usize, 0usize);
    for edit in edits {
        match edit {
            Edit::Equal => {
                if split.contains(&position) {
                    out.push(Edit::Delete);
                    out.push(Edit::Insert);
                } else {
                    out.push(Edit::Equal);
                }
                position = (position.0 + 1, position.1 + 1);
            }
            Edit::Insert => {
                position.1 += 1;
                out.push(Edit::Insert);
            }
            Edit::Delete => {
                position.0 += 1;
                out.push(Edit::Delete);
            }
        }
    }
    out
}

/// The register offset a whole-function renumbering uses, if the differing pairs prove one:
/// a single nonzero offset carried by at least `MIN_SHIFT_PAIRS` pairs and covering at least
/// `MIN_SHIFT_REGISTERS` distinct registers. The strongest offset wins, so one genuine
/// substitution inside an otherwise shifted body does not veto the shift.
fn dominant_local_shift(
    candidates: &[(usize, usize)],
    masked_old: &[Option<(String, Vec<u32>)>],
    masked_new: &[Option<(String, Vec<u32>)>],
) -> Option<i64> {
    let mut evidence: Vec<(i64, usize, BTreeSet<u32>)> = Vec::new();
    for &(x, y) in candidates {
        let Some(shift) = pair_shift(x, y, masked_old, masked_new) else {
            continue;
        };
        let Some((_, numbers)) = &masked_old[x] else {
            continue;
        };
        match evidence.iter_mut().find(|(candidate, ..)| *candidate == shift) {
            Some((_, pairs, registers)) => {
                *pairs += 1;
                registers.extend(numbers.iter().copied());
            }
            None => evidence.push((shift, 1, numbers.iter().copied().collect())),
        }
    }
    evidence
        .into_iter()
        .filter(|(_, pairs, registers)| *pairs >= MIN_SHIFT_PAIRS && registers.len() >= MIN_SHIFT_REGISTERS)
        .max_by_key(|(_, pairs, registers)| (*pairs, registers.len()))
        .map(|(shift, ..)| shift)
}

/// One run of a pure edit kind with the positions it starts at on both sides.
struct SlideBlock {
    kind: Edit,
    old_pos: usize,
    new_pos: usize,
    len: usize,
}

/// Move each pure insertion or deletion block to the best boundary the surrounding equal keys
/// allow. A case body inserted between two identical `break;` lines can sit on either side of
/// one of them; preferring the boundary after the `break;` keeps whole cases intact instead of
/// splitting a neighbouring case's `break;` or closing brace away from its label.
///
/// Sliding only transfers `Equal` edits between the block and the equal runs beside it (and
/// only where the keys on both sides still match), so the block contents, the number of
/// `Equal`/`Delete`/`Insert` edits, and the reconstruction of `new` from `old` never change.
fn slide_hunks(old_keys: &[String], new_keys: &[String], edits: Vec<Edit>) -> Vec<Edit> {
    let mut blocks: Vec<SlideBlock> = Vec::new();
    let mut gaps: Vec<usize> = Vec::new();
    let (mut x, mut y, mut index, mut gap) = (0usize, 0usize, 0usize, 0usize);
    while index < edits.len() {
        if edits[index] == Edit::Equal {
            gap += 1;
            x += 1;
            y += 1;
            index += 1;
            continue;
        }
        gaps.push(gap);
        gap = 0;
        let kind = edits[index];
        let start = index;
        while index < edits.len() && edits[index] == kind {
            index += 1;
        }
        let len = index - start;
        blocks.push(SlideBlock { kind, old_pos: x, new_pos: y, len });
        match kind {
            Edit::Insert => y += len,
            Edit::Delete => x += len,
            Edit::Equal => unreachable!("blocks are one pure edit kind"),
        }
    }
    gaps.push(gap);
    for (i, block) in blocks.iter().enumerate() {
        let shift = choose_shift(old_keys, new_keys, block, gaps[i], gaps[i + 1]);
        gaps[i] = (gaps[i] as i64 + shift) as usize;
        gaps[i + 1] = (gaps[i + 1] as i64 - shift) as usize;
    }
    let mut out = Vec::with_capacity(edits.len());
    for (i, block) in blocks.iter().enumerate() {
        out.extend(std::iter::repeat_n(Edit::Equal, gaps[i]));
        out.extend(std::iter::repeat_n(block.kind, block.len));
    }
    out.extend(std::iter::repeat_n(Edit::Equal, gaps[blocks.len()]));
    out
}

/// The best legal shift for one block: the boundary with the highest [`boundary_score`],
/// preferring the closest to the alignment's own position when scores tie.
fn choose_shift(
    old_keys: &[String],
    new_keys: &[String],
    block: &SlideBlock,
    gap_before: usize,
    gap_after: usize,
) -> i64 {
    let (up_limit, down_limit) = match block.kind {
        Edit::Insert => {
            let new_end = block.new_pos + block.len;
            (
                gap_before.min(block.old_pos).min(block.new_pos),
                gap_after.min(old_keys.len() - block.old_pos).min(new_keys.len() - new_end),
            )
        }
        Edit::Delete => {
            let old_end = block.old_pos + block.len;
            (
                gap_before.min(block.old_pos).min(block.new_pos),
                gap_after.min(old_keys.len() - old_end).min(new_keys.len() - block.new_pos),
            )
        }
        Edit::Equal => unreachable!("blocks are one pure edit kind"),
    };
    let up_limit = up_limit.min(MAX_SLIDE);
    let down_limit = down_limit.min(MAX_SLIDE);
    // Moving the block up one swaps its last line with the following pair; moving it down one
    // swaps its first line with the next pair. Both directions require those keys to match.
    let up_ok = |step: usize| match block.kind {
        Edit::Insert => old_keys[block.old_pos - step] == new_keys[block.new_pos + block.len - step],
        Edit::Delete => old_keys[block.old_pos + block.len - step] == new_keys[block.new_pos - step],
        Edit::Equal => unreachable!("blocks are one pure edit kind"),
    };
    let down_ok = |step: usize| match block.kind {
        Edit::Insert => old_keys[block.old_pos + step - 1] == new_keys[block.new_pos + step - 1],
        Edit::Delete => old_keys[block.old_pos + step - 1] == new_keys[block.new_pos + step - 1],
        Edit::Equal => unreachable!("blocks are one pure edit kind"),
    };
    let mut up = 0;
    while up < up_limit && up_ok(up + 1) {
        up += 1;
    }
    let mut down = 0;
    while down < down_limit && down_ok(down + 1) {
        down += 1;
    }
    let score = |shift: i64| {
        boundary_score(
            preceding_line(old_keys, block, shift),
            block_indent(old_keys, new_keys, block, shift),
        )
    };
    let mut best = (0i64, score(0));
    for step in 1..=up.max(down) {
        if step <= up {
            let candidate = (-(step as i64), score(-(step as i64)));
            if candidate.1 > best.1 {
                best = candidate;
            }
        }
        if step <= down {
            let candidate = (step as i64, score(step as i64));
            if candidate.1 > best.1 {
                best = candidate;
            }
        }
    }
    best.0
}

fn preceding_line<'a>(old_keys: &'a [String], block: &SlideBlock, shift: i64) -> Option<&'a str> {
    let position = block.old_pos as i64 + shift;
    (position > 0).then(|| old_keys[position as usize - 1].as_str())
}

fn block_indent(old_keys: &[String], new_keys: &[String], block: &SlideBlock, shift: i64) -> usize {
    let line = match block.kind {
        Edit::Insert => &new_keys[(block.new_pos as i64 + shift) as usize],
        Edit::Delete => &old_keys[(block.old_pos as i64 + shift) as usize],
        Edit::Equal => unreachable!("blocks are one pure edit kind"),
    };
    indent_width(line)
}

fn indent_width(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

/// Rank of a line as an edit boundary. Between two statements that close a case (`break;`,
/// `return;`), a block (`}`), or a blank separator, an edit boundary splits nothing; a boundary
/// in front of a line indented deeper than the edited block cuts a statement in half.
fn boundary_score(preceding: Option<&str>, block_indent: usize) -> u8 {
    let Some(line) = preceding else {
        return 5;
    };
    let trimmed = line.trim();
    if trimmed.is_empty() {
        return 6;
    }
    if trimmed.ends_with("break;") || trimmed.ends_with("return;") {
        return 5;
    }
    if trimmed == "}" {
        return 4;
    }
    match indent_width(line).cmp(&block_indent) {
        std::cmp::Ordering::Less => 3,
        std::cmp::Ordering::Equal => 2,
        std::cmp::Ordering::Greater => 1,
    }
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

/// One [`TextHunk`] per range. `edits` covers both inputs from line 0, so the running `x`/`y`
/// counters start at zero and stay aligned with the untouched lines skipped between ranges.
fn build_hunks(
    old: &[String],
    new: &[String],
    edits: &[Edit],
    ranges: Vec<std::ops::Range<usize>>,
    header_note: Option<String>,
) -> Vec<TextHunk> {
    let (mut x, mut y, mut pos) = (0, 0, 0);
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

    /// Applying the key-level edit script consumes both sides exactly and pairs equal keys.
    fn applies(old: &[String], new: &[String], edits: &[Edit]) -> bool {
        let (mut x, mut y) = (0, 0);
        for edit in edits {
            match edit {
                Edit::Equal => {
                    if x >= old.len() || y >= new.len() || old[x] != new[y] {
                        return false;
                    }
                    x += 1;
                    y += 1;
                }
                Edit::Delete => {
                    if x >= old.len() {
                        return false;
                    }
                    x += 1;
                }
                Edit::Insert => {
                    if y >= new.len() {
                        return false;
                    }
                    y += 1;
                }
            }
        }
        x == old.len() && y == new.len()
    }

    fn count(edits: &[Edit], kind: Edit) -> usize {
        edits.iter().filter(|edit| **edit == kind).count()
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
        let hunks = diff_lines_by_key(&old, &new, &old_keys, &new_keys, 0, None, false);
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

    #[test]
    fn proportional_cap_stops_large_block_rewrites_early() {
        // A block swap of two 500-line halves has edit distance 1000; under the absolute cap
        // alone Myers would run to 1000 steps and "succeed", while the proportional cap stops
        // at 40% of the 1000-line middle and falls back to one whole-block replacement.
        let half = 500usize;
        let old: Vec<String> = (0..half)
            .map(|i| format!("first{i}"))
            .chain((0..half).map(|i| format!("second{i}")))
            .collect();
        let new: Vec<String> = (0..half)
            .map(|i| format!("second{i}"))
            .chain((0..half).map(|i| format!("first{i}")))
            .collect();
        let hunks = diff_lines(&old, &new, 0, None);
        let [hunk] = hunks.as_slice() else {
            panic!("expected one replacement hunk: {hunks:?}")
        };
        assert_eq!((hunk.old_lines, hunk.new_lines), (2 * half, 2 * half));
        assert_eq!(hunk.header_note.as_deref(), Some("edit distance limit reached"));
        // Both sides are a straight delete-then-insert block.
        assert!(hunk.lines[..2 * half].iter().all(|line| matches!(line, DiffLine::Delete(_))));
        assert!(hunk.lines[2 * half..].iter().all(|line| matches!(line, DiffLine::Insert(_))));
    }

    #[test]
    fn small_inputs_keep_their_exact_alignment() {
        // 20 -> 15 lines stays below the proportional threshold and under the absolute cap,
        // so Myers aligns precisely: only the removed lines are deleted, with no limit note.
        let old: Vec<String> = (0..20).map(|i| format!("line{i}")).collect();
        let mut new = old.clone();
        for index in [18, 15, 12, 7, 3] {
            new.remove(index);
        }
        let hunks = diff_lines(&old, &new, 0, None);
        assert!(hunks.iter().all(|hunk| hunk.header_note.is_none()), "{hunks:?}");
        let shown: Vec<&DiffLine> = hunks.iter().flat_map(|hunk| &hunk.lines).collect();
        let deletes: Vec<&str> = shown
            .iter()
            .filter_map(|line| match line {
                DiffLine::Delete(text) => Some(text.as_str()),
                _ => None,
            })
            .collect();
        assert_eq!(deletes, vec!["line3", "line7", "line12", "line15", "line18"], "{hunks:?}");
        assert!(shown.iter().all(|line| !matches!(line, DiffLine::Insert(_))), "{hunks:?}");
    }

    #[test]
    fn slides_an_inserted_case_after_the_previous_break() {
        // The alignment starts one line early: it inserts the previous case's `break;` and
        // leaves the new block's `break;` as context. Sliding down one restores one block that
        // wraps the whole new case.
        let old = lines(
            "switch (x) {\n   case 1:\n      a();\n      break;\n   case 2:\n      b();\n      break;\n   case 3:\n      c();\n      break;\n}",
        );
        let new = lines(
            "switch (x) {\n   case 1:\n      a();\n      break;\n   case 2:\n      b();\n      break;\n   case 2b:\n      d();\n      break;\n   case 3:\n      c();\n      break;\n}",
        );
        let edits: Vec<Edit> = [Edit::Equal; 6].into_iter().chain([Edit::Insert; 3]).chain([Edit::Equal; 5]).collect();
        assert!(applies(&old, &new, &edits), "the hand-built script is valid");
        let slid = slide_hunks(&old, &new, edits.clone());
        let expected: Vec<Edit> = [Edit::Equal; 7].into_iter().chain([Edit::Insert; 3]).chain([Edit::Equal; 4]).collect();
        assert_eq!(slid, expected);
        assert!(applies(&old, &new, &slid));
        for kind in [Edit::Equal, Edit::Delete, Edit::Insert] {
            assert_eq!(count(&slid, kind), count(&edits, kind));
        }
    }

    #[test]
    fn inserted_case_keeps_neighbouring_cases_intact() {
        let old = lines(
            "switch (x) {\n   case 1:\n      a();\n      break;\n   case 2:\n      b();\n      break;\n   case 3:\n      c();\n      break;\n   case 4:\n      d();\n      break;\n}",
        );
        let new = lines(
            "switch (x) {\n   case 1:\n      a();\n      break;\n   case 2:\n      b();\n      break;\n   case 2b:\n      e();\n      break;\n   case 3:\n      c();\n      break;\n   case 4:\n      d();\n      break;\n}",
        );
        let hunks = diff_lines(&old, &new, 0, None);
        let [hunk] = hunks.as_slice() else {
            panic!("expected one hunk: {hunks:?}")
        };
        assert!(
            hunk.lines.iter().all(|line| !matches!(line, DiffLine::Delete(_))),
            "a pure insertion must not delete an old case line: {hunk:?}"
        );
        let inserts: Vec<&str> = hunk
            .lines
            .iter()
            .filter_map(|line| match line {
                DiffLine::Insert(text) => Some(text.as_str()),
                _ => None,
            })
            .collect();
        assert_eq!(inserts, vec!["   case 2b:", "      e();", "      break;"], "{hunk:?}");
    }

    #[test]
    fn giant_switch_insertion_wraps_the_whole_case() {
        // A 40-case switch where the new side adds one case in the middle. The sliding pass must
        // keep the insertion one self-contained block (label, body, break) and never split a
        // neighbouring case's `break;` or `}` away from its own label.
        let mut text_old = String::from("switch (x) {\n");
        for case in 0..40 {
            text_old.push_str(&format!(
                "   case {case}:\n      handle{case}();\n      break;\n"
            ));
        }
        text_old.push('}');
        let mut text_new = String::from("switch (x) {\n");
        for case in 0..40 {
            text_new.push_str(&format!(
                "   case {case}:\n      handle{case}();\n      break;\n"
            ));
            if case == 17 {
                text_new.push_str("   case 17b:\n      newBranch();\n      break;\n");
            }
        }
        text_new.push('}');
        let old = lines(&text_old);
        let new = lines(&text_new);
        let hunks = diff_lines(&old, &new, 0, None);
        let [hunk] = hunks.as_slice() else {
            panic!("expected one hunk: {hunks:?}")
        };
        assert_eq!((hunk.old_lines, hunk.new_lines), (0, 3), "one pure insertion: {hunk:?}");
        assert!(
            hunk.lines.iter().all(|line| !matches!(line, DiffLine::Delete(_))),
            "no old case line may be deleted: {hunk:?}"
        );
        assert_eq!(
            hunk.lines,
            vec![
                DiffLine::Insert("   case 17b:".into()),
                DiffLine::Insert("      newBranch();".into()),
                DiffLine::Insert("      break;".into()),
            ],
            "the inserted block must wrap the whole new case"
        );
    }

    #[test]
    fn slide_hunks_preserves_the_edit_script() {
        struct Rng(u64);
        impl Rng {
            fn next(&mut self, limit: usize) -> usize {
                self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                ((self.0 >> 33) as usize) % limit.max(1)
            }
        }
        // A tiny alphabet of layout-significant lines keeps slides frequent.
        const ALPHABET: [&str; 6] = ["a", "b", "", "}", "   break;", "local0;"];
        let mut rng = Rng(0x5eed);
        for _ in 0..500 {
            let old: Vec<String> = (0..rng.next(10)).map(|_| ALPHABET[rng.next(ALPHABET.len())].to_owned()).collect();
            let new: Vec<String> = (0..rng.next(10)).map(|_| ALPHABET[rng.next(ALPHABET.len())].to_owned()).collect();
            let (old_ids, new_ids) = intern_lines(&old, &new);
            let edits = myers(&old_ids, &new_ids).expect("small inputs finish under every cap");
            assert!(applies(&old, &new, &edits));
            let slid = slide_hunks(&old, &new, edits.clone());
            assert!(applies(&old, &new, &slid), "old={old:?} new={new:?} edits={edits:?} slid={slid:?}");
            assert_eq!(slid.len(), edits.len(), "sliding never changes an edit's kind or count");
            for kind in [Edit::Equal, Edit::Delete, Edit::Insert] {
                assert_eq!(count(&slid, kind), count(&edits, kind), "{old:?} -> {new:?}");
            }
        }
    }

    #[test]
    fn generated_local_shift_folds_but_single_reassignment_stays() {
        // A temp inserted at the top renumbers every later local: all lines shift together.
        let old: Vec<String> = (0..24)
            .flat_map(|i| [format!("var local{i}:int = {i};"), format!("use(local{i});")])
            .collect();
        let new: Vec<String> = std::iter::once("var local0:int = 99;".to_owned())
            .chain((0..24).flat_map(|i| {
                let shifted = i + 1;
                [format!("var local{shifted}:int = {i};"), format!("use(local{shifted});")]
            }))
            .collect();
        let hunks = diff_lines_by_key(&old, &new, &old, &new, 64, None, true);
        let shown: Vec<&DiffLine> = hunks.iter().flat_map(|hunk| &hunk.lines).collect();
        let changed: Vec<&&DiffLine> = shown.iter().filter(|line| !matches!(line, DiffLine::Context(_))).collect();
        assert_eq!(changed.len(), 1, "the whole-function shift must not explode into per-line pairs: {hunks:?}");
        assert!(
            matches!(changed[0], DiffLine::Insert(text) if text == "var local0:int = 99;"),
            "the new temp must be the only edit: {hunks:?}"
        );
        // Every unchanged line survives as context, rendered from the new side.
        assert!(
            shown.iter().any(|line| matches!(line, DiffLine::Context(text) if text == "use(local24);")),
            "the shifted body must stay context: {hunks:?}"
        );

        // No insertion, one line really reassigns a different register: it must stay a - / +.
        let old = lines("var local0:int = 1;\nvar local1:int = 2;\nuse(local0);\nuse(local1);");
        let new = lines("var local0:int = 1;\nvar local1:int = 2;\nuse(local1);\nuse(local1);");
        let hunks = diff_lines_by_key(&old, &new, &old, &new, 0, None, true);
        let [hunk] = hunks.as_slice() else {
            panic!("expected one hunk: {hunks:?}")
        };
        assert_eq!(
            hunk.lines,
            vec![DiffLine::Delete("use(local0);".into()), DiffLine::Insert("use(local1);".into())],
            "a single real register reassignment must never fold into context"
        );

        // A whole body renumbers with no lines added on either side: nothing was inserted to
        // cause a cascade, so the renumbered declaration and tail stay visible instead of
        // folding into context.
        let old = lines("var local0:int = 1;\nvar local1:int = 2;\nuse(local0);\nuse(local1);\nreturn(local1);");
        let new = lines("var local1:int = 1;\nvar local2:int = 2;\nuse(local1);\nuse(local2);\nreturn(local2);");
        let hunks = diff_lines_by_key(&old, &new, &old, &new, 0, None, true);
        let shown: Vec<&DiffLine> = hunks.iter().flat_map(|hunk| &hunk.lines).collect();
        assert!(
            shown.iter().any(|line| matches!(line, DiffLine::Delete(text) if text == "var local0:int = 1;")),
            "an uncaused renumbering must not fold: {hunks:?}"
        );
        assert!(
            shown.iter().any(|line| matches!(line, DiffLine::Insert(text) if text == "var local1:int = 1;")),
            "an uncaused renumbering must not fold: {hunks:?}"
        );
        assert!(
            shown.iter().any(|line| matches!(line, DiffLine::Delete(text) if text == "return(local1);")),
            "the renumbered tail must stay visible: {hunks:?}"
        );
    }

    #[test]
    fn a_real_register_replacement_inside_a_global_shift_stays_visible() {
        // The new side inserts a temp and renumbers every later local, and additionally swaps
        // `local3` for `local5` in one line: the renumbering folds as context, that one line
        // does not.
        let old: Vec<String> = (0..8)
            .flat_map(|i| [format!("var local{i}:int = {i};"), format!("use(local{i});")])
            .collect();
        let mut new: Vec<String> = std::iter::once("var local0:int = 99;".to_owned())
            .chain((0..8).flat_map(|i| {
                let shifted = i + 1;
                [format!("var local{shifted}:int = {i};"), format!("use(local{shifted});")]
            }))
            .collect();
        // Replace line 7 (`use(local3);` became `use(local4);`) with a real register swap.
        let swapped = new.iter().position(|line| line == "use(local4);").expect("line 7 exists");
        new[swapped] = "use(local6);".to_owned();
        let hunks = diff_lines_by_key(&old, &new, &old, &new, 64, None, true);
        let shown: Vec<&DiffLine> = hunks.iter().flat_map(|hunk| &hunk.lines).collect();
        let changed: Vec<&&DiffLine> = shown.iter().filter(|line| !matches!(line, DiffLine::Context(_))).collect();
        assert_eq!(changed.len(), 3, "one inserted temp plus one real - / + pair: {hunks:?}");
        assert!(
            changed
                .iter()
                .any(|line| matches!(line, DiffLine::Delete(text) if text == "use(local3);")),
            "{hunks:?}"
        );
        assert!(
            changed.iter().any(|line| matches!(line, DiffLine::Insert(text) if text == "use(local6);")),
            "{hunks:?}"
        );
    }
}
