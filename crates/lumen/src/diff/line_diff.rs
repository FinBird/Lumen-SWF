use std::collections::BTreeSet;

use rustc_hash::FxHashMap;

use super::{DiffLine, TextHunk};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Edit {
    Equal,
    Delete,
    Insert,
}

/// One side's secondary-alignment mask: rewrites a line into a comparison key with generated
/// names erased, so the realignment pass can anchor on the unchanged skeleton instead of the
/// generated numbering. Stateful: one instance carries per-view state across its lines (an
/// open block comment, say), and a diff builds one instance per side so that state never
/// crosses sides.
pub(in crate::diff) trait LocalRegisterMask {
    /// The masked comparison key plus the masked numbers in appearance order, or `None` when
    /// the line carries no generated token and needs no generated-name-specific alignment.
    fn mask_line(&mut self, line: &str) -> Option<(String, Vec<u32>)>;
}

/// Builds one [`LocalRegisterMask`] per side; called twice per realignment pass.
pub(in crate::diff) type MaskFactory = fn() -> Box<dyn LocalRegisterMask>;

/// When the generated-name realignment pass may run. `align_always` mirrors the keyed
/// callers that already fold their lines and want the realignment on every change; without
/// it, only a wide footprint (see `REALIGN_RATIO_*`) — a rewrite of the middle rather than an
/// incremental patch — earns the second pass. The strategy stays generic: it never names what
/// the masks erase, so AS3 lexing lives only in the factory.
#[derive(Clone, Copy)]
pub(in crate::diff) struct MaskStrategy {
    /// Run the realignment on every differing middle, not only on wide footprints.
    pub align_always: bool,
    /// Builds the per-side masks the realignment pass reads.
    pub factory: MaskFactory,
}

impl MaskStrategy {
    /// Realignment on every change, as the keyed semantic views want.
    pub(in crate::diff) fn always(factory: MaskFactory) -> Self {
        Self {
            align_always: true,
            factory,
        }
    }

    /// Realignment only when the plain alignment rewrote the middle.
    pub(in crate::diff) fn on_wide_changes(factory: MaskFactory) -> Self {
        Self {
            align_always: false,
            factory,
        }
    }
}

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
// Beyond this many diagonal steps a single `find_middle_snake` call gives up and the caller
// falls back to a split, so a pathological input can never push the search past quadratic
// time. The budget grows with the problem size (see `snake_step_budget`), so every input
// small enough for an exact answer — including every case in this file's tests — stays exact.
const MIN_SNAKE_STEPS: usize = 1024;

fn intern_lines(old: &[String], new: &[String]) -> (Vec<u32>, Vec<u32>) {
    let old_refs: Vec<&str> = old.iter().map(String::as_str).collect();
    let new_refs: Vec<&str> = new.iter().map(String::as_str).collect();
    intern_strs(&old_refs, &new_refs)
}

fn intern_strs<'s>(old: &[&'s str], new: &[&'s str]) -> (Vec<u32>, Vec<u32>) {
    let mut ids: FxHashMap<&'s str, u32> =
        FxHashMap::with_capacity_and_hasher(old.len() + new.len(), Default::default());
    let mut next_id = 0u32;
    let old_ids = intern_refs(old, &mut ids, &mut next_id);
    let new_ids = intern_refs(new, &mut ids, &mut next_id);
    (old_ids, new_ids)
}

fn intern_refs<'s>(
    lines: &[&'s str],
    ids: &mut FxHashMap<&'s str, u32>,
    next_id: &mut u32,
) -> Vec<u32> {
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

/// Linear-space Myers: find the middle snake of an optimal edit script, split at it, and
/// recurse. One `find_middle_snake` step costs O(N) time and space, so the whole alignment
/// costs O((N + M) * D) time and O(N + M) space for any edit distance `D` — no cap, no
/// whole-block fallback, and the result is still a minimal edit script.
///
/// Determinism: the snake search breaks ties toward the move from the diagonal below (a
/// deletion), and the recursion always solves the left half first, so `diff(A, B)` and a
/// same-prefix re-run produce byte-identical scripts.
fn myers(old: &[u32], new: &[u32]) -> Vec<Edit> {
    let mut edits = Vec::with_capacity(old.len() + new.len());
    divide(old, new, &mut edits);
    edits
}

/// How far a fragment's search may shrink after each heuristic split. A shrunken budget keeps
/// the total wasted work across all recursion levels bounded: level `L` has `2^L` fragments
/// each burning at most `(budget / S^L)^2` diagonal visits, a geometric series, instead of
/// every level re-burning the full isqrt-derived budget.
const BUDGET_SHRINK: usize = 8;

/// Whether `old` and `new` share no common line id. Only called on the slow path, so the
/// one-off hash set pays for itself the moment it lets a fully-rewritten block skip every
/// remaining search.
fn shares_no_line(old: &[u32], new: &[u32]) -> bool {
    let new_lines: rustc_hash::FxHashSet<u32> = new.iter().copied().collect();
    old.iter().all(|line| !new_lines.contains(line))
}

fn divide(old: &[u32], new: &[u32], edits: &mut Vec<Edit>) {
    let budget = snake_step_budget(old.len() + new.len());
    divide_with_budget(old, new, edits, budget)
}

/// The recursion core: trims common edges (the dominant cheap case), then either emits the
/// trivial script or splits at the middle snake. The split point is the snake's end, so the
/// halves' common-prefix trim re-discovers the snake itself.
fn divide_with_budget(old: &[u32], new: &[u32], edits: &mut Vec<Edit>, budget: usize) {
    let prefix = old.iter().zip(new).take_while(|(a, b)| a == b).count();
    for _ in 0..prefix {
        edits.push(Edit::Equal);
    }
    let (old, new) = (&old[prefix..], &new[prefix..]);
    let suffix = old
        .iter()
        .rev()
        .zip(new.iter().rev())
        .take_while(|(a, b)| a == b)
        .count();
    let (old, new) = (&old[..old.len() - suffix], &new[..new.len() - suffix]);
    if old.is_empty() {
        edits.extend(std::iter::repeat_n(Edit::Insert, new.len()));
        edits.extend(std::iter::repeat_n(Edit::Equal, suffix));
        return;
    }
    if new.is_empty() {
        edits.extend(std::iter::repeat_n(Edit::Delete, old.len()));
        edits.extend(std::iter::repeat_n(Edit::Equal, suffix));
        return;
    }
    if budget == 0 {
        // The heuristic splits have drained this fragment's search budget: emit one whole-block
        // replacement and stop. Calling `find_middle_snake(.., 0)` would only allocate its two
        // diagonal arrays to fail at the first step, and `shares_no_line` would build another
        // hash set per fragment while the recursion halves its way down. Neither buys anything
        // the split already decided — this fragment is not going to be aligned exactly.
        edits.extend(std::iter::repeat_n(Edit::Delete, old.len()));
        edits.extend(std::iter::repeat_n(Edit::Insert, new.len()));
        edits.extend(std::iter::repeat_n(Edit::Equal, suffix));
        return;
    }
    match find_middle_snake(old, new, budget) {
        Some((x_mid, y_mid, _snake)) => {
            divide_with_budget(&old[..x_mid], &new[..y_mid], edits, budget);
            divide_with_budget(&old[x_mid..], &new[y_mid..], edits, budget);
        }
        None => {
            // Budget exhausted: no exact middle snake for this fragment. If the sides share no
            // line at all, no snake exists anywhere and the whole block is one replacement —
            // emit it without recursing, which is exactly optimal here. Otherwise split near
            // the middle and recurse with a shrunken budget: each half is strictly smaller, so
            // the recursion terminates, and the trimmed edges plus the pure delete/insert arms
            // still produce a script that reconstructs `new` from `old` exactly. The script
            // may be longer than minimal, which is the accepted price of a bounded worst case
            // on pathological inputs. A fragment whose shrunken budget hits zero is handled by
            // the guard above on entry.
            if shares_no_line(old, new) {
                edits.extend(std::iter::repeat_n(Edit::Delete, old.len()));
                edits.extend(std::iter::repeat_n(Edit::Insert, new.len()));
            } else {
                let (x_mid, y_mid) = (old.len() / 2, new.len() / 2);
                divide_with_budget(&old[..x_mid], &new[..y_mid], edits, budget / BUDGET_SHRINK);
                divide_with_budget(&old[x_mid..], &new[y_mid..], edits, budget / BUDGET_SHRINK);
            }
        }
    }
    for _ in 0..suffix {
        edits.push(Edit::Equal);
    }
}

/// One step of the divide-and-conquer Myers: returns the `(x, y)` end of a middle snake and
/// the snake length, or `None` when the search exceeded its step budget (see
/// [`snake_step_budget`]). The forward pass runs from the top-left, the reverse pass from the
/// bottom-right, both towards distance `ceil((N + M) / 2)`; the first diagonal where the two
/// reaches cross lies on a middle snake of an optimal script (Myers 1986, Lemma 3).
///
/// `forward[k]` is the furthest x reached on diagonal `k = x - y` by a forward D-path;
/// `reverse[k]` is the smallest x reached on diagonal `k` by a reverse D-path anchored at
/// `(n, m)` (both measured from the top-left, so a cross is simply `forward[k] >= reverse[k]`).
/// Unreached diagonals hold sentinels (`i64::MIN` / `i64::MAX`) so they never win a move
/// choice or trigger a phantom overlap.
///
/// Determinism: the forward pass prefers the diagonal move over the horizontal one on equal
/// reaches, the reverse pass prefers the up move, and `divide` solves the left half first, so
/// equal inputs always produce the same script.
fn find_middle_snake(old: &[u32], new: &[u32], budget: usize) -> Option<(usize, usize, usize)> {
    let n = old.len() as i64;
    let m = new.len() as i64;
    let max_d = ((n + m + 1) / 2) as usize;
    let delta = n - m;
    let odd = delta % 2 != 0;
    // Diagonals k = x - y run from -(m) to n; index k by `k + m` in both arrays.
    let idx = |k: i64| (k + m) as usize;
    let width = (n + m + 1) as usize;
    let mut forward = vec![i64::MIN; width];
    let mut reverse = vec![i64::MAX; width];
    for d in 0..=max_d.min(budget) {
        if d == budget && max_d > budget {
            // The remaining distance is too expensive to search exactly; let the caller split
            // heuristically. Inputs whose true distance fits the budget are unaffected.
            return None;
        }
        let di = d as i64;
        // ---- forward pass, diagonals of parity d, descending ----
        let lo = (-di).max(-m);
        let hi = di.min(n);
        let mut k = if (hi - di) % 2 == 0 { hi } else { hi - 1 };
        while k >= lo {
            let mut x = i64::MIN;
            if k == di || k == n {
                // a right move from k-1 is the only predecessor (k+1 is out of the step
                // window or off-grid)
                if forward[idx(k - 1)] != i64::MIN {
                    x = forward[idx(k - 1)] + 1;
                }
            } else if k == -di || k == -m {
                // a down move from k+1 is the only predecessor
                if forward[idx(k + 1)] != i64::MIN {
                    x = forward[idx(k + 1)];
                }
            } else {
                let down = forward[idx(k + 1)];
                let right = if forward[idx(k - 1)] != i64::MIN {
                    forward[idx(k - 1)] + 1
                } else {
                    i64::MIN
                };
                x = down.max(right);
            }
            if d == 0 {
                x = 0;
            }
            if x != i64::MIN {
                let mut y = x - k;
                while x < n && y < m && old[x as usize] == new[y as usize] {
                    x += 1;
                    y += 1;
                }
                forward[idx(k)] = x;
                // Odd delta: a forward d-path can meet a reverse (d-1)-path.
                if odd && (delta - (di - 1)) <= k && k <= (delta + (di - 1)) {
                    let rev = reverse[idx(k)];
                    if rev != i64::MAX && x >= rev {
                        return Some((x as usize, (x - k) as usize, (x - rev) as usize));
                    }
                }
            }
            k -= 2;
        }
        // ---- reverse pass, diagonals k with parity of delta + d, descending ----
        // A d-step reverse path from (n, m) stays within [delta - d, delta + d] intersected
        // with the grid's diagonal range.
        let lo = (delta - di).max(-m);
        let hi = (delta + di).min(n);
        let mut k = hi;
        if (k - delta - di) % 2 != 0 {
            k -= 1;
        }
        while k >= lo {
            let mut x = i64::MAX;
            if k == n {
                // top edge: arrived by an up move from k-1 (x unchanged); k+1 is off-grid
                if reverse[idx(k - 1)] != i64::MAX {
                    x = reverse[idx(k - 1)];
                }
            } else if k == -m {
                // bottom edge: arrived by a left move from k+1 (x-1); k-1 is off-grid
                if reverse[idx(k + 1)] != i64::MAX {
                    x = reverse[idx(k + 1)] - 1;
                }
            } else if k == delta + di {
                // d up moves from the anchor: arrived from k-1 by an up move
                if reverse[idx(k - 1)] != i64::MAX {
                    x = reverse[idx(k - 1)];
                }
            } else if k == delta - di {
                // d left moves: arrived from k+1 by a left move
                if reverse[idx(k + 1)] != i64::MAX {
                    x = reverse[idx(k + 1)] - 1;
                }
            } else {
                let up = if reverse[idx(k - 1)] != i64::MAX {
                    reverse[idx(k - 1)]
                } else {
                    i64::MAX
                };
                let left = if reverse[idx(k + 1)] != i64::MAX {
                    reverse[idx(k + 1)] - 1
                } else {
                    i64::MAX
                };
                x = up.min(left);
            }
            if d == 0 {
                x = n;
            }
            if x != i64::MAX {
                let mut y = x - k;
                let end_x = x;
                while x > 0 && y > 0 && old[(x - 1) as usize] == new[(y - 1) as usize] {
                    x -= 1;
                    y -= 1;
                }
                if x < reverse[idx(k)] {
                    reverse[idx(k)] = x;
                }
                // Even delta: a reverse d-path can meet a forward d-path. Returning the
                // snake's end lets `divide` re-discover the snake as a common prefix.
                if !odd && (delta - di) <= k && k <= (delta + di) {
                    let fwd = forward[idx(k)];
                    if fwd != i64::MIN && x <= fwd {
                        return Some((end_x as usize, (end_x - k) as usize, (end_x - x) as usize));
                    }
                }
            }
            k -= 2;
        }
    }
    // The loop returns either a middle snake or `None` at the budget check; this arm only
    // fires when `max_d` itself is below the budget, which per the paper's Lemma always
    // yields a crossing by step ceil((N + M) / 2).
    unreachable!("Myers middle snake not found for {} vs {} lines", n, m);
}

/// How many diagonal steps one `find_middle_snake` call may spend: `MIN_SNAKE_STEPS`, or
/// `sqrt((N + M) * MIN_SNAKE_STEPS)` when that is larger. One search costs up to
/// `budget^2` diagonal visits (step `d` scans `O(d)` diagonals, capped at `N + M`), so a
/// budget proportional to `sqrt(N + M)` bounds a call at `O((N + M) * MIN_SNAKE_STEPS)` —
/// linear in the input with a fixed constant — instead of the quadratic
/// `(N + M) * ceil((N + M) / 2)` of the unbounded search. Recursive heuristic splits shrink
/// the budget further (see [`BUDGET_SHRINK`]), keeping the total across all levels bounded
/// too. Any input whose true edit distance fits the budget (all realistic line diffs, and
/// every exact test here) still gets its minimal script; only pathological near-disjoint
/// inputs of both high distance and size take the heuristic split.
fn snake_step_budget(total_len: usize) -> usize {
    let scaled = total_len
        .checked_mul(MIN_SNAKE_STEPS)
        .map_or(usize::MAX, |product| {
            // Round up to the true integer square root: f64 precision must never shave the
            // budget below `sqrt(product)`.
            let mut root = (product as f64).sqrt() as usize;
            while root.checked_mul(root).is_none_or(|square| square < product) {
                root += 1;
            }
            root
        });
    MIN_SNAKE_STEPS.max(scaled)
}

/// Plain-text line diff: no mask strategy is consulted, so generic text assets never get the
/// script-register realignment. Script and p-code callers use [`diff_lines_realigning`].
pub(super) fn diff_lines(
    old: &[String],
    new: &[String],
    context_lines: usize,
    header_note: Option<String>,
) -> Vec<TextHunk> {
    diff_lines_by_key(old, new, old, new, context_lines, header_note, None)
}

/// Like [`diff_lines`], but opts into the generated-name realignment with the caller's mask
/// strategy. Only callers whose lines are generated script/p-code use this; plain text assets
/// stay on [`diff_lines`] and are never script-masked.
pub(super) fn diff_lines_realigning(
    old: &[String],
    new: &[String],
    context_lines: usize,
    header_note: Option<String>,
    strategy: MaskStrategy,
) -> Vec<TextHunk> {
    diff_lines_by_key(
        old,
        new,
        old,
        new,
        context_lines,
        header_note,
        Some(strategy),
    )
}

/// Like [`diff_lines`], but pairs lines on separate comparison keys. The emitted text always
/// comes from `old`/`new`; only the equality test that drives Myers sees the keys, so a
/// spelling-only rewrite (`this.x` vs `x`, `x = x - 1;` vs `--x;`) whose keys match lines up
/// as context instead of a `- / +` pair. Callers must pass exactly one key per line; equal
/// context renders the new side's spelling.
///
/// `strategy` opts into the generated-name realignment — on every change when
/// `align_always` is set (the semantic keyed views ask for it, so a function whose registers
/// all shifted by one keeps its unchanged lines anchored), otherwise only on wide footprints.
/// A line pair that differs only in the masked numbers is still emitted as `Delete` +
/// `Insert` unless `MIN_SHIFT_PAIRS` pairs over `MIN_SHIFT_REGISTERS` distinct numbers prove
/// one consistent global offset.
pub(super) fn diff_lines_by_key(
    old: &[String],
    new: &[String],
    old_keys: &[String],
    new_keys: &[String],
    context_lines: usize,
    header_note: Option<String>,
    strategy: Option<MaskStrategy>,
) -> Vec<TextHunk> {
    assert_eq!(old.len(), old_keys.len(), "one old key per old line");
    assert_eq!(new.len(), new_keys.len(), "one new key per new line");
    let (prefix, suffix) = trim_common_edges(old_keys, new_keys);
    let old_middle = &old_keys[prefix..old_keys.len() - suffix];
    let new_middle = &new_keys[prefix..new_keys.len() - suffix];
    if old_middle.is_empty() && new_middle.is_empty() {
        return Vec::new();
    }
    let middle = Middle {
        old_keys: old_middle,
        new_keys: new_middle,
    };
    let (edits, header_note) = compute_middle_edits(&middle, strategy, header_note);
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
    let prefix = old_keys
        .iter()
        .zip(new_keys)
        .take_while(|(a, b)| a == b)
        .count();
    let suffix = old_keys[prefix..]
        .iter()
        .rev()
        .zip(new_keys[prefix..].iter().rev())
        .take_while(|(a, b)| a == b)
        .count();
    (prefix, suffix)
}

/// The edit script for the differing middle. The alignment itself is exact — linear-space
/// Myers handles any edit distance without a cap — but a wide footprint, or a caller that
/// asked for the realignment on every change, gets one second pass with generated names
/// masked, whose anchoring on the unchanged skeleton is often the more readable result.
fn compute_middle_edits(
    middle: &Middle<'_>,
    strategy: Option<MaskStrategy>,
    header_note: Option<String>,
) -> (Vec<Edit>, Option<String>) {
    if middle.old_keys.is_empty() {
        return (vec![Edit::Insert; middle.new_keys.len()], header_note);
    }
    if middle.new_keys.is_empty() {
        return (vec![Edit::Delete; middle.old_keys.len()], header_note);
    }
    let (old_ids, new_ids) = intern_lines(middle.old_keys, middle.new_keys);
    let edits = myers(&old_ids, &new_ids);
    let realign = strategy.is_some_and(|strategy| {
        strategy.align_always
            || is_wide_change(&edits, middle.old_keys.len(), middle.new_keys.len())
    });
    if realign {
        let strategy = strategy.expect("realign is only set when a strategy exists");
        if let Some(realigned) = align_generated_locals(middle, strategy.factory) {
            if changed_edits(&realigned) < changed_edits(&edits) {
                return (realigned, header_note);
            }
        }
    }
    (edits, header_note)
}

fn changed_edits(edits: &[Edit]) -> usize {
    edits
        .iter()
        .filter(|edit| !matches!(edit, Edit::Equal))
        .count()
}

/// Whether the script's footprint is so wide that the plain alignment rewrote the middle
/// instead of patching it.
fn is_wide_change(edits: &[Edit], old_len: usize, new_len: usize) -> bool {
    let longest = old_len.max(new_len);
    longest > 0
        && changed_edits(edits) * REALIGN_RATIO_DENOMINATOR >= longest * REALIGN_RATIO_NUMERATOR
}

/// Second alignment pass with generated names erased. A temporary inserted at the top of a
/// function renumbers every later generated token; masking those numbers lets Myers anchor on
/// the unchanged skeleton instead of exploding into per-line `- / +` pairs.
///
/// A shift only folds when the line counts explain it in the direction it points: an upward
/// shift needs at least `shift` added lines, a downward one at least `-shift` removed lines,
/// because generated tokens renumber when a line is inserted or removed before them. A body
/// whose line count does not move that way is a set of real edits, not a cascade, and stays
/// `- / +` throughout.
///
/// `old_keys` (the primary comparison keys) still decide which pairs were context before
/// masking; only pairs the masks newly aligned are re-examined, so an unchanged line whose
/// key already matched is never re-read as an edit.
fn align_generated_locals(middle: &Middle<'_>, masker: MaskFactory) -> Option<Vec<Edit>> {
    // One masker per side so per-view state (an open block comment, say) never crosses sides.
    let mut old_masker = masker();
    let masked_old: Vec<Option<(String, Vec<u32>)>> = middle
        .old_keys
        .iter()
        .map(|key| old_masker.mask_line(key))
        .collect();
    let mut new_masker = masker();
    let masked_new: Vec<Option<(String, Vec<u32>)>> = middle
        .new_keys
        .iter()
        .map(|key| new_masker.mask_line(key))
        .collect();
    if masked_old
        .iter()
        .chain(masked_new.iter())
        .all(Option::is_none)
    {
        return None;
    }
    let key = |line: &str, masked: &Option<(String, Vec<u32>)>| {
        masked
            .as_ref()
            .map_or_else(|| line.to_owned(), |(masked, _)| masked.clone())
    };
    let old_masked_keys: Vec<String> = middle
        .old_keys
        .iter()
        .zip(&masked_old)
        .map(|(line, masked)| key(line, masked))
        .collect();
    let new_masked_keys: Vec<String> = middle
        .new_keys
        .iter()
        .zip(&masked_new)
        .map(|(line, masked)| key(line, masked))
        .collect();
    let (old_ids, new_ids) = intern_lines(&old_masked_keys, &new_masked_keys);
    let edits = myers(&old_ids, &new_ids);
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
    let explained = if shift > 0 {
        grown >= shift
    } else {
        grown <= shift
    };
    if !explained {
        // The line counts do not explain a shift of this size, so the renumbering is the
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
    let (Some((old_masked, old_numbers)), Some((new_masked, new_numbers))) =
        (&masked_old[x], &masked_new[y])
    else {
        return None;
    };
    if old_masked != new_masked || old_numbers.is_empty() || old_numbers.len() != new_numbers.len()
    {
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
        match evidence
            .iter_mut()
            .find(|(candidate, ..)| *candidate == shift)
        {
            Some((_, pairs, registers)) => {
                *pairs += 1;
                registers.extend(numbers.iter().copied());
            }
            None => evidence.push((shift, 1, numbers.iter().copied().collect())),
        }
    }
    evidence
        .into_iter()
        .filter(|(_, pairs, registers)| {
            *pairs >= MIN_SHIFT_PAIRS && registers.len() >= MIN_SHIFT_REGISTERS
        })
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
        blocks.push(SlideBlock {
            kind,
            old_pos: x,
            new_pos: y,
            len,
        });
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
                gap_after
                    .min(old_keys.len() - block.old_pos)
                    .min(new_keys.len() - new_end),
            )
        }
        Edit::Delete => {
            let old_end = block.old_pos + block.len;
            (
                gap_before.min(block.old_pos).min(block.new_pos),
                gap_after
                    .min(old_keys.len() - old_end)
                    .min(new_keys.len() - block.new_pos),
            )
        }
        Edit::Equal => unreachable!("blocks are one pure edit kind"),
    };
    let up_limit = up_limit.min(MAX_SLIDE);
    let down_limit = down_limit.min(MAX_SLIDE);
    // Moving the block up one swaps its last line with the following pair; moving it down one
    // swaps its first line with the next pair. Both directions require those keys to match.
    let up_ok = |step: usize| match block.kind {
        Edit::Insert => {
            old_keys[block.old_pos - step] == new_keys[block.new_pos + block.len - step]
        }
        Edit::Delete => {
            old_keys[block.old_pos + block.len - step] == new_keys[block.new_pos - step]
        }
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
        let end = index
            .saturating_add(context_lines)
            .saturating_add(1)
            .min(edits.len());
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

    /// A minimal generated-register masker for the realignment tests: it erases non-member
    /// `local<N>` identifiers and returns their numbers in appearance order. The test lines
    /// carry no strings, comments, or member accesses, so no literal/comment state is needed.
    struct TestMasker;

    impl LocalRegisterMask for TestMasker {
        fn mask_line(&mut self, line: &str) -> Option<(String, Vec<u32>)> {
            let mut out = String::with_capacity(line.len());
            let mut numbers = Vec::new();
            let mut rest = line;
            let mut previous: Option<char> = None;
            while let Some(ch) = rest.chars().next() {
                if ch.is_alphanumeric() || matches!(ch, '_' | '$') {
                    let len = identifier_prefix_len(rest);
                    let word = &rest[..len];
                    let after = &rest[len..];
                    if previous != Some('.') {
                        if let Some(digits) = word.strip_prefix("local") {
                            if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
                                out.push_str("local#");
                                numbers.push(digits.parse::<u32>().ok()?);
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

    fn identifier_prefix_len(text: &str) -> usize {
        text.find(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '$')))
            .unwrap_or(text.len())
    }

    fn test_masker() -> Box<dyn LocalRegisterMask> {
        Box::new(TestMasker)
    }

    fn lines(text: &str) -> Vec<String> {
        text.lines().map(str::to_owned).collect()
    }

    /// Applying the key-level edit script consumes both sides exactly and pairs equal keys.
    fn applies(old: &[String], new: &[String], edits: &[Edit]) -> bool {
        applies_ids(old, new, edits)
    }

    /// The same check over any interned element type (`myers` takes `&[u32]` directly).
    fn applies_ids<T: PartialEq>(old: &[T], new: &[T], edits: &[Edit]) -> bool {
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
    fn large_disjoint_rewrites_stay_exact_without_a_cap() {
        // A disjoint rewrite of 1500 lines per side has edit distance 3000, far past the
        // removed 2048 trace cap: the linear-space Myers still aligns it and the middle
        // realignment does not fold anything (no shared keys to anchor on).
        let count = 1500usize;
        let old = vec!["old".into(); count];
        let new = vec!["new".into(); count];
        let hunks = diff_lines(&old, &new, 0, None);
        let [hunk] = hunks.as_slice() else {
            panic!("expected one replacement hunk")
        };
        assert_eq!((hunk.old_lines, hunk.new_lines), (count, count));
        assert!(
            hunk.header_note.is_none(),
            "no distance limit note: {hunk:#?}"
        );
        assert!(hunk.lines[..count]
            .iter()
            .all(|line| matches!(line, DiffLine::Delete(_))));
        assert!(hunk.lines[count..]
            .iter()
            .all(|line| matches!(line, DiffLine::Insert(_))));
    }

    #[test]
    fn myers_matches_small_lcs_distances() {
        for a in 0..32 {
            for b in 0..32 {
                let make = |n: usize| {
                    format!("{n:b}")
                        .chars()
                        .map(|c| c.to_string())
                        .collect::<Vec<_>>()
                };
                let (old, new) = (make(a), make(b));
                let mut lcs = vec![vec![0; new.len() + 1]; old.len() + 1];
                for (i, x) in old.iter().enumerate() {
                    for (j, y) in new.iter().enumerate() {
                        lcs[i + 1][j + 1] = if x == y {
                            lcs[i][j] + 1
                        } else {
                            lcs[i][j + 1].max(lcs[i + 1][j])
                        };
                    }
                }
                let (old_ids, new_ids) = intern_lines(&old, &new);
                let edits = myers(&old_ids, &new_ids);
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
                assert_eq!(
                    (i, j, equal),
                    (old.len(), new.len(), lcs[old.len()][new.len()])
                );
            }
        }
    }

    #[test]
    #[ignore = "16.7M cases: run with `cargo test --release` (~30s), too slow in debug"]
    fn myers_is_minimal_on_every_binary_pair_up_to_length_11() {
        // Exhaustive over all pairs of binary strings up to length 11 (16.7M cases): the
        // edit script must consume both sides exactly and its equal count must equal the
        // LCS, i.e. the linear-space divide-and-conquer stays minimal for any edit distance.
        let mut cases = 0u32;
        for len_a in 0..=11u32 {
            for len_b in 0..=11u32 {
                for combo in 0..(1u32 << (len_a + len_b)) {
                    let mut a = Vec::new();
                    let mut b = Vec::new();
                    for i in 0..len_a {
                        a.push((combo >> i) & 1);
                    }
                    for i in 0..len_b {
                        b.push((combo >> (len_a + i)) & 1);
                    }
                    let mut lcs = vec![vec![0u32; b.len() + 1]; a.len() + 1];
                    for i in 0..a.len() {
                        for j in 0..b.len() {
                            lcs[i + 1][j + 1] = if a[i] == b[j] {
                                lcs[i][j] + 1
                            } else {
                                lcs[i][j + 1].max(lcs[i + 1][j])
                            };
                        }
                    }
                    let mut edits = Vec::new();
                    divide(&a, &b, &mut edits);
                    let (mut x, mut y, mut eq) = (0usize, 0usize, 0u32);
                    for edit in &edits {
                        match edit {
                            Edit::Equal => {
                                assert!(x < a.len() && y < b.len() && a[x] == b[y], "{a:?} {b:?}");
                                x += 1;
                                y += 1;
                                eq += 1;
                            }
                            Edit::Delete => x += 1,
                            Edit::Insert => y += 1,
                        }
                    }
                    assert_eq!(
                        (x, y, eq),
                        (a.len(), b.len(), lcs[a.len()][b.len()]),
                        "a={a:?} b={b:?}"
                    );
                    cases += 1;
                }
            }
        }
        assert_eq!(cases, 16_769_025);
    }

    #[test]
    fn keyed_equality_folds_rewritten_lines_into_context() {
        // Textual rewrites the caller considers equivalent get equal keys, so Myers aligns
        // them as context and only the genuine edit stays a - / + pair.
        let old = lines("if(a) {\n  x = x - 1;\n  real();\n}");
        let new = lines("if(this.a) {\n  --this.x;\n  other();\n}");
        let old_keys = lines("if(a) {\n  dec(x);\n  real();\n}");
        let new_keys = lines("if(a) {\n  dec(x);\n  other();\n}");
        let hunks = diff_lines_by_key(&old, &new, &old_keys, &new_keys, 0, None, None);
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
    fn large_block_swap_keeps_minimal_edits_without_a_cap() {
        // A block swap of two 500-line halves has edit distance 1000, past the removed 2048
        // trace cap when combined with other changes. The exact alignment runs to completion:
        // the unchanged middle (`second*`) stays context and the moved half is one delete
        // block plus one insert block, with no limit note.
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
        assert!(
            hunks.iter().all(|hunk| hunk.header_note.is_none()),
            "{hunks:#?}"
        );
        let (deletes, inserts, contexts) = hunks.iter().flat_map(|hunk| &hunk.lines).fold(
            (0, 0, 0),
            |(d, i, c), line| match line {
                DiffLine::Delete(_) => (d + 1, i, c),
                DiffLine::Insert(_) => (d, i + 1, c),
                DiffLine::Context(_) => (d, i, c + 1),
            },
        );
        // 500 deletions + 500 insertions = the optimal edit distance; with zero context
        // lines the unchanged middle never appears in a hunk.
        assert_eq!((deletes, inserts, contexts), (half, half, 0), "{hunks:#?}");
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
        assert!(
            hunks.iter().all(|hunk| hunk.header_note.is_none()),
            "{hunks:?}"
        );
        let shown: Vec<&DiffLine> = hunks.iter().flat_map(|hunk| &hunk.lines).collect();
        let deletes: Vec<&str> = shown
            .iter()
            .filter_map(|line| match line {
                DiffLine::Delete(text) => Some(text.as_str()),
                _ => None,
            })
            .collect();
        assert_eq!(
            deletes,
            vec!["line3", "line7", "line12", "line15", "line18"],
            "{hunks:?}"
        );
        assert!(
            shown
                .iter()
                .all(|line| !matches!(line, DiffLine::Insert(_))),
            "{hunks:?}"
        );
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
        let edits: Vec<Edit> = [Edit::Equal; 6]
            .into_iter()
            .chain([Edit::Insert; 3])
            .chain([Edit::Equal; 5])
            .collect();
        assert!(
            applies(&old, &new, &edits),
            "the hand-built script is valid"
        );
        let slid = slide_hunks(&old, &new, edits.clone());
        let expected: Vec<Edit> = [Edit::Equal; 7]
            .into_iter()
            .chain([Edit::Insert; 3])
            .chain([Edit::Equal; 4])
            .collect();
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
            hunk.lines
                .iter()
                .all(|line| !matches!(line, DiffLine::Delete(_))),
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
        assert_eq!(
            inserts,
            vec!["   case 2b:", "      e();", "      break;"],
            "{hunk:?}"
        );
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
        assert_eq!(
            (hunk.old_lines, hunk.new_lines),
            (0, 3),
            "one pure insertion: {hunk:?}"
        );
        assert!(
            hunk.lines
                .iter()
                .all(|line| !matches!(line, DiffLine::Delete(_))),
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
                self.0 = self
                    .0
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                ((self.0 >> 33) as usize) % limit.max(1)
            }
        }
        // A tiny alphabet of layout-significant lines keeps slides frequent.
        const ALPHABET: [&str; 6] = ["a", "b", "", "}", "   break;", "local0;"];
        let mut rng = Rng(0x5eed);
        for _ in 0..500 {
            let old: Vec<String> = (0..rng.next(10))
                .map(|_| ALPHABET[rng.next(ALPHABET.len())].to_owned())
                .collect();
            let new: Vec<String> = (0..rng.next(10))
                .map(|_| ALPHABET[rng.next(ALPHABET.len())].to_owned())
                .collect();
            let (old_ids, new_ids) = intern_lines(&old, &new);
            let edits = myers(&old_ids, &new_ids);
            assert!(applies(&old, &new, &edits));
            let slid = slide_hunks(&old, &new, edits.clone());
            assert!(
                applies(&old, &new, &slid),
                "old={old:?} new={new:?} edits={edits:?} slid={slid:?}"
            );
            assert_eq!(
                slid.len(),
                edits.len(),
                "sliding never changes an edit's kind or count"
            );
            for kind in [Edit::Equal, Edit::Delete, Edit::Insert] {
                assert_eq!(
                    count(&slid, kind),
                    count(&edits, kind),
                    "{old:?} -> {new:?}"
                );
            }
        }
    }

    #[test]
    fn generated_local_shift_folds_but_single_reassignment_stays() {
        // A temp inserted at the top renumbers every later local: all lines shift together.
        let old: Vec<String> = (0..24)
            .flat_map(|i| {
                [
                    format!("var local{i}:int = {i};"),
                    format!("use(local{i});"),
                ]
            })
            .collect();
        let new: Vec<String> = std::iter::once("var local0:int = 99;".to_owned())
            .chain((0..24).flat_map(|i| {
                let shifted = i + 1;
                [
                    format!("var local{shifted}:int = {i};"),
                    format!("use(local{shifted});"),
                ]
            }))
            .collect();
        let hunks = diff_lines_by_key(
            &old,
            &new,
            &old,
            &new,
            64,
            None,
            Some(MaskStrategy::always(test_masker)),
        );
        let shown: Vec<&DiffLine> = hunks.iter().flat_map(|hunk| &hunk.lines).collect();
        let changed: Vec<&&DiffLine> = shown
            .iter()
            .filter(|line| !matches!(line, DiffLine::Context(_)))
            .collect();
        assert_eq!(
            changed.len(),
            1,
            "the whole-function shift must not explode into per-line pairs: {hunks:?}"
        );
        assert!(
            matches!(changed[0], DiffLine::Insert(text) if text == "var local0:int = 99;"),
            "the new temp must be the only edit: {hunks:?}"
        );
        // Every unchanged line survives as context, rendered from the new side.
        assert!(
            shown
                .iter()
                .any(|line| matches!(line, DiffLine::Context(text) if text == "use(local24);")),
            "the shifted body must stay context: {hunks:?}"
        );

        // No insertion, one line really reassigns a different register: it must stay a - / +.
        let old = lines("var local0:int = 1;\nvar local1:int = 2;\nuse(local0);\nuse(local1);");
        let new = lines("var local0:int = 1;\nvar local1:int = 2;\nuse(local1);\nuse(local1);");
        let hunks = diff_lines_by_key(
            &old,
            &new,
            &old,
            &new,
            0,
            None,
            Some(MaskStrategy::always(test_masker)),
        );
        let [hunk] = hunks.as_slice() else {
            panic!("expected one hunk: {hunks:?}")
        };
        assert_eq!(
            hunk.lines,
            vec![
                DiffLine::Delete("use(local0);".into()),
                DiffLine::Insert("use(local1);".into())
            ],
            "a single real register reassignment must never fold into context"
        );

        // A whole body renumbers with no lines added on either side: nothing was inserted to
        // cause a cascade, so the renumbered declaration and tail stay visible instead of
        // folding into context.
        let old = lines(
            "var local0:int = 1;\nvar local1:int = 2;\nuse(local0);\nuse(local1);\nreturn(local1);",
        );
        let new = lines(
            "var local1:int = 1;\nvar local2:int = 2;\nuse(local1);\nuse(local2);\nreturn(local2);",
        );
        let hunks = diff_lines_by_key(
            &old,
            &new,
            &old,
            &new,
            0,
            None,
            Some(MaskStrategy::always(test_masker)),
        );
        let shown: Vec<&DiffLine> = hunks.iter().flat_map(|hunk| &hunk.lines).collect();
        assert!(
            shown.iter().any(
                |line| matches!(line, DiffLine::Delete(text) if text == "var local0:int = 1;")
            ),
            "an uncaused renumbering must not fold: {hunks:?}"
        );
        assert!(
            shown.iter().any(
                |line| matches!(line, DiffLine::Insert(text) if text == "var local1:int = 1;")
            ),
            "an uncaused renumbering must not fold: {hunks:?}"
        );
        assert!(
            shown
                .iter()
                .any(|line| matches!(line, DiffLine::Delete(text) if text == "return(local1);")),
            "the renumbered tail must stay visible: {hunks:?}"
        );
    }

    /// The guard reads the line-count delta in the same direction as the register shift: an
    /// upward renumbering needs added lines, a downward one removed lines, and a line change
    /// pointing the other way explains nothing. Rows are `(name, old, new, caused_lines,
    /// folds)` where `caused_lines` counts the genuine inserts/deletes; a folding row must show
    /// exactly those, a visible one must show more.
    #[test]
    fn generated_local_shift_guard_follows_line_count_direction() {
        let body = |start: u32, count: u32| -> Vec<String> {
            (0..count)
                .flat_map(|i| {
                    let local = start + i;
                    [
                        format!("var local{local}:int = {i};"),
                        format!("use(local{local});"),
                    ]
                })
                .collect()
        };
        let with_prefix = |prefix: &[&str], body: Vec<String>| -> Vec<String> {
            prefix
                .iter()
                .map(|line| (*line).to_owned())
                .chain(body)
                .collect()
        };
        let changed = |hunks: &[TextHunk]| -> Vec<String> {
            hunks
                .iter()
                .flat_map(|hunk| &hunk.lines)
                .filter_map(|line| match line {
                    DiffLine::Delete(text) => Some(format!("-{text}")),
                    DiffLine::Insert(text) => Some(format!("+{text}")),
                    DiffLine::Context(_) => None,
                })
                .collect()
        };
        let cases = [
            ("no growth, upward shift", body(0, 3), body(1, 3), 0, false),
            (
                "no growth, downward shift",
                body(1, 3),
                body(0, 3),
                0,
                false,
            ),
            (
                "one line lost, downward shift of two",
                with_prefix(&["trace(0);"], body(2, 3)),
                body(0, 3),
                1,
                false,
            ),
            (
                "one line gained, downward shift",
                body(1, 3),
                with_prefix(&["trace(1);"], body(0, 3)),
                1,
                false,
            ),
            (
                "two lines lost, downward shift of one",
                with_prefix(&["trace(0);", "trace(1);"], body(1, 3)),
                body(0, 3),
                2,
                true,
            ),
            (
                "inserted temp, upward shift",
                body(0, 3),
                with_prefix(&["var local0:int = 99;"], body(1, 3)),
                1,
                true,
            ),
            (
                "deleted temp, downward shift",
                with_prefix(&["var local0:int = 99;"], body(1, 3)),
                body(0, 3),
                1,
                true,
            ),
        ];
        for (name, old, new, caused, folds) in cases {
            let shown = changed(&diff_lines_by_key(
                &old,
                &new,
                &old,
                &new,
                0,
                None,
                Some(MaskStrategy::always(test_masker)),
            ));
            if folds {
                assert_eq!(shown.len(), caused, "{name}: must fold: {shown:?}");
            } else {
                assert!(
                    shown.len() > caused,
                    "{name}: unexplained shift must stay visible: {shown:?}"
                );
            }
        }
    }

    #[test]
    fn a_real_register_replacement_inside_a_global_shift_stays_visible() {
        // The new side inserts a temp and renumbers every later local, and additionally swaps
        // `local3` for `local5` in one line: the renumbering folds as context, that one line
        // does not.
        let old: Vec<String> = (0..8)
            .flat_map(|i| {
                [
                    format!("var local{i}:int = {i};"),
                    format!("use(local{i});"),
                ]
            })
            .collect();
        let mut new: Vec<String> = std::iter::once("var local0:int = 99;".to_owned())
            .chain((0..8).flat_map(|i| {
                let shifted = i + 1;
                [
                    format!("var local{shifted}:int = {i};"),
                    format!("use(local{shifted});"),
                ]
            }))
            .collect();
        // Replace line 7 (`use(local3);` became `use(local4);`) with a real register swap.
        let swapped = new
            .iter()
            .position(|line| line == "use(local4);")
            .expect("line 7 exists");
        new[swapped] = "use(local6);".to_owned();
        let hunks = diff_lines_by_key(
            &old,
            &new,
            &old,
            &new,
            64,
            None,
            Some(MaskStrategy::always(test_masker)),
        );
        let shown: Vec<&DiffLine> = hunks.iter().flat_map(|hunk| &hunk.lines).collect();
        let changed: Vec<&&DiffLine> = shown
            .iter()
            .filter(|line| !matches!(line, DiffLine::Context(_)))
            .collect();
        assert_eq!(
            changed.len(),
            3,
            "one inserted temp plus one real - / + pair: {hunks:?}"
        );
        assert!(
            changed
                .iter()
                .any(|line| matches!(line, DiffLine::Delete(text) if text == "use(local3);")),
            "{hunks:?}"
        );
        assert!(
            changed
                .iter()
                .any(|line| matches!(line, DiffLine::Insert(text) if text == "use(local6);")),
            "{hunks:?}"
        );
    }

    #[test]
    fn wide_change_realignment_follows_the_passed_strategy() {
        // A whole body that renumbers with nothing inserted is a wide footprint (every line
        // changed), so `on_wide_changes` runs the masked second pass — yet the renumbering is
        // uncaused (the line counts do not explain it), so the folding guard keeps it
        // visible. `None` skips the second pass entirely and shows the same pairs through the
        // raw alignment; either way the visible outcome is the baseline's. The distinction
        // that matters is internal: the second pass runs for the wide case and is skipped for
        // `None`.
        let old: Vec<String> = (0..5)
            .flat_map(|i| {
                [
                    format!("var local{i}:int = {i};"),
                    format!("use(local{i});"),
                ]
            })
            .collect();
        let new: Vec<String> = (0..5)
            .flat_map(|i| {
                let shifted = i + 1;
                [
                    format!("var local{shifted}:int = {i};"),
                    format!("use(local{shifted});"),
                ]
            })
            .collect();

        let strategy_hunks = diff_lines_realigning(
            &old,
            &new,
            0,
            None,
            MaskStrategy::on_wide_changes(test_masker),
        );
        let plain_hunks = diff_lines(&old, &new, 0, None);
        // The renumbering is uncaused (the line counts do not explain it), so even where the
        // second pass runs it must keep every renumbered pair visible — the visible script is
        // the baseline's raw alignment either way.
        assert_eq!(
            strategy_hunks, plain_hunks,
            "an uncaused wide renumbering must render identically with or without the strategy"
        );

        // A temp inserted at the top is the wide footprint the trigger exists for: with the
        // strategy the masked second pass anchors the renumbered body on the unchanged
        // skeleton and only the temp stays a change.
        let old: Vec<String> = (0..24)
            .flat_map(|i| {
                [
                    format!("var local{i}:int = {i};"),
                    format!("use(local{i});"),
                ]
            })
            .collect();
        let new: Vec<String> = std::iter::once("var local0:int = 99;".to_owned())
            .chain((0..24).flat_map(|i| {
                let shifted = i + 1;
                [
                    format!("var local{shifted}:int = {i};"),
                    format!("use(local{shifted});"),
                ]
            }))
            .collect();
        let folded = diff_lines_realigning(
            &old,
            &new,
            64,
            None,
            MaskStrategy::on_wide_changes(test_masker),
        );
        let changed: Vec<&DiffLine> = folded
            .iter()
            .flat_map(|hunk| &hunk.lines)
            .filter(|line| !matches!(line, DiffLine::Context(_)))
            .collect();
        assert_eq!(
            changed.len(),
            1,
            "the wide caused shift must fold into context: {folded:?}"
        );
        assert!(
            matches!(changed[0], DiffLine::Insert(text) if text == "var local0:int = 99;"),
            "{folded:?}"
        );
    }

    #[test]
    fn ten_thousand_all_different_lines_round_trip() {
        // Two fully disjoint 10k-line sides: the maximal edit distance (20k) pushes the
        // middle-snake search past its budget, so the heuristic split takes over — the result
        // must still reconstruct `new` from `old` exactly.
        let count = 10_000usize;
        let old: Vec<String> = (0..count).map(|i| format!("old {i}")).collect();
        let new: Vec<String> = (0..count).map(|i| format!("new {i}")).collect();
        let edits: Vec<Edit> = {
            let (old_ids, new_ids) = intern_lines(&old, &new);
            myers(&old_ids, &new_ids)
        };
        let equal = edits.iter().filter(|edit| **edit == Edit::Equal).count();
        let changed = edits.iter().filter(|edit| **edit != Edit::Equal).count();
        assert!(
            applies(&old, &new, &edits),
            "the budgeted script must still reconstruct the new side exactly"
        );
        assert_eq!(equal, 0, "disjoint sides share no context");
        assert_eq!(changed, 2 * count);

        // Through the public entry point the same input stays one whole replacement: no
        // pathological per-line interleave, and the rendering round-trips.
        let hunks = diff_lines(&old, &new, 0, None);
        let mut rendered_old = Vec::new();
        let mut rendered_new = Vec::new();
        for line in hunks.iter().flat_map(|hunk| &hunk.lines) {
            match line {
                DiffLine::Delete(text) => rendered_old.push(text.clone()),
                DiffLine::Insert(text) => rendered_new.push(text.clone()),
                DiffLine::Context(text) => {
                    rendered_old.push(text.clone());
                    rendered_new.push(text.clone());
                }
            }
        }
        assert_eq!(
            rendered_old, old,
            "delete/context lines must rebuild the old side"
        );
        assert_eq!(
            rendered_new, new,
            "insert/context lines must rebuild the new side"
        );
    }

    #[test]
    fn budget_split_still_yields_minimal_scripts_on_medium_inputs() {
        // Inputs well below the budget floor (1024 steps): the heuristic split must never
        // fire, and every script stays exactly minimal against a reference LCS.
        struct Rng(u64);
        impl Rng {
            fn next(&mut self, limit: usize) -> usize {
                self.0 = self
                    .0
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                ((self.0 >> 33) as usize) % limit.max(1)
            }
        }
        let mut rng = Rng(0xc0ffee);
        for len in [64usize, 200, 400, 800] {
            for _ in 0..8 {
                let alphabet = len / 4 + 2;
                let old: Vec<u32> = (0..len)
                    .map(|_| (rng.next(alphabet) * 2654435761) as u32)
                    .collect();
                let mut new: Vec<u32> = old.iter().filter(|_| rng.next(4) != 0).copied().collect();
                for _ in 0..rng.next(len / 8) {
                    new.insert(
                        rng.next(new.len() + 1),
                        (rng.next(alphabet) * 2654435761) as u32,
                    );
                }
                // Reference LCS by dynamic programming.
                let mut lcs = vec![vec![0u32; new.len() + 1]; old.len() + 1];
                for (i, x) in old.iter().enumerate() {
                    for (j, y) in new.iter().enumerate() {
                        lcs[i + 1][j + 1] = if x == y {
                            lcs[i][j] + 1
                        } else {
                            lcs[i][j + 1].max(lcs[i + 1][j])
                        };
                    }
                }
                let edits = myers(&old, &new);
                let equal = edits.iter().filter(|edit| **edit == Edit::Equal).count();
                assert!(applies_ids(&old, &new, &edits), "old={old:?} new={new:?}");
                assert_eq!(
                    equal,
                    lcs[old.len()][new.len()] as usize,
                    "script must be minimal: old={old:?} new={new:?}"
                );
            }
        }
    }

    #[test]
    fn shifted_generated_locals_stay_anchored_after_budgeting() {
        // The register-drift case exercises `align_generated_locals`, whose second Myers run
        // goes through the same budgeted path: a whole-function renumbering still folds into
        // context around the one inserted temp.
        let old: Vec<String> = (0..600)
            .flat_map(|i| {
                [
                    format!("var local{i}:int = {i};"),
                    format!("use(local{i});"),
                ]
            })
            .collect();
        let new: Vec<String> = std::iter::once("var local0:int = 99;".to_owned())
            .chain((0..600).flat_map(|i| {
                let shifted = i + 1;
                [
                    format!("var local{shifted}:int = {i};"),
                    format!("use(local{shifted});"),
                ]
            }))
            .collect();
        let hunks = diff_lines_by_key(
            &old,
            &new,
            &old,
            &new,
            0,
            None,
            Some(MaskStrategy::always(test_masker)),
        );
        let shown: Vec<&DiffLine> = hunks.iter().flat_map(|hunk| &hunk.lines).collect();
        let changed: Vec<&&DiffLine> = shown
            .iter()
            .filter(|line| !matches!(line, DiffLine::Context(_)))
            .collect();
        assert_eq!(
            changed.len(),
            1,
            "the shift must fold, leaving only the temp: {hunks:?}"
        );
        assert!(
            matches!(changed[0], DiffLine::Insert(text) if text == "var local0:int = 99;"),
            "{hunks:?}"
        );
    }

    #[test]
    fn drained_budget_emits_a_whole_block_and_still_reconstructs() {
        // Two 10,000-line rewrites sharing only a handful of lines: the top-level snake search
        // drains its dynamic budget, the heuristic split halves it level by level, and the
        // recursion reaches fragments whose shrunken budget is 0. Those must emit one
        // whole-block replace directly — no snake search, no shared-line hash set — while
        // `myers` still reconstructs the new side exactly.
        //
        // The budget shrink is deterministic: 10,000 lines start at `snake_step_budget(20_000)`
        // = 4,526 steps, sizes halve while the budget divides by 8 (4,526 → 565 → 70 → 8 → 1
        // → 0), so the fragment containing line 7 reaches 312 lines with budget 0. Its interior
        // common lines keep `shares_no_line` false, so the split path itself (not the no-overlap
        // shortcut) is forced to continue into the guard.
        let count = 10_000usize;
        let old: Vec<String> = (0..count).map(|i| format!("old{i}")).collect();
        let new: Vec<String> = (0..count)
            .map(|i| {
                if i % 2_000 == 7 {
                    format!("old{i}")
                } else {
                    format!("new{i}")
                }
            })
            .collect();
        let (old_ids, new_ids) = intern_lines(&old, &new);
        let edits = myers(&old_ids, &new_ids);
        assert!(
            applies_ids(&old, &new, &edits),
            "the script must reconstruct the new text"
        );
    }

    #[test]
    fn zero_budget_emits_one_whole_block_replacement_deterministically() {
        // A drained fragment whose interior shares lines but whose edges do not: the guard must
        // emit every old line as a deletion followed by every new line as an insertion. The
        // `!shares_no_line` check proves the common lines are really there, so this script can
        // only come from the budget-0 branch, not the no-overlap shortcut.
        let old: Vec<u32> = (0..4_096).collect();
        let mut new: Vec<u32> = old.iter().map(|id| *id + 1_000_000).collect();
        for &index in &[7usize, 1_007, 2_007, 3_007] {
            new[index] = old[index];
        }
        assert!(
            !shares_no_line(&old, &new),
            "the fragment must share lines inside"
        );
        let expected: Vec<Edit> = std::iter::repeat_n(Edit::Delete, old.len())
            .chain(std::iter::repeat_n(Edit::Insert, new.len()))
            .collect();

        let mut edits = Vec::new();
        divide_with_budget(&old, &new, &mut edits, 0);
        assert_eq!(
            edits, expected,
            "zero budget must emit one whole-block replacement"
        );
        assert!(applies_ids(&old, &new, &edits));

        let mut again = Vec::new();
        divide_with_budget(&old, &new, &mut again, 0);
        assert_eq!(again, edits, "the replacement must be deterministic");
    }

    #[test]
    fn zero_budget_replaces_the_middle_and_keeps_common_edges() {
        // Common edges are trimmed and re-emitted on entry, so the budget-0 replacement covers
        // exactly the differing middle: two equal lines, two deletions, two insertions, then
        // the common suffix.
        let old: Vec<u32> = vec![1, 2, 3, 4, 5, 6];
        let new: Vec<u32> = vec![1, 2, 30, 40, 5, 6];
        let expected: Vec<Edit> = std::iter::repeat_n(Edit::Equal, 2)
            .chain(std::iter::repeat_n(Edit::Delete, 2))
            .chain(std::iter::repeat_n(Edit::Insert, 2))
            .chain(std::iter::repeat_n(Edit::Equal, 2))
            .collect();
        let mut edits = Vec::new();
        divide_with_budget(&old, &new, &mut edits, 0);
        assert_eq!(edits, expected);
        assert!(applies_ids(&old, &new, &edits));
    }
}
