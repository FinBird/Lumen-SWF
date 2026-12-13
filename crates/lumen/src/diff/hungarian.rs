/// Maximum supported component size for the exact matching. Beyond this the O(n^3) Hungarian
/// step dominates the greedy, and a mis-assignment deep inside a huge renaming wave is
/// unlikely to be visible; the deterministic greedy order stays there.
pub(super) const HUNGARIAN_MAX_NODES: usize = 64;

/// Maximum-weight bipartite matching over non-negative integer weights.
/// The objective is purely the sum of the matched weights: the number of matches earns
/// nothing by itself, and a single high-weight edge outranks any set of cheaper edges.
/// Cells equal to `absent` are forbidden and never appear in the result; rows whose
/// every cell is forbidden get `None`. Weights may exceed the internal sentinel — the
/// arithmetic is exact `i128`. Ties are resolved deterministically but arbitrarily.
/// Returns one column per row; unmatched rows get `None`.
pub(super) fn max_weight_matching(
    weights: &[Vec<usize>],
    absent: usize,
) -> Option<Vec<Option<usize>>> {
    if weights.is_empty() {
        return None;
    }
    let rows = weights.len();
    let cols = weights.iter().map(Vec::len).max().unwrap_or(0);
    if rows > HUNGARIAN_MAX_NODES || cols > HUNGARIAN_MAX_NODES {
        return None;
    }
    // Empty columns (every row is `[]`) leave nothing to match.
    if cols == 0 {
        return Some(vec![None; rows]);
    }
    // The objective is the raw weight sum, so no rank inversion and no count bonus:
    // the matrix is re-expressed as a minimization with cost = max_score - score.
    // Every full assignment puts each row in exactly one column (real edge or
    // forbidden/padding), so the forbidden price F = max_score makes
    // cost = rows*max_score - weight_sum exactly, and minimizing cost IS maximizing
    // the raw sum — a forbidden cell contributes 0 to the sum and never displaces a
    // heavier edge, while one strong edge still outranks any set of weaker ones.
    // (F = max_score + 1 would break that identity: a solution with one more
    // forbidden cell can tie a strictly better raw sum and lose the SAP coin flip.)
    // Degenerate all-zero weights (max_score == 0): every assignment ties at raw sum
    // 0, so the forbidden price is 1 to keep real weight-0 edges distinguishable
    // from absent ones in the output. The arithmetic is exact i128 throughout.
    let max_score = weights
        .iter()
        .flat_map(|line| line.iter())
        .filter(|&&rank| rank != absent)
        .copied()
        .max()
        .unwrap_or(0) as i128;
    let forbidden = if max_score == 0 { 1 } else { max_score };
    let n = rows.max(cols);
    let mut cost = vec![vec![forbidden; n]; n];
    for (row, line) in weights.iter().enumerate() {
        for (col, &weight) in line.iter().enumerate() {
            if weight != absent {
                cost[row][col] = max_score - weight as i128;
            }
        }
    }
    // Standard O(n^3) shortest-augmenting-path Hungarian (minimization, 1-based buffers).
    // Exact i128 arithmetic with the textbook duals (u[i] + v[j] <= cost[i][j]) keeps
    // every reduced cost non-negative, so no clamping, saturation, or wrapping occurs.
    // The per-row scratch buffers live outside the loop and are reset with `fill`.
    let mut u = vec![0i128; n + 1];
    let mut v = vec![0i128; n + 1];
    let mut p = vec![0usize; n + 1]; // p[j] = row matched to column j (1-based rows)
    let mut way = vec![0usize; n + 1];
    let mut minv = vec![i128::MAX; n + 1];
    let mut used = vec![false; n + 1];
    for row in 1..=n {
        p[0] = row;
        minv.fill(i128::MAX);
        used.fill(false);
        let mut col_cur = 0usize;
        loop {
            used[col_cur] = true;
            let row_cur = p[col_cur];
            let mut delta = i128::MAX;
            let mut col_next = 0usize;
            for col in 1..=n {
                if !used[col] {
                    let cur = cost[row_cur - 1][col - 1] - u[row_cur] - v[col];
                    if cur < minv[col] {
                        minv[col] = cur;
                        way[col] = col_cur;
                    }
                    if minv[col] < delta {
                        delta = minv[col];
                        col_next = col;
                    } else if minv[col] == delta && col_next != 0 && p[col_next] != 0 && p[col] == 0
                    {
                        // Distance tie: prefer the free column so the augmenting path
                        // terminates on an unmatched slot instead of cascading another
                        // augmentation through an occupied one.
                        col_next = col;
                    }
                }
            }
            for col in 0..=n {
                if used[col] {
                    u[p[col]] += delta;
                    v[col] -= delta;
                } else {
                    minv[col] -= delta;
                }
            }
            col_cur = col_next;
            if p[col_cur] == 0 {
                break;
            }
        }
        loop {
            let prev = way[col_cur];
            p[col_cur] = p[prev];
            col_cur = prev;
            if col_cur == 0 {
                break;
            }
        }
    }
    // Output validity comes from the original weights, never from the cost value:
    // a legal weight-0 edge costs exactly max_score, indistinguishable in `cost`
    // from a forbidden cell.
    let mut assignment = vec![None; rows];
    for (col, &row) in p.iter().enumerate().skip(1) {
        if row >= 1
            && row <= rows
            && col <= cols
            && weights[row - 1]
                .get(col - 1)
                .is_some_and(|&weight| weight != absent)
        {
            assignment[row - 1] = Some(col - 1);
        }
    }
    Some(assignment)
}
