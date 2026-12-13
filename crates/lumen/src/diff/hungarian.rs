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

#[cfg(test)]
mod tests {
    //! In-crate tests for `max_weight_matching`, merged from the former
    //! `hungarian/tests.rs` (contract edges) and `hungarian/oracle.rs` (property
    //! oracle). Contract: maximize the raw sum of non-negative weights; columns are
    //! single-occupancy; rows may stay unmatched; the match count earns nothing;
    //! `absent` forbids an edge; `[]` yields `None`, a zero-column matrix yields
    //! `Some` with every row `None`. The brute-force recursion below is independent
    //! of production, and the u128 total makes exact extremes comparable.

    use super::*;

    fn assignment(weights: &[Vec<usize>]) -> Vec<Option<usize>> {
        max_weight_matching(weights, usize::MAX).expect("matching should exist")
    }

    /// Raw weight sum of an assignment; unmatched rows add nothing.
    fn raw_total(weights: &[Vec<usize>], assignment: &[Option<usize>]) -> u128 {
        assignment
            .iter()
            .enumerate()
            .map(|(row, col)| col.map_or(0, |col| weights[row][col] as u128))
            .sum()
    }

    #[test]
    fn empty_and_oversized_inputs_return_none() {
        assert_eq!(max_weight_matching(&[], usize::MAX), None);
        let big = vec![vec![0usize; HUNGARIAN_MAX_NODES]; HUNGARIAN_MAX_NODES + 1];
        assert_eq!(max_weight_matching(&big, usize::MAX), None);
        let big_cols = vec![vec![0usize; HUNGARIAN_MAX_NODES + 1]; 2];
        assert_eq!(max_weight_matching(&big_cols, usize::MAX), None);
    }

    #[test]
    fn zero_columns_return_all_unmatched() {
        // Ragged rows with no columns at all: nothing can match, but the shape is legal.
        assert_eq!(
            max_weight_matching(&[vec![], vec![], vec![]], usize::MAX),
            Some(vec![None, None, None])
        );
    }

    #[test]
    fn absent_edges_are_never_matched() {
        // Only one perfect matching exists; a forbidden cell must never be picked.
        let absent = usize::MAX;
        let weights = vec![vec![3, absent], vec![absent, 1]];
        assert_eq!(assignment(&weights), vec![Some(0), Some(1)]);
        // A row with no edges at all stays unmatched.
        let weights = vec![vec![0, 0], vec![absent, absent]];
        let got = assignment(&weights);
        assert_eq!(got[1], None);
        assert!(got[0].is_some());
    }

    #[test]
    fn maximizes_the_weight_sum_on_a_crossing_matrix() {
        // Of the two permutations, [0,1] sums 1 + 3 = 4 and [1,0] sums 0 + 2 = 2;
        // the routine returns the weight-sum maximum.
        let weights = vec![vec![1, 0], vec![2, 3]];
        assert_eq!(assignment(&weights), vec![Some(0), Some(1)]);
    }

    #[test]
    fn rectangular_matrices_maximize_total_weight() {
        // One column per row; the best pick is [2,0]: 9 + 4 = 13 over [0,1] = 5 + 1 = 6.
        // Regression for the old inf overflow, which returned [0,1] here.
        let weights = vec![vec![5, 2, 9], vec![4, 1, 8]];
        assert_eq!(assignment(&weights), vec![Some(2), Some(0)]);
    }

    #[test]
    fn rows_exceeding_cols_match_all_feasible_edges() {
        // Row 1 owns the only feasible edge; row 0 has none and stays unmatched.
        // Regression for the old inf overflow, which returned [None, None] here.
        let absent = usize::MAX;
        let weights = vec![vec![absent], vec![0]];
        assert_eq!(assignment(&weights), vec![None, Some(0)]);
    }

    #[test]
    fn one_heavy_edge_outranks_any_number_of_cheap_edges() {
        // The pure max-weight objective: a single high-weight edge beats any set of
        // cheaper edges, matched or not.
        let weights = vec![vec![100, 1], vec![1, 0]];
        // Options: {100, 0} = 100 vs {1, 1} = 2. The 100 wins.
        assert_eq!(assignment(&weights), vec![Some(0), Some(1)]);
        // Directed variant with a forbidden corner; the lone 100 still beats {1, 1}.
        let absent = usize::MAX;
        let weights = vec![vec![100, 1], vec![1, absent]];
        assert_eq!(assignment(&weights), vec![Some(0), None]);
    }

    #[test]
    fn extreme_weights_do_not_overflow() {
        // Weights near usize::MAX (but not the absent sentinel) must stay exact.
        let absent = usize::MAX;
        let big = (usize::MAX - 5) as u128;
        let weights = vec![vec![big as usize, 0], vec![0, big as usize - 1]];
        let got = assignment(&weights);
        assert_eq!(raw_total(&weights, &got), big + big - 1);
        assert_ne!(got, vec![Some(1), Some(0)]);
        // The absent sentinel itself stays forbidden even next to huge weights.
        let weights = vec![vec![absent, big as usize], vec![big as usize, absent]];
        assert_eq!(assignment(&weights), vec![Some(1), Some(0)]);
    }

    #[test]
    fn zero_weights_are_real_and_distinguishable_from_absent() {
        // A zero-weight edge is a genuine edge: it is matched when it is part of the
        // unique maximum, and never silently traded for a forbidden cell priced at 0.
        let absent = usize::MAX;
        let weights = vec![vec![0, absent], vec![absent, 0]];
        assert_eq!(assignment(&weights), vec![Some(0), Some(1)]);
    }

    #[test]
    fn ties_are_broken_deterministically() {
        // All cells equal: every permutation is optimal and the implementation is
        // deterministic; pin the identity order so regressions surface here.
        let weights = vec![vec![7, 7], vec![7, 7]];
        assert_eq!(assignment(&weights), vec![Some(0), Some(1)]);
    }

    type Matrix = Vec<Vec<usize>>;

    /// Exhaustive maximum over legal partial matchings: each column at most once,
    /// each row at most once, forbidden cells skipped, rows free to stay unmatched.
    fn brute_force_best(weights: &[Vec<usize>], absent: usize) -> u128 {
        fn rec(w: &[Vec<usize>], absent: usize, row: usize, used: u32, acc: u128, best: &mut u128) {
            if row == w.len() {
                *best = (*best).max(acc);
                return;
            }
            rec(w, absent, row + 1, used, acc, best);
            for (col, &weight) in w[row].iter().enumerate() {
                if weight != absent && used & (1 << col) == 0 {
                    rec(
                        w,
                        absent,
                        row + 1,
                        used | (1 << col),
                        acc + weight as u128,
                        best,
                    );
                }
            }
        }
        let mut best = 0;
        rec(weights, absent, 0, 0, 0, &mut best);
        best
    }

    /// Validity (shape, range, forbidden edges, column reuse) plus the u128
    /// brute-force optimum comparison; every failure reproduces the full input.
    fn verify(weights: &[Vec<usize>], absent: usize) {
        if weights.is_empty() {
            assert_eq!(max_weight_matching(weights, absent), None);
            return;
        }
        let got = max_weight_matching(weights, absent)
            .unwrap_or_else(|| panic!("no matching for {weights:?}"));
        let cols = weights.iter().map(Vec::len).max().unwrap_or(0);
        assert_eq!(got.len(), weights.len(), "{weights:?} -> {got:?}");
        let mut seen = vec![false; cols];
        for (row, &slot) in got.iter().enumerate() {
            let Some(col) = slot else { continue };
            assert!(
                col < weights[row].len(),
                "out of range: {weights:?} -> {got:?}"
            );
            assert_ne!(
                weights[row][col], absent,
                "absent edge matched: {weights:?} -> {got:?}"
            );
            assert!(!seen[col], "column reused: {weights:?} -> {got:?}");
            seen[col] = true;
        }
        assert_eq!(
            raw_total(weights, &got),
            brute_force_best(weights, absent),
            "suboptimal: {weights:?} absent {absent} -> {got:?}"
        );
    }

    /// Validated optimum of one matrix, for metamorphic comparisons.
    fn optimum(weights: &[Vec<usize>], absent: usize) -> u128 {
        verify(weights, absent);
        brute_force_best(weights, absent)
    }

    /// Deterministic splitmix64; no external dependencies.
    struct Prng(usize);

    impl Prng {
        fn next(&mut self) -> usize {
            const SEED_STEP: usize = 0x9E37_79B9_7F4A_7C15 & usize::MAX;
            self.0 = self.0.wrapping_add(SEED_STEP);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9 & usize::MAX);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB & usize::MAX);
            z ^ (z >> 31)
        }

        fn below(&mut self, bound: usize) -> usize {
            debug_assert!(bound > 0);
            self.next() % bound
        }

        /// Value in `0..=max`; the full usize domain needs no `max + 1` overflow.
        fn upto(&mut self, max: usize) -> usize {
            if max == usize::MAX {
                self.next()
            } else {
                self.next() % (max + 1)
            }
        }
    }

    /// Sentinel families exercised by both the exhaustive and random checks. Sized to
    /// `usize` so a 32-bit target compiles with its own narrow sentinel.
    const SENTINELS: [usize; 5] = [usize::MAX, usize::MAX - 1, 1 << (usize::BITS - 1), 1000, 7];

    /// Fixed-seed rectangular cases (rows and columns each >= 1), used by the
    /// metamorphic properties that need a well-defined transpose.
    fn rect_cases(seed: usize, count: usize) -> impl Iterator<Item = (Matrix, usize)> {
        let mut prng = Prng(seed);
        (0..count).map(move |case| {
            let rows = 1 + prng.below(5);
            let cols = 1 + prng.below(5);
            let absent = SENTINELS[case % 3];
            let weights = (0..rows)
                .map(|_| {
                    (0..cols)
                        .map(|_| {
                            if prng.below(3) == 0 {
                                absent
                            } else {
                                prng.upto(100)
                            }
                        })
                        .collect()
                })
                .collect();
            (weights, absent)
        })
    }

    /// Fixed-seed ragged cases: variable row lengths, ties, usize extremes, and every
    /// sentinel family. Each row keeps a random prefix of the columns, so a short
    /// row may precede a longer one and empty rows are legal.
    fn random_cases(seed: usize, count: usize) -> impl Iterator<Item = (Matrix, usize)> {
        let mut prng = Prng(seed);
        (0..count).map(move |case| {
            let rows = 1 + prng.below(6);
            let cols = prng.below(6);
            let absent = SENTINELS[case % SENTINELS.len()];
            let max = [
                1,
                2,
                usize::MAX,
                1 << (1 + prng.below(usize::BITS as usize - 1)),
            ][case % 4];
            let rare_absent = 1 + prng.below(4);
            let weights = (0..rows)
                .map(|_| {
                    let len = if prng.below(3) == 0 {
                        prng.below(cols + 1)
                    } else {
                        cols
                    };
                    (0..len)
                        .map(|_| {
                            if prng.below(rare_absent) == 0 {
                                absent
                            } else {
                                prng.upto(max)
                            }
                        })
                        .collect()
                })
                .collect();
            (weights, absent)
        })
    }

    fn transpose(weights: &[Vec<usize>]) -> Matrix {
        debug_assert!(!weights.is_empty() && !weights[0].is_empty());
        (0..weights[0].len())
            .map(|col| weights.iter().map(|row| row[col]).collect())
            .collect()
    }

    fn rotate_columns(weights: &[Vec<usize>]) -> Matrix {
        let cols = weights[0].len();
        weights
            .iter()
            .map(|row| (0..cols).map(|col| row[(col + 1) % cols]).collect())
            .collect()
    }

    #[test]
    fn empty_and_zero_column_inputs_follow_the_contract() {
        assert_eq!(max_weight_matching(&[], 7), None);
        assert_eq!(
            max_weight_matching(&[vec![], vec![], vec![]], usize::MAX),
            Some(vec![None, None, None])
        );
    }

    #[test]
    fn exhaustive_small_matrices_match_the_u128_oracle() {
        // Every 1..=3 x 0..=3 matrix over {absent, 0, 1}, under three sentinels.
        for absent in [usize::MAX, 0xFF, 9] {
            for rows in 1..=3usize {
                for cols in 0..=3usize {
                    let cells = rows * cols;
                    for state in 0..3usize.pow(cells as u32) {
                        let weights: Matrix = (0..rows)
                            .map(|row| {
                                (0..cols)
                                    .map(|col| {
                                        match (state / 3usize.pow((row * cols + col) as u32)) % 3 {
                                            0 => absent,
                                            1 => 0,
                                            _ => 1,
                                        }
                                    })
                                    .collect()
                            })
                            .collect();
                        verify(&weights, absent);
                    }
                }
            }
        }
    }

    #[test]
    fn thousands_of_random_ragged_shapes_match_the_u128_oracle() {
        for (weights, absent) in random_cases(0x1234_5678_9ABC_DEF0 & usize::MAX, 3000) {
            verify(&weights, absent);
        }
    }

    #[test]
    fn transpose_has_the_same_optimum() {
        for (weights, absent) in rect_cases(0xDEAD_BEEF_CAFE_0001 & usize::MAX, 200) {
            let transposed = transpose(&weights);
            assert_eq!(
                optimum(&weights, absent),
                optimum(&transposed, absent),
                "{weights:?}"
            );
        }
    }

    #[test]
    fn column_rotation_has_the_same_optimum() {
        for (weights, absent) in rect_cases(0xBEEF_CAFE_0000_0002 & usize::MAX, 200) {
            let rotated = rotate_columns(&weights);
            assert_eq!(
                optimum(&weights, absent),
                optimum(&rotated, absent),
                "{weights:?}"
            );
        }
    }

    #[test]
    fn fully_absent_rows_and_columns_never_change_the_optimum() {
        for (weights, absent) in rect_cases(0x0F1E_2D3C_4B5A_6978 & usize::MAX, 200) {
            let base = optimum(&weights, absent);
            let cols = weights[0].len();
            let mut with_row = weights.clone();
            with_row.push(vec![absent; cols]);
            assert_eq!(optimum(&with_row, absent), base, "{weights:?}");
            let with_col: Matrix = weights
                .iter()
                .map(|row| row.iter().copied().chain([absent]).collect())
                .collect();
            assert_eq!(optimum(&with_col, absent), base, "{weights:?}");
        }
    }

    #[test]
    fn positive_scaling_scales_the_optimum() {
        for (weights, absent) in rect_cases(0x7777_8888_9999_AAAA & usize::MAX, 200) {
            let scaled: Matrix = weights
                .iter()
                .map(|row| {
                    row.iter()
                        .map(|&w| if w == absent { absent } else { w * 2 })
                        .collect()
                })
                .collect();
            let base = optimum(&weights, absent);
            assert_eq!(optimum(&scaled, absent), base * 2, "{weights:?}");
        }
    }

    #[test]
    fn disjoint_blocks_add_up() {
        // A block-diagonal merge (cross-block cells absent) cannot create cross
        // edges, so the optimum of the whole is the sum of the block optima.
        let mut left = rect_cases(0xA11_5EED_0001 & usize::MAX, 200);
        let mut right = rect_cases(0xB22_CAFE_0002 & usize::MAX, 200);
        for case in 0..200 {
            // rect_cases derives the sentinel from the case index, so both draws
            // share the same `absent`.
            let (a, absent) = left.next().unwrap();
            let (b, _) = right.next().unwrap();
            let a_cols = a[0].len();
            let b_cols = b[0].len();
            let mut merged: Matrix = a
                .iter()
                .map(|row| {
                    row.iter()
                        .copied()
                        .chain([absent].into_iter().cycle().take(b_cols))
                        .collect()
                })
                .collect();
            merged.extend(b.iter().map(|row| {
                [absent]
                    .into_iter()
                    .cycle()
                    .take(a_cols)
                    .chain(row.iter().copied())
                    .collect()
            }));
            assert_eq!(
                optimum(&merged, absent),
                optimum(&a, absent) + optimum(&b, absent),
                "case {case}: a {a:?} b {b:?}"
            );
        }
    }

    #[test]
    fn repeated_calls_are_deterministic() {
        for (weights, absent) in rect_cases(0x9999_0000_1111_2222 & usize::MAX, 100) {
            let first = max_weight_matching(&weights, absent).unwrap();
            for _ in 0..4 {
                assert_eq!(
                    max_weight_matching(&weights, absent).unwrap(),
                    first,
                    "{weights:?}"
                );
            }
        }
    }
}
