//! Repeated single-stock orders. Use one variable per cut type and one
//! inequality per maximal pattern. The simplex dictionary suggests both
//! integer prices and a bulk cutting plan. Trust neither until a fresh
//! integer pricing pass and a physical replay agree on the bar count.

use super::model::{OneDProblem, OneDSolution, PackedBin, PieceInstance, SolverMetrics1D};

const TYPES: usize = 14;
const MAX_PATTERNS: usize = 512;
const MAX_PIVOTS: usize = 128;
const MAX_PROBES: usize = 32_768;
type Counts = [u32; TYPES];

/// Enumerate each fitting prefix once. Fill all remaining space with the
/// shortest cut, even past its demand. Any feasible vector is dominated by
/// its prefix's completion. Never use a partial catalogue for pricing.
/// O(types × patterns) work, independent of the numeric capacity.
fn enumerate(
    weights: &[u32],
    index: usize,
    room: u32,
    mut counts: Counts,
    patterns: &mut Vec<Counts>,
    limit: usize,
) -> Option<()> {
    let weight = weights[index];
    let max = room / weight;
    if index + 1 == weights.len() {
        if patterns.len() >= limit {
            return None;
        }
        counts[index] = max;
        patterns.push(counts);
    } else {
        for n in (0..=max).rev() {
            counts[index] = n;
            enumerate(
                weights,
                index + 1,
                room - n.saturating_mul(weight),
                counts,
                patterns,
                limit,
            )?;
        }
    }
    Some(())
}

struct Plan {
    prices: Counts,
    runs: Vec<(usize, usize)>,
    pivots: usize,
}

// Only the nonbasic variables and RHS are stored. A pivot exchanges one
// price/slack with one basic variable. All entries share a positive divisor.
// Cross products of two signed 32-bit entries and their difference fit i64.
type Row = [i32; TYPES + 1];

fn pivot(table: &mut [Row], leaving: usize, col: usize, divisor: i32, n: usize) -> Option<i32> {
    let source = table[leaving];
    let next = source[col];
    // An invalid basis cannot normalize the next dictionary.
    if divisor <= 0 || next <= 0 {
        return None;
    }
    let objective = table.len() - 1;
    for (i, row) in table.iter_mut().enumerate() {
        if i == leaving {
            row[col] = divisor;
            continue;
        }
        let factor = row[col];
        if factor == 0 && next == divisor {
            continue;
        }
        // The objective constant can overflow before any individual run
        // count. It never participates in a pivot or the price certificate.
        let width = if i == objective { n } else { n + 1 };
        for (cell, &entry) in row[..width].iter_mut().zip(&source) {
            let cross = i64::from(*cell) * i64::from(next) - i64::from(factor) * i64::from(entry);
            if cross % i64::from(divisor) != 0 {
                return None;
            }
            *cell = i32::try_from(cross / i64::from(divisor)).ok()?;
        }
        row[col] = factor.checked_neg()?;
    }
    Some(next)
}

/// Maximize demand · price subject to pattern · price ≤ 1. At the optimum,
/// the objective coefficients of nonbasic slacks give fractional pattern
/// multiplicities. Keep their whole parts and repack the small remainder.
/// O(pivots × patterns × types) time, O(patterns × types) storage.
fn relax(patterns: &[Counts], demand: &Counts, n: usize, pivot_limit: usize) -> Option<Plan> {
    let mut table = Vec::with_capacity(patterns.len() + 1);
    for pattern in patterns {
        let mut row = [0; TYPES + 1];
        for (cell, &count) in row[..n].iter_mut().zip(pattern) {
            *cell = i32::try_from(count).ok()?;
        }
        row[n] = 1;
        table.push(row);
    }
    let mut objective = [0; TYPES + 1];
    for (cell, &count) in objective[..n].iter_mut().zip(demand) {
        *cell = -i32::try_from(count).ok()?;
    }
    table.push(objective);
    let mut basic: Vec<_> = (n..n + patterns.len()).collect();
    let mut columns: Vec<_> = (0..n).collect();
    let mut divisor = 1;
    for pivots in 0..pivot_limit {
        let objective = &table[patterns.len()];
        let col = (0..n).min_by_key(|&j| objective[j])?;
        if objective[col] >= 0 {
            let mut prices = [0; TYPES];
            for (&id, row) in basic.iter().zip(&table) {
                if id < n {
                    prices[id] = u32::try_from(row[n]).ok()?;
                }
            }
            let mut runs = Vec::new();
            for (&id, &value) in columns.iter().zip(objective) {
                if id >= n && value >= divisor {
                    runs.push((id - n, (value / divisor) as usize));
                }
            }
            return Some(Plan { prices, runs, pivots });
        }
        let leaving = (0..patterns.len()).filter(|&i| table[i][col] > 0).min_by(|&i, &j| {
            let a = &table[i];
            let b = &table[j];
            (i64::from(a[n]) * i64::from(b[col])).cmp(&(i64::from(b[n]) * i64::from(a[col])))
        })?;
        divisor = pivot(&mut table, leaving, col, divisor, n)?;
        std::mem::swap(&mut basic[leaving], &mut columns[col]);
    }
    None
}

// Positive padded lengths limit a pattern's total copies to ≤ 2^31.
// Total demand is capped at 2^20. Every price fits a nonnegative i32.
fn dot(a: &Counts, b: &Counts) -> u64 {
    a.iter().zip(b).map(|(&x, &y)| u64::from(x) * u64::from(y)).sum()
}

struct Residual<'a> {
    patterns: &'a [Counts],
    prices: Counts,
    per_bar: u64,
    probes: usize,
}

impl Residual<'_> {
    /// Subtract the whole runs before searching for a bounded completion.
    fn complete(
        &mut self,
        mut left: Counts,
        target: usize,
        n: usize,
        runs: &mut Vec<(usize, usize)>,
    ) -> Option<()> {
        let mut bars = target;
        for &(id, copies) in runs.iter() {
            bars = bars.checked_sub(copies)?;
            for (q, &count) in left.iter_mut().zip(&self.patterns[id]) {
                *q = q.saturating_sub(count.saturating_mul(copies as u32));
            }
        }
        // At most n fractional pattern multiplicities remain. Enforce the
        // depth bound independently of the dictionary and its arithmetic.
        if bars > n || !self.finish(left, bars, runs) {
            return None;
        }

        Some(())
    }

    /// Anchor the longest outstanding cut. Use a bounded search solely to
    /// obtain a witness. Failure says nothing about the global optimum.
    fn finish(&mut self, left: Counts, bars: usize, runs: &mut Vec<(usize, usize)>) -> bool {
        let Some(anchor) = left.iter().position(|&q| q > 0) else {
            return bars == 0;
        };
        if bars == 0 || dot(&left, &self.prices).div_ceil(self.per_bar) > bars as u64 {
            return false;
        }
        for (id, pattern) in self.patterns.iter().enumerate() {
            if self.probes == MAX_PROBES {
                return false;
            }
            self.probes += 1;
            if pattern[anchor] == 0 {
                continue;
            }
            let next = std::array::from_fn(|j| left[j].saturating_sub(pattern[j]));
            if self.finish(next, bars - 1, runs) {
                runs.push((id, 1));
                return true;
            }
        }
        false
    }
}

pub(super) fn certified_cover(problem: &OneDProblem, limit: usize) -> Option<OneDSolution> {
    let [stock] = problem.stock.as_slice() else { return None };
    let n = problem.demands.len();
    if !(2..=TYPES).contains(&n) || problem.total_quantity() < 32.max(4 * n) || limit == 0 {
        return None;
    }
    let mut order: Vec<_> = (0..n).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(problem.demands[i].length));
    let mut weights = [0; TYPES];
    let mut demand = [0; TYPES];
    for (j, &i) in order.iter().enumerate() {
        weights[j] = problem.demands[i].length.checked_add(stock.kerf)?;
        demand[j] = u32::try_from(problem.demands[i].quantity).ok()?;
    }
    let mut patterns = Vec::new();
    enumerate(
        &weights[..n],
        0,
        stock.adjusted_capacity(),
        [0; TYPES],
        &mut patterns,
        limit.min(MAX_PATTERNS),
    )?;
    let Plan { prices, mut runs, pivots } = relax(&patterns, &demand, n, MAX_PIVOTS)?;

    // Any nonnegative prices work here, even if the proposed basis was
    // wrong. Every one-bar load is covered by some enumerated pattern.
    let per_bar = patterns.iter().map(|p| dot(p, &prices)).max().filter(|&v| v != 0)?;
    let target = usize::try_from(dot(&demand, &prices).div_ceil(per_bar)).ok()?;
    if stock.available.is_some_and(|available| target > available) {
        return None;
    }
    let mut search = Residual { patterns: &patterns, prices, per_bar, probes: 0 };
    search.complete(demand, target, n, &mut runs)?;
    let bins = replay(problem, &order, &patterns, &runs, demand, target)?;
    Some(OneDSolution::from_bins(
        "repeated_patterns",
        true,
        Some(target as f64),
        &problem.stock,
        &bins,
        &[],
        SolverMetrics1D {
            iterations: pivots,
            generated_patterns: 0,
            enumerated_patterns: patterns.len(),
            explored_states: search.probes,
            notes: vec!["repeated patterns meet the integer price bound".into()],
        },
    ))
}

fn replay(
    problem: &OneDProblem,
    order: &[usize],
    patterns: &[Counts],
    runs: &[(usize, usize)],
    mut demand: Counts,
    target: usize,
) -> Option<Vec<PackedBin>> {
    let stock = &problem.stock[0];
    // Replay with the real stock rules. Discard extra copies, never
    // substitute between rows, even when names or lengths coincide.
    let mut bins = Vec::with_capacity(target);
    for &(id, copies) in runs {
        for _ in 0..copies {
            let mut bin = PackedBin::new(0);
            for (j, &i) in order.iter().enumerate() {
                let cut = &problem.demands[i];
                let take = patterns[id][j].min(demand[j]);
                demand[j] -= take;
                for _ in 0..take {
                    let piece = PieceInstance {
                        demand_index: i,
                        length: cut.length,
                        name: cut.name.clone(),
                    };
                    if !bin.add_piece(piece, stock) {
                        return None;
                    }
                }
            }
            if bin.pieces.is_empty() {
                return None;
            }
            bins.push(bin);
        }
    }
    if bins.len() != target || demand != [0; TYPES] {
        return None;
    }
    Some(bins)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::one_d::{CutDemand1D, OneDOptions, Stock1D, solve_1d};

    fn order(length: u32, cuts: &[(u32, usize)]) -> OneDProblem {
        OneDProblem {
            stock: vec![Stock1D {
                name: "stock".into(),
                length,
                kerf: 1,
                trim: 2,
                cost: 0.5,
                available: None,
            }],
            demands: cuts
                .iter()
                .enumerate()
                .map(|(i, &(length, quantity))| CutDemand1D {
                    name: i.to_string(),
                    length,
                    quantity,
                })
                .collect(),
        }
    }

    #[test]
    fn residual_meets_price_bound_above_length_bound() {
        // Padded weights 11,8,3,2 and capacity 12. Prices 8,6,2,1
        // charge 435 in total and at most 8 per bar. Length gives only 52.
        let mut p = order(13, &[(2, 25), (7, 23), (1, 31), (10, 27)]);
        p.stock[0].available = Some(55);
        let s = solve_1d(p.clone(), OneDOptions::default()).expect("complete cover");
        assert_eq!(s.algorithm, "repeated_patterns");
        assert!(s.exact && s.metrics.explored_states > 0 && s.unplaced.is_empty());
        assert_eq!((s.stock_count, s.lower_bound, s.total_cost), (55, Some(55.0), 27.5));
        assert_eq!(s.stock_requirements[0].required_quantity, 55);
        assert!(certified_cover(&p, s.metrics.enumerated_patterns - 1).is_none());
        assert!(certified_cover(&p, 0).is_none());

        p.stock[0].available = Some(54);
        let short = solve_1d(p, OneDOptions::default()).expect("inventory fallback");
        assert!(!short.exact && !short.unplaced.is_empty() && short.stock_count <= 54);
        assert_eq!(short.stock_requirements[0].additional_quantity_needed, 1);
    }

    // Independent oracle. Try every possible last cut, retaining the smallest
    // (bar count, used length on the last bar) for each demand triple.
    fn minimum(weights: [u32; 3]) -> usize {
        let mut best = vec![(1usize, 0u32)];
        for state in 1_usize..11 * 12 * 13 {
            let mut score = (usize::MAX, 0);
            for ((step, radix), w) in [(12 * 13, 11), (13, 12), (1, 13)].into_iter().zip(weights) {
                if !(state / step).is_multiple_of(radix) {
                    let (bars, used) = best[state - step];
                    score = score.min(if used + w <= 8 { (bars, used + w) } else { (bars + 1, w) });
                }
            }
            best.push(score);
        }
        best.last().expect("nonempty").0
    }

    #[test]
    fn certified_counts_match_all_small_triples_and_preserve_rows() {
        for a in 1..=7 {
            for b in 1..=7 {
                for c in 1..=7 {
                    let p = order(9, &[(a, 10), (b, 11), (c, 12)]);
                    let s = certified_cover(&p, MAX_PATTERNS).expect("small triple");
                    assert_eq!(s.stock_count, minimum([a + 1, b + 1, c + 1]));
                    let mut counts = [0; 3];
                    for bar in s.layouts {
                        let mut used = 0;
                        for cut in &bar.cuts {
                            let i = cut.name.parse::<usize>().expect("row");
                            assert_eq!(cut.length, p.demands[i].length);
                            counts[i] += 1;
                            used += cut.length + 1;
                        }
                        assert_eq!(used, bar.used_length + 1);
                        assert!(used <= 8);
                    }
                    assert_eq!(counts, [10, 11, 12]);
                }
            }
        }
    }

    #[test]
    fn catalogue_and_arithmetic_limits_fail_closed() {
        let mut p = order(1 << 30, &[(1, 25), (2, 25)]);
        assert!(certified_cover(&p, usize::MAX).is_none());
        p.stock[0].kerf = 1 << 30;
        p.stock[0].trim = 0;
        let s = certified_cover(&p, MAX_PATTERNS).expect("wide padded capacity");
        assert_eq!((s.exact, s.stock_count), (true, 50));
        let mut rows = [[i32::MAX; TYPES + 1], [0; TYPES + 1], [0; TYPES + 1]];
        rows[2][1] = i32::MAX;
        assert_eq!(pivot(&mut rows, 0, 0, 1, 1), Some(i32::MAX));
        rows[1][1] = i32::MAX;
        rows[0][0] = i32::MAX;
        assert_eq!(pivot(&mut rows, 0, 0, 1, 1), None);
    }

    fn counts(a: u32, b: u32) -> Counts {
        let mut v = [0; TYPES];
        v[..2].copy_from_slice(&[a, b]);
        v
    }

    #[test]
    fn replay_rejects_bad_certificates_even_when_prices_are_ignored() {
        let p = order(12, &[(6, 1), (4, 1)]);
        // The raw cuts fit the usable length of 10 but their kerf does not.
        let patterns = [counts(1, 0), counts(0, 1), counts(1, 1)];
        let check = |runs: &[(usize, usize)], bars| {
            replay(&p, &[0, 1], &patterns, runs, counts(1, 1), bars)
        };
        assert!(check(&[(2, 1)], 1).is_none());
        assert!(check(&[(0, 2)], 2).is_none()); // empty second bar
        assert!(check(&[(0, 1)], 1).is_none()); // missing shorter cut
        assert!(check(&[(0, 1), (1, 1)], 1).is_none()); // too many bars
        assert_eq!(check(&[(0, 1), (1, 1)], 2).expect("two valid bars").len(), 2);
    }

    #[test]
    fn unfinished_relaxation_and_impossible_remainder_yield_no_partial_certificate() {
        let patterns = [counts(2, 0), counts(0, 2)];
        let demand = counts(1, 1);
        assert!(relax(&patterns, &demand, 2, 1).is_none());
        let plan = relax(&patterns, &demand, 2, MAX_PIVOTS).expect("half of each pattern");
        assert!(plan.runs.is_empty());
        // The fractional lower bound allows one bar, but neither pattern covers both cuts.
        let mut residual = Residual {
            patterns: &patterns,
            prices: plan.prices,
            per_bar: dot(&patterns[0], &plan.prices),
            probes: 0,
        };
        let mut runs = Vec::new();
        assert!(residual.complete(demand, 1, 2, &mut runs).is_none());
        assert_eq!(residual.probes, patterns.len());
        assert!(runs.is_empty());
    }

    #[test]
    fn residual_enforces_price_depth_and_probe_limits_without_partial_runs() {
        let patterns = [counts(1, 0), counts(0, 1)];
        let mut search =
            Residual { patterns: &patterns, prices: counts(1, 1), per_bar: 1, probes: 0 };
        let mut runs = Vec::new();
        assert!(search.complete(counts(2, 1), 3, 2, &mut runs).is_none());
        assert!(search.complete(counts(1, 1), 1, 2, &mut runs).is_none());
        assert_eq!(search.probes, 0);
        // One probe opens the first bar. Stop before the recursive call can finish.
        search.probes = MAX_PROBES - 1;
        assert!(search.complete(counts(1, 1), 2, 2, &mut runs).is_none());
        assert_eq!(search.probes, MAX_PROBES);
        assert!(runs.is_empty());
        search.probes = 0;
        search.complete(counts(1, 1), 2, 2, &mut runs).expect("both cuts fit");
        assert_eq!(runs, [(1, 1), (0, 1)]);
    }

    #[test]
    fn pivot_rejects_invalid_divisors_and_non_integral_cross_products() {
        let mut rows = [[0; TYPES + 1]; 3];
        assert_eq!(pivot(&mut rows, 0, 0, 1, 1), None);
        rows[0][0] = 1;
        assert_eq!(pivot(&mut rows, 0, 0, 0, 1), None);
        rows[1][1] = 1;
        assert_eq!(pivot(&mut rows, 0, 0, 2, 1), None);
    }
}
