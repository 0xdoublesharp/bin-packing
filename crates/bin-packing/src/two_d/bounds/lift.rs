//! Bounded conservative-scale lifting for fixed-orientation, single-stock jobs.

use super::{AxisScale, TwoDProblem};

const MAX_PARTS: usize = 128;
const MAX_SIDE: usize = 320;

/// Try once on an unresolved, validated problem before paying for more restarts.
pub(super) fn strengthen(
    problem: &TwoDProblem,
    incumbent: usize,
    lower: usize,
    pair: (AxisScale, AxisScale),
) -> usize {
    let [sheet] = problem.sheets.as_slice() else { return lower };
    let w = sheet.width.saturating_add(sheet.kerf);
    let h = sheet.height.saturating_add(sheet.kerf);
    if incumbent <= lower
        || sheet.edge_kerf_relief
        || (w.max(h) as usize > MAX_SIDE && problem.demands.len() > 24)
        || problem.demands.len() > MAX_PARTS
        || problem.demands.iter().any(|d| d.can_rotate)
    {
        return lower;
    }
    let n = problem.demands.iter().map(|d| d.quantity).sum::<usize>();
    if n == 0 || n > MAX_PARTS {
        return lower;
    }
    let mut widths = Vec::with_capacity(n);
    let mut heights = Vec::with_capacity(n);
    for d in &problem.demands {
        widths.extend(std::iter::repeat_n(d.width.saturating_add(sheet.kerf), d.quantity));
        heights.extend(std::iter::repeat_n(d.height.saturating_add(sheet.kerf), d.quantity));
    }
    if w.max(h) as usize > MAX_SIDE {
        let w = project(&mut widths, w);
        let h = project(&mut heights, h);
        return super::pricing::improve((&widths, w), (&heights, h), lower);
    }
    let x = Axis::new(&widths, w, pair.0);
    let y = Axis::new(&heights, h, pair.1);
    let capacity = x.limit * y.limit;
    let mut best = lower;
    // Relax one axis for pieces that contribute little on the other. Both
    // directions are useful because lifting is sequential and order-dependent.
    for cutoff in [1, 2] {
        for (first, second) in [(&x, &y), (&y, &x)] {
            let mut a = first.clone();
            let mut b = second.clone();
            a.lift(&b, cutoff);
            b.lift(&a, 0);
            let load: u64 = a.weights.iter().zip(&b.weights).map(|(x, y)| x * y).sum();
            best = best.max(load.div_ceil(capacity) as usize);
            if best >= incumbent {
                return best;
            }
        }
    }
    // Long chains on densely populated sheets make axis pricing expensive.
    // In that regime use the four ordinary lifts and leave time for repair.
    if n > 24 && n >= 10 * best {
        return best;
    }
    super::pricing::improve((&widths, w), (&heights, h), best)
}

/// Map large dimensions to a bounded grid. For any chain with sum <= C,
/// sum(floor(97 * length / (C+1))) <= floor(97 * C / (C+1)) <= 96.
/// Tiny sides may map to zero. The pricing DP still visits each copy once.
fn project(lengths: &mut [u32], capacity: u32) -> u32 {
    const GRID: u32 = 96;
    if capacity <= GRID {
        return capacity;
    }
    for side in lengths {
        *side = (u64::from(*side) * u64::from(GRID + 1) / (u64::from(capacity) + 1)) as u32;
    }
    GRID
}

#[derive(Clone)]
struct Axis<'a> {
    lengths: &'a [u32],
    capacity: usize,
    limit: u64,
    weights: Vec<u64>,
}

impl<'a> Axis<'a> {
    fn new(lengths: &'a [u32], capacity: u32, scale: AxisScale) -> Self {
        Self {
            lengths,
            capacity: capacity as usize,
            limit: scale.apply(capacity, capacity),
            weights: lengths.iter().map(|&l| scale.apply(l, capacity)).collect(),
        }
    }

    /// O(n C + n log n) time and O(n C) space. Decreasing weights preserves all
    /// feasible interval chains. For each part i, a 0/1 knapsack over the
    /// other copies computes the greatest transformed load that can accompany
    /// i in a chain. Assigning the exact residual to i preserves every chain
    /// containing i and leaves all other chains unchanged. This induction
    /// applies separately on both axes, so transformed area is a valid bound.
    fn lift(&mut self, other: &Self, cutoff: u64) {
        for (weight, &priority) in self.weights.iter_mut().zip(&other.weights) {
            if priority * 3 <= other.limit * cutoff {
                *weight = 0;
            }
        }
        let mut order: Vec<_> = (0..self.lengths.len()).collect();
        order.sort_by_key(|&i| std::cmp::Reverse(other.weights[i]));
        // Each row holds the best load from the unprocessed suffix, excluding
        // the current copy. All loads fit in u16 because the largest scale is
        // Fekete-Schepers with k = 6, and 6 * MAX_SIDE = 1,920.
        let stride = self.capacity + 1;
        let mut suffix = vec![0_u16; order.len() * stride];
        let mut dp = [0_u16; MAX_SIDE + 1];
        let dp = &mut dp[..stride];
        for (&i, row) in order.iter().zip(suffix.chunks_exact_mut(stride)).rev() {
            row.copy_from_slice(dp);
            add_copy(dp, self.lengths[i] as usize, self.weights[i] as u16);
        }

        // The prefix uses already-lifted weights. Splitting the free length
        // between prefix and suffix gives the optimum without copy i in O(C).
        dp.fill(0);
        for (&i, row) in order.iter().zip(suffix.chunks_exact(stride)) {
            let length = self.lengths[i] as usize;
            if other.weights[i] != 0 && self.weights[i] < self.limit {
                let free = self.capacity - length;
                let used = dp[..=free]
                    .iter()
                    .zip(row[..=free].iter().rev())
                    .map(|(a, b)| a + b)
                    .max()
                    .unwrap_or(0);
                debug_assert!(u64::from(used) + self.weights[i] <= self.limit);
                self.weights[i] = self.limit - u64::from(used);
            }
            add_copy(dp, length, self.weights[i] as u16);
        }
    }
}

/// Descending capacity ensures each physical copy contributes at most once.
fn add_copy(dp: &mut [u16], length: usize, weight: u16) {
    if weight == 0 {
        return;
    }
    for budget in (length..dp.len()).rev() {
        dp[budget] = dp[budget].max(dp[budget - length] + weight);
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::two_d::{RectDemand2D, Sheet2D};

    #[test]
    fn lift_respects_stock_assumptions_copy_limits_and_sheet_density() {
        let mut problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".into(),
                width: 5,
                height: 5,
                cost: 1.,
                kerf: 0,
                quantity: None,
                edge_kerf_relief: false,
            }],
            demands: vec![RectDemand2D {
                name: "tile".into(),
                width: 1,
                height: 1,
                quantity: 25,
                can_rotate: false,
            }],
        };
        let lift =
            |p: &TwoDProblem| strengthen(p, 26, 1, (AxisScale::Identity, AxisScale::Identity));
        assert_eq!(lift(&problem), 1); // 25 tiles fill one sheet.
        problem.demands[0].height = 5;
        assert_eq!(lift(&problem), 5); // 25 strips, five per sheet.
        problem.sheets[0].edge_kerf_relief = true;
        assert_eq!(lift(&problem), 1);
        problem.sheets[0].edge_kerf_relief = false;
        problem.sheets.push(problem.sheets[0].clone());
        assert_eq!(lift(&problem), 1);
        problem.sheets.pop();
        problem.demands[0].quantity = MAX_PARTS + 1;
        assert_eq!(lift(&problem), 1);
        problem.demands[0].quantity = 1;
        problem.demands.resize(MAX_PARTS + 1, problem.demands[0].clone());
        assert_eq!(lift(&problem), 1);
        problem.demands.truncate(25);
        problem.sheets[0].height = 500;
        problem.demands.iter_mut().for_each(|d| d.height = 500);
        assert_eq!(lift(&problem), 1); // Large sides cap the number of rows at 24.
        problem.demands.pop();
        assert_eq!(lift(&problem), 5); // Only height needs grid projection.
        problem.demands.clear();
        assert_eq!(lift(&problem), 1);
    }

    #[test]
    fn projected_axis_preserves_all_chains_even_with_subcell_pieces() {
        let original = [1, 2, 3, 100, 397, 399, 400, 401, 799, 800];
        let mut sides = original;
        let capacity = project(&mut sides, 800);
        assert_eq!(sides[0], 0);
        assert_eq!(sides[9], capacity);
        for mask in 0..(1 << original.len()) {
            let lengths = |dims: &[u32]| {
                dims.iter()
                    .enumerate()
                    .filter(|(i, _)| mask & (1 << i) != 0)
                    .map(|(_, &v)| v)
                    .sum::<u32>()
            };
            assert!(lengths(&original) > 800 || lengths(&sides) <= capacity);
        }
    }

    #[test]
    fn lifting_preserves_all_feasible_chains_with_duplicate_lengths() {
        let y = Axis::new(&[2, 4, 1, 3], 4, AxisScale::Threshold(2));
        for code in 0..256 {
            let dims = [0, 2, 4, 6].map(|shift| 1 + ((code >> shift) & 3));
            for scale in super::super::enhanced_axis_scales(4, &dims) {
                for cutoff in [0, 1, 2] {
                    let mut x = Axis::new(&dims, 4, scale);
                    x.lift(&y, cutoff);
                    for mask in 0..16 {
                        let mut length = 0;
                        let mut weight = 0;
                        for (i, (&len, &w)) in dims.iter().zip(&x.weights).enumerate() {
                            if mask & (1 << i) != 0 {
                                length += len;
                                weight += w;
                            }
                        }
                        assert!(length > 4 || weight <= x.limit);
                    }
                }
            }
        }
    }
}
