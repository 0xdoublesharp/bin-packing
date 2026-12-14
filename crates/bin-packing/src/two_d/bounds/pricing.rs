//! Bounded sequential optimization of conservative scales.
//!
//! Copies of equal length share an axis price, but each consumes capacity.
//! Treat the heights as demands in a 1D width cutting-stock relaxation,
//! then use the resulting width prices as demands for the height problem.
//! See [Belov et al.](https://research.monash.edu/en/publications/conservative-scales-in-packing-problems/).
//!
//! A floating-point basis only suggests prices. To certify the bound we take
//! nonnegative integer prices and recompute the exact maximum price of any
//! axis-feasible subset. Dividing by that maximum makes every feasible chain
//! cost at most one, even after rounding or an early exit from the search.

const UNIT: u32 = 1 << 16;
const PIVOTS: usize = 96;
type Dimensions<'a> = (&'a [u32], u32);

/// The caller has checked fixed orientations, at most 128 copies and sides
/// at most 320. Try both axis orders. Stop on the first stronger certificate.
pub(super) fn improve(x: Dimensions<'_>, y: Dimensions<'_>, lower: usize) -> usize {
    for (a, b) in [(x, y), (y, x)] {
        let mut weights = b.0.to_vec();
        let mut limit = b.1;
        for axis in [a, b] {
            let Some(scale) = optimize(axis, &weights, limit, lower) else { break };
            let bound = scale.load.div_ceil(u64::from(scale.limit) * u64::from(limit));
            if bound as usize > lower {
                return bound as usize;
            }
            weights = scale.weights;
            limit = scale.limit;
        }
    }
    lower
}

struct Scale {
    weights: Vec<u32>,
    limit: u32,
    load: u64,
}

/// For n physical copies, m distinct active lengths and axis capacity C,
/// grouping and constructing the basis take O(nm + m³) time. Each pricing round
/// costs O(nC + nm). Storage is O(m² + n + C). Copies with zero cross-axis
/// weight can be given price zero and omitted from the LP.
fn optimize(
    (lengths, capacity): Dimensions<'_>,
    other: &[u32],
    limit: u32,
    lower: usize,
) -> Option<Scale> {
    let active: Vec<_> = (0..lengths.len()).filter(|&i| other[i] > 0).collect();
    if active.is_empty() {
        return None;
    }
    // Restrict prices to a function of this axis alone. A shared price p
    // contributes p * sum(other) to the objective, even for rectangles of
    // different heights or widths. Keep one knapsack bit per physical copy.
    let mut owners = Vec::with_capacity(active.len());
    let mut sides = Vec::new();
    let mut demands = Vec::new();
    for &i in &active {
        let length = lengths[i] as usize;
        let row = sides.iter().position(|&s| s == length).unwrap_or_else(|| {
            sides.push(length);
            demands.push(0_u32);
            sides.len() - 1
        });
        demands[row] += other[i];
        owners.push(row);
    }
    let capacity = capacity as usize;
    let mut basis = Basis::new(&sides, capacity, &demands);
    let mut dp = vec![0_u32; capacity + 1];
    let mut chosen = vec![0_u128; capacity + 1];
    let mut best = Scale { weights: vec![0; lengths.len()], limit: 1, load: 0 };
    for _ in 0..PIVOTS {
        dp.fill(0);
        chosen.fill(0);
        let mut load = 0;
        // Each price is at most 2^19. With n <= 128, subset prices are at
        // most 2^26, and a sum of price products is at most 2^45.
        for (i, &row) in owners.iter().enumerate() {
            let side = sides[row];
            let weight = price(basis.prices[row]);
            if weight == 0 {
                continue;
            }
            load += u64::from(weight) * u64::from(other[active[i]]);
            // Descending capacities ensure each copy is eligible only once.
            for room in (side..=capacity).rev() {
                let candidate = dp[room - side] + weight;
                if candidate > dp[room] {
                    dp[room] = candidate;
                    chosen[room] = chosen[room - side] | (1_u128 << i);
                }
            }
        }
        let max_price = dp[capacity];
        if max_price != 0
            && u128::from(load) * u128::from(best.limit)
                > u128::from(best.load) * u128::from(max_price)
        {
            best.load = load;
            best.limit = max_price;
            for (&i, &row) in active.iter().zip(&owners) {
                best.weights[i] = price(basis.prices[row]);
            }
            if load > lower as u64 * u64::from(max_price) * u64::from(limit) {
                break;
            }
        }
        if max_price <= UNIT || !basis.pivot(chosen[capacity], &owners) {
            break;
        }
    }
    (best.load > 0).then_some(best)
}

fn price(value: f64) -> u32 {
    (value.clamp(0.0, 8.0) * f64::from(UNIT)).round() as u32
}

/// Inverse of the current pattern basis, its quantities, and dual prices.
/// The pivot row and entering column are recycled across iterations.
struct Basis {
    inverse: Vec<f64>,
    quantities: Vec<f64>,
    prices: Vec<f64>,
    row: Vec<f64>,
    column: Vec<f64>,
}

impl Basis {
    /// Build each chain by descending length. Each chain exhausts at least
    /// one demand, so the initial basis is triangular in exhaustion order.
    fn new(sides: &[usize], capacity: usize, demands: &[u32]) -> Self {
        let n = sides.len();
        let mut inverse = vec![0.0; n * n];
        for (i, row) in inverse.chunks_exact_mut(n).enumerate() {
            row[i] = 1.0;
        }
        let mut quantities: Vec<_> = demands.iter().copied().map(f64::from).collect();
        let mut order: Vec<_> = (0..n).collect();
        order.sort_unstable_by_key(|&i| std::cmp::Reverse(sides[i]));
        let mut row = vec![0.0; n];
        let mut left = demands.to_vec();
        let mut chain = Vec::with_capacity(n);
        for _ in 0..n {
            let mut room = capacity;
            chain.clear();
            for &i in &order {
                if left[i] > 0 && sides[i] <= room {
                    room -= sides[i];
                    chain.push(i);
                }
            }
            let Some(&first) = chain.iter().min_by_key(|&&i| left[i]) else { break };
            let copies = left[first];
            row.copy_from_slice(&inverse[first * n..(first + 1) * n]);
            for &i in &chain {
                left[i] -= copies;
                if i != first {
                    quantities[i] -= f64::from(copies);
                    for (v, &a) in inverse[i * n..(i + 1) * n].iter_mut().zip(&row) {
                        *v -= a;
                    }
                }
            }
        }
        let mut prices = vec![0.0; n];
        for r in inverse.chunks_exact(n) {
            for (p, &a) in prices.iter_mut().zip(r) {
                *p += a;
            }
        }
        Self { inverse, prices, quantities, row, column: vec![0.0; n] }
    }

    /// Revised simplex step. Any numerical issue can only affect the next
    /// proposed price vector. The caller always checks it in integer arithmetic.
    fn pivot(&mut self, chain: u128, owners: &[usize]) -> bool {
        let n = self.prices.len();
        // Rounding can put a column already in the basis just above UNIT.
        // A zero-gain pivot can then repeat until the work limit. Stop the
        // proposal search only. The integer knapsack has already certified
        // this round's scale independently of these floating-point prices.
        let mut sum = 0.0;
        for (i, &row) in owners.iter().enumerate() {
            if chain & (1_u128 << i) != 0 {
                sum += self.prices[row];
            }
        }
        if sum <= 1.0 + 1e-8 {
            return false;
        }
        let mut leaving = None;
        let mut ratio = f64::INFINITY;
        for (i, row) in self.inverse.chunks_exact(n).enumerate() {
            let mut mask = chain;
            let mut gain = 0.0;
            while mask != 0 {
                gain += row[owners[mask.trailing_zeros() as usize]];
                mask &= mask - 1;
            }
            self.column[i] = gain;
            if gain > 1e-8 && self.quantities[i] / gain < ratio {
                ratio = self.quantities[i] / gain;
                leaving = Some(i);
            }
        }
        let Some(leave) = leaving else { return false };
        let reciprocal = self.column[leave].recip();
        for (i, v) in self.row.iter_mut().enumerate() {
            *v = self.inverse[leave * n + i] * reciprocal;
            self.prices[i] += (1.0 - sum) * *v;
        }
        for (i, row) in self.inverse.chunks_exact_mut(n).enumerate() {
            let gain = self.column[i];
            if i == leave {
                self.quantities[i] = ratio;
                row.copy_from_slice(&self.row);
            } else if gain != 0.0 {
                self.quantities[i] -= gain * ratio;
                for (v, &a) in row.iter_mut().zip(&self.row) {
                    *v -= gain * a;
                }
            }
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inactive_projections_and_overlong_chains_cannot_strengthen_a_bound() {
        assert_eq!(improve((&[0; 3], 96), (&[1; 3], 1), 1), 1);
        assert!(optimize((&[5], 4), &[1], 1, 1).is_none());
        let scale = optimize((&[1; 6], 6), &[1; 6], 1, 1).expect("a chain of six copies");
        assert_eq!(scale.load, u64::from(scale.limit));
    }

    #[test]
    fn pivot_with_no_finite_leaving_ratio_preserves_the_basis() {
        let mut basis = Basis::new(&[1], 2, &[2]);
        basis.quantities[0] = f64::INFINITY;
        assert!(!basis.pivot(3, &[0, 0]));
        assert_eq!(basis.prices, [1.]);
        assert_eq!(basis.inverse, [1.]);
    }

    #[test]
    fn integer_prices_charge_each_copy_once_and_preserve_every_chain() {
        for code in 0..256 {
            let sides = [0, 2, 4, 6].map(|shift| 1 + ((code >> shift) & 3));
            let other = [4, 0, 3, 2];
            let result = optimize((&sides, 4), &other, 4, 4).expect("positive demand");
            assert_eq!(result.weights[1], 0);
            let mut maximum = 0;
            for mask in 0..16 {
                let mut length = 0;
                let mut price = 0;
                for (i, &side) in sides.iter().enumerate() {
                    if mask & (1 << i) != 0 {
                        length += side;
                        price += result.weights[i];
                    }
                }
                if length <= 4 {
                    maximum = maximum.max(price);
                }
            }
            assert_eq!(maximum, result.limit);
            let dot = result
                .weights
                .iter()
                .zip(other)
                .map(|(&p, h)| u64::from(p) * u64::from(h))
                .sum::<u64>();
            assert_eq!(dot, result.load);
        }
    }

    #[test]
    fn repeated_and_zero_length_projections_include_the_full_multiplicity() {
        let lengths = [0, 0, 4, 4, 4];
        let other = [3, 3, 2, 2, 2];
        let result = optimize((&lengths, 8), &other, 4, 5).expect("active prices");
        let w = result.weights;
        assert_eq!(w[0], w[1]);
        assert_eq!(w[2], w[3]);
        assert_eq!(w[3], w[4]);
        assert_eq!(result.limit, 2 * w[0] + 2 * w[2]);
        assert_eq!(result.load, u64::from(6 * w[0] + 6 * w[2]));
    }

    #[test]
    fn equal_widths_share_a_price_but_keep_their_distinct_heights() {
        let result = optimize((&[2, 3, 2], 4), &[1, 2, 3], 4, 2).expect("active prices");
        let w = result.weights;
        assert_eq!(w[0], w[2]);
        assert!(w[0] > 0);
        assert_eq!(result.limit, 2 * w[0]);
        assert_eq!(result.load, u64::from(4 * w[0] + 2 * w[1]));
    }

    #[test]
    fn rounded_sixths_do_not_repeat_a_zero_gain_pivot() {
        let mut basis = Basis::new(&[1], 6, &[6]);
        let owners = [0; 6];
        let chain = 0b11_1111;
        assert!(basis.pivot(chain, &owners));
        assert!(6 * price(basis.prices[0]) > UNIT);
        assert!(!basis.pivot(chain, &owners));
    }

    #[test]
    fn last_copy_can_take_part_in_a_full_size_chain() {
        let result = optimize((&[1; 128], 128), &[320; 128], 320, 1).expect("one full chain");
        assert_eq!(result.weights.iter().sum::<u32>(), result.limit);
        assert_eq!(result.load, u64::from(result.limit) * 320);
    }
}
