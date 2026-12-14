//! Price compressed cut lengths without enumerating all fitting patterns.
//! A floating-point basis only proposes prices and bar counts. The bound
//! comes from an integer knapsack and the witness from replaying real cuts.
use super::{Cut, fast_bfd, improve_by_rebalancing, mbs_prime, pick_better};

const UNIT: u32 = 1 << 18;

/// Unbounded knapsack includes every real bar, even when a length occurs
/// only once. Forward iteration allows any number of copies of that length.
/// Capacity <= 2048 and price <= UNIT imply all sums fit in u32.
fn price(
    weights: &[usize],
    prices: &[f64],
    dp: &mut [u32],
    last: &mut [usize],
    copies: &[usize],
) -> u64 {
    dp.fill(0);
    let mut load = 0;
    for (i, &weight) in weights.iter().enumerate() {
        let p = (prices[i].clamp(0.0, 1.0) * f64::from(UNIT)).round() as u32;
        load += u64::from(p) * copies[i] as u64;
        for room in weight..dp.len() {
            let value = dp[room - weight] + p;
            if value > dp[room] {
                dp[room] = value;
                last[room] = i;
            }
        }
    }
    load
}

/// Fractional cutting-stock basis on m lengths. O(m² + mC) per pivot
/// and O(m² + C + n) space. Bound the total work independently of n.
pub(super) fn improve(
    cuts: &[Cut],
    capacity: u32,
    lower: &mut usize,
    incumbent: usize,
) -> Option<Vec<Vec<Cut>>> {
    let cap = capacity as usize;
    if cap > 2048 || cuts.len() < 64 {
        return None;
    }
    let rows: Vec<_> = cuts.chunk_by(|a, b| a.weight == b.weight).take(65).collect();
    let n = rows.len();
    if n > 64 || n * 2 > cuts.len() {
        return None;
    }
    let mut best = None;
    // On dense orders the two orientations of the length table produce
    // different tied basis patterns, sometimes leaving a simpler residual.
    let dense = n > 36 && cap <= 256;
    let orders: &[bool] = if dense { &[true, false] } else { &[false] };
    for &reverse in orders {
        if let Some(plan) = construct(&rows, capacity, lower, incumbent, reverse) {
            best = Some(match best {
                Some(other) => pick_better(other, plan),
                None => plan,
            });
        }
        if *lower >= incumbent || best.as_ref().is_some_and(|plan| plan.len() <= *lower) {
            break;
        }
    }
    best
}

fn construct(
    rows: &[&[Cut]],
    capacity: u32,
    lower: &mut usize,
    incumbent: usize,
    reverse: bool,
) -> Option<Vec<Vec<Cut>>> {
    let mut rows = rows.to_vec();
    if reverse {
        rows.reverse();
    }
    let n = rows.len();
    let cap = capacity as usize;
    let weights: Vec<_> = rows.iter().map(|r| r[0].weight as usize).collect();
    let copies: Vec<_> = rows.iter().map(|r| r.len()).collect();
    let mut basis = vec![vec![0; n]; n];
    let mut inverse = vec![0.0; n * n];
    let mut prices = vec![0.0; n];
    let mut qty = vec![0.0; n];
    for (i, &w) in weights.iter().enumerate() {
        let k = cap / w;
        basis[i][i] = k;
        prices[i] = 1.0 / k as f64;
        qty[i] = copies[i] as f64 * prices[i];
        inverse[i * n + i] = prices[i];
    }
    let mut dp = vec![0; cap + 1];
    let mut last = vec![0; cap + 1];
    let mut step = vec![0.0; n];
    let mut row = vec![0.0; n];
    let mut pattern = vec![0; n];
    let pivots = if n > 36 && cap <= 256 { 256 } else { 192 };
    for _ in 0..(3_000_000 / (n * (n + cap))).min(pivots) {
        let load = price(&weights, &prices, &mut dp, &mut last, &copies);
        if dp[cap] == 0 {
            return None;
        }
        *lower = (*lower).max(load.div_ceil(u64::from(dp[cap])) as usize);
        if *lower >= incumbent {
            return None;
        }
        if dp[cap] <= UNIT {
            break;
        }
        pattern.fill(0);
        let mut room = cap;
        while dp[room] > 0 {
            let i = last[room];
            pattern[i] += 1;
            room -= weights[i];
        }
        let dot = |v: &[f64]| v.iter().zip(&pattern).map(|(&p, &k)| p * k as f64).sum::<f64>();
        let mut leaving = None;
        let mut ratio = f64::INFINITY;
        for (i, v) in inverse.chunks_exact(n).enumerate() {
            let delta = dot(v);
            step[i] = delta;
            if delta > 1e-8 && qty[i] / delta < ratio {
                leaving = Some(i);
                ratio = qty[i] / delta;
            }
        }
        let j = leaving?;
        let reduced = 1.0 - dot(&prices);
        if reduced >= -1e-9 {
            break;
        }
        basis[j].copy_from_slice(&pattern);
        for (i, v) in row.iter_mut().enumerate() {
            *v = inverse[j * n + i] / step[j];
            prices[i] += reduced * *v;
        }
        for (i, v) in inverse.chunks_exact_mut(n).enumerate() {
            if i == j {
                v.copy_from_slice(&row);
                qty[i] = ratio;
            } else if step[i] != 0.0 {
                qty[i] -= step[i] * ratio;
                for (dst, &src) in v.iter_mut().zip(&row) {
                    *dst -= src * step[i];
                }
            }
        }
    }
    pack_basis(
        &rows,
        copies,
        basis.iter().map(Vec::as_slice).zip(qty),
        capacity,
        *lower,
        incumbent,
        reverse,
    )
}

fn pack_basis<'a>(
    rows: &[&[Cut]],
    mut remaining: Vec<usize>,
    patterns: impl Iterator<Item = (&'a [usize], f64)>,
    capacity: u32,
    lower: usize,
    incumbent: usize,
    reverse: bool,
) -> Option<Vec<Vec<Cut>>> {
    // Take whole pattern copies first. Residual cuts keep their original
    // identities, including equal lengths from different demand rows.
    let mut plan = Vec::new();
    for (counts, amount) in patterns {
        let runs = (amount + 1e-7) as usize;
        if runs > incumbent.saturating_sub(plan.len()) {
            return None;
        }
        for _ in 0..runs {
            let mut bin = Vec::new();
            for (i, &take) in counts.iter().enumerate() {
                if take != 0 {
                    let start = remaining[i].checked_sub(take)?;
                    bin.extend_from_slice(&rows[i][start..remaining[i]]);
                    remaining[i] = start;
                }
            }
            plan.push(bin);
        }
    }
    let mut left: Vec<_> =
        rows.iter().zip(remaining).flat_map(|(r, q)| r[..q].iter().copied()).collect();
    if reverse {
        left.reverse();
    }
    if !left.is_empty() {
        // Rounded patterns can strand slack that the global bound counted.
        // Keep this stronger residual bound local to the chosen patterns.
        let weight = left.iter().map(|c| u64::from(c.weight)).sum::<u64>();
        let target =
            lower.saturating_sub(plan.len()).max(weight.div_ceil(u64::from(capacity)) as usize);
        let mut rest = fast_bfd(&left, capacity);
        if rest.len() > target
            && let Some(cover) = super::tail::cover(&left, capacity, target)
        {
            plan.extend(cover);
            return Some(plan);
        }
        if rest.len() > target
            && let Some(next) = mbs_prime(&left, capacity, rest.len(), 256, &mut 8192)
        {
            rest = pick_better(rest, next);
        }
        if rest.len() > target {
            rest = improve_by_rebalancing(rest, &left, capacity, target, &mut 16_384);
        }
        plan.extend(rest);
    }
    Some(plan)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unbounded_prices_match_enumerated_bars() {
        for cap in 5..=12 {
            for a in 1..=cap {
                for b in a..=cap {
                    let mut dp = vec![0; cap + 1];
                    let mut last = vec![0; cap + 1];
                    let load = price(&[a, b], &[0.25, 0.625], &mut dp, &mut last, &[12, 3]);
                    assert_eq!(load, 39 * u64::from(UNIT) / 8);
                    let exact = (0..=cap / a)
                        .map(|x| (2 * x + 5 * ((cap - x * a) / b)) as u32 * (UNIT / 8))
                        .max()
                        .expect("empty pattern");
                    assert_eq!(dp[cap], exact);
                }
            }
        }
    }

    #[test]
    fn compressed_prices_certify_without_a_complete_pattern_list() {
        // Prices 1, 2, 6, 8 total 435, and each bar can carry at most 8.
        // The witness uses 55 bars. A simple length bound only gives 52.
        let cuts: Vec<_> = [(2, 31), (3, 25), (8, 23), (11, 27)]
            .into_iter()
            .flat_map(|(w, q)| std::iter::repeat_n(w, q))
            .enumerate()
            .map(|(id, weight)| Cut { id, weight })
            .collect();
        let mut lower = 52;
        let plan = improve(&cuts, 12, &mut lower, 60).expect("priced plan");
        assert_eq!(lower, 55);
        assert_eq!(plan.len(), 55);
        assert!(plan.iter().all(|bar| bar.iter().map(|c| c.weight).sum::<u32>() <= 12));
        let mut ids: Vec<_> = plan.iter().flatten().map(|c| c.id).collect();
        ids.sort_unstable();
        assert!(ids.into_iter().eq(0..cuts.len()));
    }

    #[test]
    fn pricing_declines_sparse_orders_and_preserves_incumbent_certificates() {
        let cuts = |n: usize, copies: usize| {
            (0..n).map(|id| Cut { id, weight: 1 + (id / copies) as u32 }).collect::<Vec<_>>()
        };
        let mut lower = 1;
        for order in [cuts(65, 1), cuts(64, 1)] {
            assert!(improve(&order, 100, &mut lower, 64).is_none());
            assert_eq!(lower, 1);
        }
        let order = cuts(64, 64);
        assert!(improve(&order, 4, &mut lower, 16).is_none());
        assert_eq!(lower, 16);
        let plan = improve(&order, 4, &mut lower, 17).expect("all runs integral");
        assert_eq!(plan.len(), 16);
        assert!(plan.iter().all(|b| b.len() == 4));
        assert!(improve(&[Cut { id: 0, weight: 5 }; 64], 4, &mut lower, 17).is_none());
        assert_eq!(lower, 16);
    }

    #[test]
    fn rounded_basis_checks_run_counts_and_falls_back_to_the_feasible_residual() {
        let cuts: Vec<_> = [3, 4, 4, 5, 5, 5, 5, 6, 6, 6, 7, 8, 11, 11, 11, 11, 11, 11, 11]
            .into_iter()
            .enumerate()
            .map(|(id, weight)| Cut { id, weight })
            .collect();
        let rows: Vec<_> = cuts.chunk_by(|a, b| a.weight == b.weight).collect();
        let copies: Vec<_> = rows.iter().map(|r| r.len()).collect();
        let excess = std::iter::once(([0, 0, 0, 0, 0, 0, 1].as_slice(), 7.));
        assert!(pack_basis(&rows, copies.clone(), excess, 13, 11, 6, false).is_none());
        // Seven 11s cannot take a partner. A volume-only target leaves
        // room for just eleven bars, even though twelve are required.
        let plan = pack_basis(&rows, copies, std::iter::empty(), 13, 11, 13, false)
            .expect("residual packing");
        assert_eq!(plan.len(), 12);
        assert!(plan.iter().all(|bar| bar.iter().map(|c| c.weight).sum::<u32>() <= 13));
        assert_eq!(plan.iter().map(Vec::len).sum::<usize>(), cuts.len());
    }
}
