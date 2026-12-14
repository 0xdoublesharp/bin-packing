//! Reserve the shortest cuts for bars that must reach maximum cardinality.

use super::{OneDProblem, OneDSolution, PackedBin, SolverMetrics1D, add};

const MAX_SWAPS: usize = 16;

#[derive(Clone, Copy)]
struct Cut {
    id: usize,
    weight: u64,
}

/// At most k cuts fit on a bar. If t bars contain k cuts each, even
/// the shortest kt cuts must fit their combined capacity. Once a prefix
/// fails this test, no longer prefix can pass it (the mean only rises).
/// Thus B bars can hold at most (k - 1)B + t_max cuts. O(n) after sorting.
fn minimum(cuts: &[Cut], cap: u64, k: usize) -> usize {
    let mut total = 0;
    let mut full = 0;
    for row in cuts.chunks_exact(k) {
        total += row.iter().map(|c| c.weight).sum::<u64>();
        if total > cap * (full + 1) as u64 {
            break;
        }
        full += 1;
    }
    (cuts.len() - full).div_ceil(k - 1)
}

struct Group {
    load: u64,
    cuts: Vec<Cut>,
}

/// Pair each successive rank of cuts with groups in reverse load order.
/// If a group still overflows, swap with the largest decrease in the sum
/// of squared loads. O(n log n + MAX_SWAPS * n * k) time and O(n) space.
fn balance(cuts: &[Cut], k: usize, cap: u64) -> Option<(Vec<Group>, usize)> {
    if cuts.is_empty() {
        return Some((Vec::new(), 0));
    }
    let m = cuts.len() / k;
    let mut groups: Vec<_> =
        (0..m).map(|_| Group { load: 0, cuts: Vec::with_capacity(k) }).collect();
    for row in cuts.chunks_exact(m) {
        groups.sort_by_key(|g| g.load);
        for (g, &cut) in groups.iter_mut().zip(row.iter().rev()) {
            g.load += cut.weight;
            g.cuts.push(cut);
        }
    }
    for swaps in 0..=MAX_SWAPS {
        groups.sort_by_key(|g| g.load);
        let (heavy, others) = groups.split_last_mut()?;
        if heavy.load <= cap {
            return Some((groups, swaps));
        }
        if swaps == MAX_SWAPS {
            break;
        }
        let mut best = None;
        let mut best_gain = 0;
        for (j, other) in others.iter().enumerate() {
            let gap = heavy.load - other.load;
            for (a, x) in heavy.cuts.iter().enumerate() {
                for (b, y) in other.cuts.iter().enumerate() {
                    let delta = x.weight.saturating_sub(y.weight);
                    // Half the decrease equals delta * (gap - delta).
                    let gain = delta * gap.saturating_sub(delta);
                    if gain > best_gain {
                        best_gain = gain;
                        best = Some((j, a, b, delta));
                    }
                }
            }
        }
        let (j, a, b, delta) = best?;
        let other = &mut others[j];
        std::mem::swap(&mut heavy.cuts[a], &mut other.cuts[b]);
        heavy.load -= delta;
        other.load += delta;
    }
    None
}

pub(super) fn solve(problem: &OneDProblem, k: usize) -> Option<OneDSolution> {
    let stock = &problem.stock[0];
    let cap = u64::from(stock.adjusted_capacity());
    let mut cuts = Vec::with_capacity(problem.total_quantity());
    for (id, row) in problem.demands.iter().enumerate() {
        let weight = u64::from(row.length) + u64::from(stock.kerf);
        cuts.extend(std::iter::repeat_n(Cut { id, weight }, row.quantity));
    }
    cuts.sort_unstable_by_key(|c| (c.weight, c.id));
    let bars = minimum(&cuts, cap, k);
    if stock.available.is_some_and(|limit| bars > limit) {
        return None;
    }
    // Reserve exactly the necessary number of k-cut groups. Any k - 1
    // remaining cuts fit by the entry condition. Replay the real cuts
    // to verify all groups, including kerf and trim, before certifying.
    let full = cuts.len().saturating_sub((k - 1) * bars);
    let (reserved, rest) = cuts.split_at(k * full);
    let (groups, swaps) = balance(reserved, k, cap)?;
    let rows = groups.iter().map(|g| g.cuts.as_slice()).chain(rest.chunks(k - 1));
    let bins = replay(problem, rows, bars)?;
    Some(OneDSolution::from_bins(
        "cardinality_balance",
        true,
        Some(bars as f64),
        &problem.stock,
        &bins,
        &[],
        SolverMetrics1D {
            iterations: 1,
            generated_patterns: 0,
            enumerated_patterns: 0,
            explored_states: swaps,
            notes: vec!["balanced groups meet the cardinality and length bound".into()],
        },
    ))
}

// A successful grouping is a count certificate only when the physical
// replay attains the independently computed lower bound.
fn replay<'a>(
    problem: &OneDProblem,
    rows: impl Iterator<Item = &'a [Cut]>,
    bars: usize,
) -> Option<Vec<PackedBin>> {
    let mut bins = Vec::with_capacity(bars);
    for row in rows {
        let mut bin = PackedBin::new(0);
        for cut in row {
            add(problem, &mut bin, cut.id)?;
        }
        bins.push(bin);
    }
    if bins.len() != bars {
        return None;
    }
    Some(bins)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::one_d::{CutDemand1D, Stock1D};

    #[test]
    fn replay_cannot_certify_a_feasible_but_wasteful_grouping() {
        let p = OneDProblem {
            stock: vec![Stock1D {
                name: "bar".into(),
                length: 11,
                trim: 0,
                kerf: 1,
                cost: 1.,
                available: None,
            }],
            demands: vec![CutDemand1D { name: "cut".into(), length: 2, quantity: 4 }],
        };
        let cuts = [Cut { id: 0, weight: 3 }; 4];
        let lower = minimum(&cuts, 12, 4);
        assert_eq!(lower, 1);
        assert!(replay(&p, cuts.chunks(2), lower).is_none());
        let bars = replay(&p, cuts.chunks(4), lower).expect("one full bar");
        assert_eq!(bars[0].used_length(), 11);
    }
}
