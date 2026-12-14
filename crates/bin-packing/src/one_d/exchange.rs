//! Three bars into two, with no table indexed by the stock length.
use super::model::{PackedBin, PieceInstance, Stock1D};

const MAX_CUTS: usize = 24;
const WORK: usize = 4096;

// Select cuts of padded weight in [lo, hi]. The rest go on the other
// bar. Among equal lengths only the earliest still available copy matters
// at each depth. A bit selects the actual cut, preserving demand identity.
fn subset(weights: &[u32], lo: u32, hi: u32, work: &mut usize) -> Option<u32> {
    if lo == 0 {
        return Some(0);
    }
    let mut prev = 0;
    for (i, &w) in weights.iter().enumerate() {
        *work = work.checked_sub(1)?;
        if w <= hi
            && w != prev
            && let Some(rest) = subset(&weights[i + 1..], lo.saturating_sub(w), hi - w, work)
        {
            return Some((1 | (rest << 1)) << i);
        }
        prev = w;
    }
    None
}

// A tail of padded weight t and two nonempty bars of combined free
// space f have total padded weight 2C - f + t. Thus one subset in
// [C - (f - t), C] suffices. Fix the largest piece on the first bar by
// symmetry. Only successful witnesses need owned copies of the cuts.
fn replacement(
    stock: &Stock1D,
    prior: &[PackedBin],
    tail: &[PieceInstance],
    work: &mut usize,
) -> Option<(usize, usize, PackedBin, PackedBin)> {
    if tail.len() > MAX_CUTS {
        return None;
    }
    let weight = |p: &PieceInstance| p.length.saturating_add(stock.kerf);
    let t: u64 = tail.iter().map(|p| u64::from(weight(p))).sum();
    let cap = stock.adjusted_capacity();
    let mut pieces = Vec::new();
    for (i, a) in prior.iter().enumerate().rev() {
        for (j, b) in prior[..i].iter().enumerate().rev() {
            *work = work.checked_sub(1)?;
            let free = u64::from(a.remaining_length(stock)) + u64::from(b.remaining_length(stock));
            if free < t || a.pieces.len() + b.pieces.len() + tail.len() > MAX_CUTS {
                continue;
            }
            pieces.clear();
            pieces.extend(a.pieces.iter().chain(&b.pieces).chain(tail));
            pieces.sort_unstable_by_key(|p| std::cmp::Reverse(p.length));
            let mut weights = [0; MAX_CUTS];
            for (w, p) in weights.iter_mut().zip(&pieces) {
                *w = weight(p);
            }
            let hi = cap - weights[0];
            let lo = u64::from(hi).saturating_sub(free - t) as u32;
            let Some(mask) = subset(&weights[1..pieces.len()], lo, hi, work) else {
                continue;
            };
            let [left, right] = replay(stock, &pieces, mask)?;
            return Some((i, j, left, right));
        }
    }
    None
}

// The leading (largest) cut is fixed on bar 1. Replay the mask against
// the physical stock, including the gap between neighboring cuts.
fn replay(stock: &Stock1D, pieces: &[&PieceInstance], mask: u32) -> Option<[PackedBin; 2]> {
    let mut bars = [PackedBin::new(0), PackedBin::new(0)];
    let assignment = (mask << 1) | 1;
    for (bit, p) in pieces.iter().enumerate() {
        let side = (assignment >> bit) & 1;
        if !bars[side as usize].add_piece((*p).clone(), stock) {
            return None;
        }
    }
    Some(bars)
}

/// Try unplaced cuts first when inventory is capped. Each later success
/// deletes the last bar. A single work allowance covers all rounds,
/// charging even immediately rejected bar pairs and skipped subset edges.
pub(super) fn repair(
    stock: &Stock1D,
    bins: &mut Vec<PackedBin>,
    unplaced: &mut Vec<PieceInstance>,
    lower: usize,
    rounds: usize,
) -> bool {
    let mut work = WORK;
    let mut improved = false;
    for _ in 0..rounds {
        let complete = unplaced.is_empty();
        let (prior, tail) = if complete {
            if bins.len() <= lower {
                break;
            }
            // At least one bar remains above the lower bound.
            let last = bins.len() - 1;
            (&bins[..last], bins[last].pieces.as_slice())
        } else {
            if bins.len() < lower {
                break;
            }
            (bins.as_slice(), unplaced.as_slice())
        };
        let Some((i, j, left, right)) = replacement(stock, prior, tail, &mut work) else { break };
        bins[i] = left;
        bins[j] = right;
        if complete {
            bins.pop();
        } else {
            unplaced.clear();
        }
        improved = true;
    }
    improved
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn three_bar_repair_matches_partitions_with_distinct_cut_names() {
        // Check complete reconstruction with every ordered six-cut input
        // over three lengths. Equal lengths still have distinct identities.
        let stock = Stock1D {
            name: "stock".into(),
            length: 9,
            trim: 2,
            kerf: 1,
            cost: 1.0,
            available: None,
        };
        for code in 0..3usize.pow(6) {
            let mut bins = vec![PackedBin::new(0); 3];
            let mut total = 0;
            let mut sums = 1u32;
            let mut expected = Vec::new();
            for i in 0..6 {
                let length = 1 + (code / 3usize.pow(i as u32) % 3) as u32;
                let cut = PieceInstance { demand_index: i, name: format!("cut{i}"), length };
                assert!(bins[i / 2].add_piece(cut.clone(), &stock));
                expected.push(cut);
                total += length + 1;
                sums |= sums << (length + 1);
            }
            let fits = (0..=8).any(|n| total <= 8 + n && sums & (1 << n) != 0);
            let original = bins.clone();
            assert_eq!(repair(&stock, &mut bins, &mut Vec::new(), 2, 1), fits);
            if fits {
                assert_eq!(bins.len(), 2);
                assert!(bins.iter().all(|b| !b.pieces.is_empty() && b.used_length() <= 7));
                let mut actual: Vec<_> = bins.into_iter().flat_map(|b| b.pieces).collect();
                actual.sort_unstable_by_key(|p| p.demand_index);
                assert_eq!(actual, expected);
            } else {
                assert_eq!(bins, original);
            }
        }
    }

    #[test]
    fn exchange_respects_trim_kerf_and_capped_stock() {
        use crate::one_d::{CutDemand1D, OneDAlgorithm, OneDOptions, OneDProblem, solve_1d};
        let mut p = OneDProblem {
            stock: vec![Stock1D {
                name: "stock".into(),
                length: 9,
                trim: 2,
                kerf: 1,
                cost: 1.0,
                available: None,
            }],
            demands: [(3, 1), (2, 2), (1, 3)]
                .into_iter()
                .map(|(length, quantity)| CutDemand1D {
                    name: length.to_string(),
                    length,
                    quantity,
                })
                .collect(),
        };
        for cap in [None, Some(2), Some(1)] {
            p.stock[0].available = cap;
            let baseline = solve_1d(
                p.clone(),
                OneDOptions { algorithm: OneDAlgorithm::FirstFitDecreasing, ..Default::default() },
            )
            .expect("first fit");
            let solution =
                solve_1d(p.clone(), OneDOptions { auto_exact_max_types: 0, ..Default::default() })
                    .expect("repair");
            if cap == Some(1) {
                assert!(!solution.exact && !solution.unplaced.is_empty());
                assert_eq!(solution.stock_count, 1);
            } else {
                assert!(baseline.stock_count > 2 || !baseline.unplaced.is_empty());
                assert_eq!((solution.stock_count, solution.total_waste), (2, 0));
                assert!(solution.exact && solution.unplaced.is_empty());
                assert_eq!(solution.algorithm, "local_search");
                assert_eq!(solution.metrics.iterations, 1);
                let mut actual: Vec<_> =
                    solution.layouts.iter().flat_map(|l| &l.cuts).map(|c| c.length).collect();
                actual.sort_unstable();
                assert_eq!(actual, [1, 1, 1, 2, 2, 3]);
            }
        }
    }

    #[test]
    fn interval_agrees_with_all_small_partitions() {
        for code in 0..4usize.pow(5) {
            let weights: [u32; 5] = std::array::from_fn(|i| 1 + ((code >> (2 * i)) & 3) as u32);
            let mut sums = 1u32;
            for w in weights {
                sums |= sums << w;
            }
            for cap in 4..=12u32 {
                let low = weights.iter().sum::<u32>().saturating_sub(cap);
                if low > cap {
                    continue;
                }
                let mut budget = WORK;
                let mask = subset(&weights, low, cap, &mut budget);
                assert_eq!(mask.is_some(), (low..=cap).any(|n| sums & (1 << n) != 0));
                if let Some(bits) = mask {
                    let load: u32 = weights
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| bits & (1 << i) != 0)
                        .map(|(_, w)| w)
                        .sum();
                    assert!((low..=cap).contains(&load));
                }
            }
        }
        let mut empty = 0;
        assert!(subset(&[2, 2], 2, 2, &mut empty).is_none());
    }

    #[test]
    fn repair_declines_oversized_tails_and_combined_partitions_without_changes() {
        let stock = Stock1D {
            name: "bar".into(),
            length: 100,
            trim: 0,
            kerf: 0,
            cost: 1.0,
            available: Some(2),
        };
        let cut = PieceInstance { demand_index: 0, name: "cut".into(), length: 1 };
        for count in [MAX_CUTS + 1, MAX_CUTS - 1] {
            let mut bins = vec![PackedBin::new(0); 2];
            for bin in &mut bins {
                assert!(bin.add_piece(cut.clone(), &stock));
            }
            let mut tail = vec![cut.clone(); count];
            let original = (bins.clone(), tail.clone());
            assert!(!repair(&stock, &mut bins, &mut tail, 1, 1));
            assert_eq!((bins, tail), original);
        }
    }

    #[test]
    fn exchange_replay_rejects_a_partition_that_ignores_kerf() {
        let stock =
            Stock1D { name: "bar".into(), length: 12, kerf: 1, trim: 2, cost: 1., available: None };
        let cuts = [6, 4, 3].map(|length| PieceInstance {
            length,
            name: length.to_string(),
            demand_index: 0,
        });
        let pieces = cuts.each_ref();
        assert!(replay(&stock, &pieces, 0b01).is_none()); // 6 + 1 + 4 exceeds 10
        let [left, right] = replay(&stock, &pieces, 0b10).expect("6 and 3 fit with one kerf");
        assert_eq!((left.used_length(), right.used_length()), (4, 10));
    }
}
