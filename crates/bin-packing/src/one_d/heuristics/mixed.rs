//! Reduce count optimization to one interchangeable stock when its
//! capacity dominates every possible bar. Retain the original mixed
//! search for opportunities to improve count, waste, and price.

use super::{
    DEFAULT_SEED, OneDOptions, OneDProblem, OneDSolution, PieceInstance, PlacementStrategy, Result,
    SeedableRng, SmallRng, SolverMetrics1D, Stock1D, eliminate_bins, perturb_piece_order,
    scan_with_slack,
};
use crate::one_d::{OneDAlgorithm, SolveFor, solve_auto};

pub(super) struct Slack<'a> {
    losses: &'a [u64],
    left: u64,
}

impl Slack<'_> {
    pub(super) fn charge(&mut self, index: usize) -> bool {
        let Some(next) = self.left.checked_sub(self.losses[index]) else { return false };
        self.left = next;
        true
    }
}

/// For q cuts, the bar's total cut length cannot exceed U - (q-1)k.
/// Its deficit against the longest bar is affine in q, so the smallest
/// deficit is at one of the two endpoints. Bound q using the shortest
/// cut. A nonnegative deficit for every stock proves every bar can move
/// to the longest stock. Time and space are linear in the stock count.
fn loss(long: &Stock1D, bar: &Stock1D, shortest: u32) -> Option<u64> {
    let max_cuts = bar.adjusted_capacity() / shortest.saturating_add(bar.kerf);
    let gaps = u64::from(max_cuts.saturating_sub(1));
    let extra = gaps * u64::from(long.kerf.saturating_sub(bar.kerf));
    u64::from(long.usable_length().checked_sub(bar.usable_length())?).checked_sub(extra)
}

struct Seed {
    plan: OneDSolution,
    losses: Vec<u64>,
    slack: u64,
}

fn seed(problem: &OneDProblem, options: &OneDOptions, shortest: u32) -> Option<Seed> {
    let long =
        problem.stock.iter().max_by_key(|s| (s.usable_length(), std::cmp::Reverse(s.kerf)))?;
    let losses =
        problem.stock.iter().map(|s| loss(long, s, shortest)).collect::<Option<Vec<_>>>()?;
    let sub = OneDProblem { stock: vec![long.clone()], demands: problem.demands.clone() };
    // The reduction is never applied recursively to single stock. Use
    // its bounded constructors, keeping column generation off for mixed jobs.
    let settings = OneDOptions { auto_exact_max_quantity: 1, ..options.clone() };
    let mut plan = solve_auto(&sub, &settings, SolveFor::Refit).ok()?;
    if !plan.unplaced.is_empty() {
        return None;
    }
    let cap = u64::from(long.adjusted_capacity());
    let load: u64 = problem
        .demands
        .iter()
        .map(|d| (u64::from(d.length) + u64::from(long.kerf)) * d.quantity as u64)
        .sum();
    let slack = (cap * plan.stock_count as u64).checked_sub(load)?;
    plan.refit_unlimited(&problem.stock)?;
    plan.algorithm = "mixed_stock_refit".into();
    // A count proof transfers, but the seed's single-stock tie-breaks do not.
    plan.metrics.notes.clear();
    plan.lower_bound = Some(plan.lower_bound.unwrap_or(load.div_ceil(cap) as f64));
    Some(Seed { plan, losses, slack })
}

pub(super) fn solve(
    problem: &OneDProblem,
    options: &OneDOptions,
    ordered: &[PieceInstance],
) -> Result<Option<OneDSolution>> {
    if problem.stock.len() < 2
        || options.algorithm != OneDAlgorithm::Auto
        || ordered.len() < 32
        || options.auto_exact_max_quantity == 0
        || options.auto_exact_max_types == 0
        || options.exact_pattern_limit == 0
        || problem.stock.iter().any(|s| s.available.is_some())
    {
        return Ok(None);
    }
    // The size check above guarantees a nonempty, descending order.
    let shortest = &ordered[ordered.len() - 1];
    let Some(Seed { plan: mut best, losses, slack }) = seed(problem, options, shortest.length)
    else {
        return Ok(None);
    };
    let lower = best.lower_bound;
    let seed_iterations = best.metrics.iterations;
    // Every removed bar could return its entire deficit. Allow the
    // largest possible refund on every elimination, including ties.
    let max_loss = losses.iter().copied().max().unwrap_or(0);
    let refund = max_loss.saturating_mul(options.improvement_rounds.min(ordered.len()) as u64);
    let attempts = options.multistart_runs.max(1).saturating_add(2);
    let trials = crate::parallel::ordered_runs(attempts, |pass| -> Result<Option<OneDSolution>> {
        let mut pieces = ordered.to_vec();
        let mut limit = Slack { losses: &losses, left: slack };
        let (method, strategy) = match pass {
            0 => ("first_fit_decreasing", PlacementStrategy::FirstFit),
            1 => ("best_fit_decreasing", PlacementStrategy::BestFit),
            _ => {
                let run = pass - 2;
                let base = options.seed.unwrap_or(DEFAULT_SEED);
                let mut rng = SmallRng::seed_from_u64(crate::parallel::iteration_seed(base, run));
                perturb_piece_order(&mut pieces, &mut rng);
                limit.left = limit.left.saturating_add(refund);
                let strategy = if run.is_multiple_of(2) {
                    PlacementStrategy::BestFit
                } else {
                    PlacementStrategy::FirstFit
                };
                ("local_search", strategy)
            }
        };
        let (mut bins, missing) = scan_with_slack(problem, pieces, strategy, Some(limit))?;
        if !missing.is_empty() {
            return Ok(None);
        }
        if pass >= 2 {
            eliminate_bins(problem, &mut bins, options.improvement_rounds);
        }
        Ok(Some(OneDSolution::from_bins(
            method,
            false,
            lower,
            &problem.stock,
            &bins,
            &[],
            SolverMetrics1D {
                iterations: 0,
                generated_patterns: 0,
                enumerated_patterns: 0,
                explored_states: 0,
                notes: Vec::new(),
            },
        )))
    });
    for trial in trials {
        if let Some(candidate) = trial?
            && candidate.is_better_than(&best)
        {
            best = candidate;
        }
    }
    best.metrics.iterations = seed_iterations.saturating_add(attempts);
    if lower == Some(best.stock_count as f64) {
        best.metrics.notes.push("dominant stock proves minimum count only".into());
    }
    Ok(Some(best))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::one_d::{CutDemand1D, solve_1d};
    use rand::RngExt;

    fn bar(length: u32, kerf: u32) -> Stock1D {
        Stock1D {
            name: format!("bar {length}"),
            length: length + 2,
            trim: 2,
            kerf,
            cost: f64::from(length) * 0.125,
            available: None,
        }
    }

    #[test]
    fn loss_matches_every_realizable_arity() {
        for long_kerf in 0..=5 {
            let long = bar(20, long_kerf);
            for kerf in 0..=5 {
                for capacity in 1..=20 {
                    let stock = bar(capacity, kerf);
                    for min in 1..=capacity {
                        let direct = (1..=capacity)
                            .filter(|&n| n * min + (n - 1) * kerf <= capacity)
                            .map(|n| {
                                let gap = i64::from(n - 1);
                                20 - i64::from(capacity)
                                    + gap * (i64::from(kerf) - i64::from(long_kerf))
                            })
                            .min()
                            .and_then(|d| u64::try_from(d).ok());
                        assert_eq!(loss(&long, &stock, min), direct);
                    }
                }
            }
        }
    }

    #[test]
    fn refit_proves_count_and_preserves_original_cuts() {
        let mut p = OneDProblem {
            stock: vec![bar(10, 1), bar(15, 1)],
            demands: vec![CutDemand1D { name: "piece".into(), length: 3, quantity: 35 }],
        };
        let options = OneDOptions { multistart_runs: 2, ..Default::default() };
        let s = solve_1d(p.clone(), options.clone()).expect("dominant stock");
        assert!(!s.exact && s.unplaced.is_empty());
        assert_eq!((s.stock_count, s.lower_bound), (9, Some(9.0)));
        assert_eq!((s.total_waste, s.total_cost), (4, 16.875));
        assert_eq!(s.layouts.iter().map(|l| l.cuts.len()).sum::<usize>(), 35);

        // The same plan's last three cuts fit a length-11 stock exactly.
        p.stock[0] = bar(11, 1);
        let s = solve_1d(p.clone(), options.clone()).expect("shorter final bar");
        assert_eq!((s.total_waste, s.total_cost), (0, 16.375));
        assert_eq!(s.stock_requirements[0].used_quantity, 1);
        assert_eq!(s.stock_requirements[1].required_quantity, 8);
        p.stock[1].available = Some(0);
        let limited = solve_1d(p, options).expect("short stock only");
        assert_eq!(limited.stock_requirements[1].used_quantity, 0);
        assert_eq!(limited.stock_requirements[1].required_quantity, 8);
        assert_eq!(limited.stock_count, 12);
    }

    #[test]
    fn winning_trial_keeps_seed_iterations_and_count_bound() {
        // The seed packs 8+8+8+8+3 cuts and refits only its last bar.
        // First fit instead fills five shorter bars with seven cuts each.
        let p = OneDProblem {
            stock: vec![bar(21, 0), bar(24, 0)],
            demands: vec![CutDemand1D { name: "piece".into(), length: 3, quantity: 35 }],
        };
        let options = OneDOptions { multistart_runs: 2, ..Default::default() };
        let initial = seed(&p, &options, 3).expect("dominant stock").plan;
        assert_eq!(initial.total_waste, 12);
        assert!(initial.metrics.iterations > 0);
        let trials = 2 + options.multistart_runs;
        let result = solve_1d(p, options).expect("mixed-stock portfolio");
        assert_eq!(result.algorithm, "first_fit_decreasing");
        assert_eq!(result.metrics.iterations, initial.metrics.iterations + trials);
        assert_eq!((result.stock_count, result.total_waste, result.lower_bound), (5, 0, Some(5.0)));
        assert!(!result.exact);
    }

    #[test]
    fn loss_cutoff_cannot_discard_a_better_mixed_layout() {
        let mut rng = SmallRng::seed_from_u64(741);
        let mut saved = 0;
        for i in 0..32 {
            let p = OneDProblem {
                stock: vec![bar(80, 1), bar(100, 2), bar(120, 1 + i % 2)],
                demands: (0..36)
                    .map(|j| CutDemand1D {
                        name: format!("cut {j}"),
                        length: rng.random_range(9..=77),
                        quantity: 1,
                    })
                    .collect(),
            };
            let options = OneDOptions {
                multistart_runs: 2,
                improvement_rounds: (i % 4) as usize,
                seed: Some(u64::from(i)),
                ..Default::default()
            };
            let mut pieces = p.expanded_pieces();
            super::super::sort_pieces_descending(&mut pieces);
            let result = solve(&p, &options, &pieces).expect("guided").expect("reduction");
            let unbounded = super::super::solve_portfolio(
                &p,
                &OneDOptions { algorithm: OneDAlgorithm::LocalSearch, ..options },
            )
            .expect("no reduction or pruning");
            assert!(!unbounded.is_better_than(&result));
            assert!(result.lower_bound.is_some_and(|lb| lb <= result.stock_count as f64));
            saved += unbounded.stock_count - result.stock_count;
        }
        assert!(saved > 0);
    }

    #[test]
    fn mixed_reduction_respects_opt_outs_and_declines_incomparable_stock() {
        let mut p = OneDProblem {
            stock: vec![bar(10, 0), bar(11, 2)],
            demands: vec![CutDemand1D { name: "cut".into(), length: 2, quantity: 32 }],
        };
        let pieces = p.expanded_pieces();
        // The longest bar cannot take five twos once kerf is applied.
        let opts = OneDOptions::default();
        assert!(solve(&p, &opts, &pieces).expect("no dominance").is_none());
        p.stock[1].kerf = 0;
        for disabled in [
            OneDOptions { auto_exact_max_types: 0, ..Default::default() },
            OneDOptions { auto_exact_max_quantity: 0, ..Default::default() },
            OneDOptions { exact_pattern_limit: 0, ..Default::default() },
        ] {
            assert!(solve(&p, &disabled, &pieces).expect("disabled").is_none());
        }
        p.stock[1].available = Some(1);
        assert!(seed(&p, &opts, 2).is_none(), "a partial incumbent cannot seed a reduction");
    }

    #[test]
    fn bounded_scans_stop_at_the_first_shortage_and_unbounded_scans_report_all() {
        let mut stock = bar(10, 0);
        stock.available = Some(1);
        let p = OneDProblem {
            stock: vec![stock],
            demands: vec![CutDemand1D { name: "cut".into(), length: 6, quantity: 3 }],
        };
        let scan = |slack| {
            scan_with_slack(&p, p.expanded_pieces(), PlacementStrategy::BestFit, slack)
                .expect("valid scan")
        };
        let (placed, missing) = scan(None);
        assert_eq!((placed.len(), missing.len()), (1, 2));
        let (placed, missing) = scan(Some(Slack { losses: &[0], left: 0 }));
        assert_eq!((placed.len(), missing.len()), (1, 1));
        let (placed, missing) = scan(Some(Slack { losses: &[1], left: 0 }));
        assert!(placed.is_empty());
        assert_eq!(missing.len(), 1);
    }
}
