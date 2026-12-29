//! Decision boundaries for the bounded constructors and redistribution passes.

use super::*;

fn cuts(weights: &[u32]) -> Vec<Cut> {
    weights.iter().enumerate().map(|(id, &weight)| Cut { id, weight }).collect()
}

fn bins(rows: &[&[u32]]) -> Vec<Bin> {
    let mut ids = 0..;
    rows.iter()
        .map(|row| {
            Bin::from_cuts(
                row.iter().zip(&mut ids).map(|(&weight, id)| Cut { id, weight }).collect(),
            )
        })
        .collect()
}

fn check_bins(bins: &[Bin], pending: &[Cut], expected: &[u32], cap: u32) {
    let mut replay = vec![None; expected.len()];
    for bin in bins {
        assert_eq!(bin.load, bin.cuts.iter().map(|c| c.weight).sum::<u32>());
        assert!((1..=cap).contains(&bin.load));
    }
    for cut in bins.iter().flat_map(|bin| &bin.cuts).chain(pending) {
        assert!(replay[cut.id].replace(cut.weight).is_none());
    }
    assert!(replay.into_iter().eq(expected.iter().copied().map(Some)));
}

#[test]
fn reorder_rejects_impossible_targets_before_charging_a_pass() {
    let mut budget = 100;
    let order = cuts(&[4, 6, 10]);
    assert!(swo_pack(&order, 10, 0, &mut budget).is_none());
    assert!(swo_pack(&[], 10, 1, &mut budget).is_none());
    assert!(swo_pack(&order, 10, 1, &mut budget).is_none());
    assert_eq!(budget, 100);
    let packed = swo_pack(&order, 10, 2, &mut budget).expect("full singleton and exact pair");
    assert_eq!(budget, 97);
    assert_eq!(packed.iter().map(Vec::len).collect::<Vec<_>>(), [1, 2]);
    // The volume fits, but each six needs a separate bar. Eight stranded cuts
    // exceed the absorption limit, so only the reorder passes cost probes.
    let mut budget = 1000;
    assert!(swo_pack(&cuts(&[6; 20]), 10, 12, &mut budget).is_none());
    assert_eq!(budget, 1000 - 40 * 20);
}

#[test]
fn one_for_two_swap_places_the_evicted_cuts_on_separate_bars() {
    let mut bars = bins(&[&[2, 2, 2, 2], &[8], &[8]]);
    let mut pending = vec![Cut { id: 6, weight: 6 }];
    // No single two frees enough space. Evict two of them together and
    // place them on different bars, filling all three exactly.
    assert!(absorb_unplaced(&mut bars, &mut pending, 10, &mut 100));
    assert!(pending.is_empty());
    assert_eq!(bars[0].cuts.last().map(|c| c.weight), Some(6));
    check_bins(&bars, &pending, &[2, 2, 2, 2, 8, 8, 6], 10);
}

#[test]
fn two_for_one_swap_leaves_only_the_lighter_cut_when_no_bar_can_take_it() {
    let mut bars = bins(&[&[10], &[7]]);
    let mut pending = vec![Cut { id: 2, weight: 4 }, Cut { id: 3, weight: 5 }];
    assert!(!absorb_unplaced(&mut bars, &mut pending, 10, &mut 100));
    assert_eq!(pending.iter().map(|c| c.id).collect::<Vec<_>>(), [1]);
    assert_eq!(bars[1].load, 9);
    check_bins(&bars, &pending, &[10, 7, 4, 5], 10);
}

#[test]
fn polarization_stops_after_forty_eight_pair_moves_with_probes_left() {
    // One-for-one swaps cannot improve any bar. Each quartet of identical
    // bars can concentrate its twelve unit cuts onto three of the anchors.
    let mut bars = bins(&[&[14, 1, 1, 1][..]; 80]);
    let mut budget = PROBES;
    assert!(polarize_cascade(&mut bars, 18, &mut budget));
    assert!(budget > 0);
    assert_eq!(bars.iter().filter(|b| b.load == 18).count(), 48);
    check_bins(&bars, &[], &[14, 1, 1, 1].repeat(80), 18);
}

#[test]
fn polarization_can_empty_the_second_bar_but_never_overfill_the_first() {
    let mut bars = bins(&[&[4], &[4]]);
    assert!(polarize_cascade(&mut bars, 10, &mut 10));
    assert_eq!(bars.len(), 1);
    check_bins(&bars, &[], &[4, 4], 10);
    assert!(!polarize_cascade(&mut bars, 10, &mut 10));
}

#[test]
fn long_ejection_chain_can_resume_at_the_move_limit() {
    // Each bar has one unit free. The only improving swap replaces the
    // next smaller cut, until the last unit can be placed directly.
    let rows: Vec<_> = (1..=160).rev().map(|w| [w, 399 - w]).collect();
    let mut bars = bins(&rows.iter().map(|r| r.as_slice()).collect::<Vec<_>>());
    bars.push(Bin::from_cuts(vec![Cut { id: 320, weight: 399 }]));
    let mut pending = vec![Cut { id: 321, weight: 161 }];
    let mut budget = PROBES;
    assert!(!absorb_unplaced(&mut bars, &mut pending, 400, &mut budget));
    assert_eq!(pending.len(), 1);
    assert_eq!(pending[0].weight, 1);
    assert!(budget > 0);
    assert!(absorb_unplaced(&mut bars, &mut pending, 400, &mut budget));
    let mut expected = rows.concat();
    expected.extend([399, 161]);
    check_bins(&bars, &pending, &expected, 400);
}

#[test]
fn pair_search_skips_full_or_oversized_pools_without_spending_probes() {
    let mut budget = 100;
    let full = bins(&[&[4, 6], &[5, 5]]);
    assert!(repartition_pair(&full[0], &full[1], None, 10, &mut budget).is_none());
    let extra = Cut { id: 4, weight: 1 };
    assert!(reduce_overflow_pair(&full[0], &full[1], extra, 10, &mut budget).is_none());

    let many = bins(&[&[1; 12], &[1; 13]]);
    let extra = Cut { id: 25, weight: 4 };
    assert!(repartition_pair(&many[0], &many[1], None, 14, &mut budget).is_none());
    assert!(reduce_overflow_pair(&many[0], &many[1], extra, 14, &mut budget).is_none());
    assert_eq!(budget, 100);
}

#[test]
fn tabu_refuses_out_of_range_bin_counts_or_an_empty_budget() {
    let mut budget = 100;
    let bars = bins(&[&[5][..]; 261]);
    assert!(tabu_eliminate_one(&bars[..1], 10, &mut budget).is_none());
    assert!(tabu_eliminate_one(&bars, 10, &mut budget).is_none());
    assert!(tabu_eliminate_one(&bars[..2], 10, &mut 0).is_none());
    assert_eq!(budget, 100);
    let merged = tabu_eliminate_one(&bars[..2], 10, &mut budget).expect("direct absorption");
    assert_eq!(merged.len(), 1);
    check_bins(&merged, &[], &[5, 5], 10);
}

#[test]
fn an_interrupted_polarization_can_fill_the_second_bar() {
    // Twelve one-for-one comparisons find no swap. The last probe picks
    // one companion for the anchor, leaving exactly five cuts on the right.
    let mut bars = bins(&[&[1; 3], &[1; 4]]);
    let mut budget = 13;
    assert!(polarize_cascade(&mut bars, 5, &mut budget));
    assert_eq!(budget, 0);
    assert_eq!([bars[0].load, bars[1].load], [2, 5]);
    check_bins(&bars, &[], &[1; 7], 5);
}

#[test]
fn swap_commits_the_best_gain_seen_before_exhaustion() {
    let mut bars = bins(&[&[4, 2], &[3, 5], &[6, 3]]);
    let mut budget = 3;
    // Compare 6 against both lighter cuts, then exchange 3 for 4.
    assert!(polarize_cascade(&mut bars, 10, &mut budget));
    assert_eq!(budget, 0);
    assert_eq!(bars[2].load, 10);
    check_bins(&bars, &[], &[4, 2, 3, 5, 6, 3], 10);
}

#[test]
fn exact_complements_observe_the_last_probe_and_reserved_copy() {
    let order = cuts(&[2, 3, 3, 4]);
    let rows: Vec<_> = order.chunk_by(|a, b| a.weight == b.weight).collect();
    let mut budget = 1;
    assert_eq!(complement(&rows, 6, None, &mut budget), Some((2, [0, 2])));
    assert_eq!(budget, 0);
    // A second probe finds the higher-scoring pair of threes, but one
    // reserved three would leave too few copies to use that pair.
    assert_eq!(complement(&rows, 6, None, &mut 2), Some((3, [1, 1])));
    assert!(complement(&rows, 6, Some(1), &mut 2).is_none());
    assert_eq!(fill(&rows, 8, &mut 0), (1, [2; 3]));
    assert_eq!(fill(&rows, 8, &mut 10), (3, [0, 1, 1]));
}

#[test]
fn diverse_skips_repeated_orders_that_exceed_the_scan_limit() {
    let weights: Vec<_> = (1..=512).chain([512]).collect();
    let order = cuts(&weights);
    assert!(diverse(&order, 1024, order.len()).is_none());
    assert!(diverse(&order[1..], 1024, order.len()).is_some());
}

#[test]
fn ejection_search_respects_pair_scan_and_probe_limits() {
    // The first pair is too light and the next would fit. With only one
    // pair probe left, the failed search must leave the original bar intact.
    let mut bars = bins(&[&[1, 1, 2]]);
    let mut pending = vec![Cut { id: 3, weight: 4 }];
    let mut budget = 4;
    assert!(!absorb_unplaced(&mut bars, &mut pending, 5, &mut budget));
    assert_eq!(budget, 0);
    assert_eq!(pending[0].id, 3);
    check_bins(&bars, &pending, &[1, 1, 2, 4], 5);

    // More than sixteen cuts disables the quadratic pair scan.
    let mut bars = bins(&[&[1; 17]]);
    let mut pending = vec![Cut { id: 17, weight: 3 }];
    let mut budget = 100;
    assert!(!absorb_unplaced(&mut bars, &mut pending, 18, &mut budget));
    assert_eq!(budget, 83);
    assert_eq!(pending[0].id, 17);
    assert_eq!(bars[0].load, 17);
}

#[test]
fn equal_slack_prefers_fewer_cuts_when_the_dfs_backtracks() {
    // The first fill found for the 14 is 8+2+2. Two sixes leave the
    // same slack and let the next bar keep both short cuts.
    let weights = [2, 2, 6, 6, 8, 14];
    let packed = mbs_prime(&cuts(&weights), 27, 2, 64, &mut 128).expect("two bars");
    assert_eq!(packed[0].iter().map(|c| c.weight).collect::<Vec<_>>(), [14, 6, 6]);
    assert_eq!(packed[1].iter().map(|c| c.weight).collect::<Vec<_>>(), [8, 2, 2]);
}

#[test]
fn triples_defer_an_anchor_that_cannot_share_the_lightest_pair() {
    let packed = triples(cuts(&[26, 26, 26, 26, 46, 50]), 100, &mut 20);
    assert_eq!(packed[0].iter().map(|c| c.weight).collect::<Vec<_>>(), [46, 26, 26]);
    assert_eq!(packed[1].iter().map(|c| c.weight).collect::<Vec<_>>(), [50, 26]);
    assert_eq!(packed[2][0].weight, 26);
}

#[test]
fn completion_prefers_three_cuts_to_an_equally_heavy_pair() {
    let packed = complete(cuts(&[2, 3, 5, 7, 14]), 27, &mut 100);
    assert_eq!(packed[0].iter().map(|c| c.weight).collect::<Vec<_>>(), [14, 2, 3, 7]);
    assert_eq!(packed[1][0].weight, 5);
}

#[test]
fn rebalancing_honors_the_initial_budget_and_round_limit() {
    let order = cuts(&[1; 34]);
    let plan: Vec<_> = order.iter().map(|&c| vec![c]).collect();
    let unchanged = improve_by_rebalancing(plan.clone(), &order, 34, 1, &mut 0);
    assert_eq!(unchanged.len(), 34);
    let mut budget = 1;
    let packed = improve_by_rebalancing(plan, &order, 34, 1, &mut budget);
    assert_eq!(budget, 1);
    assert_eq!(packed.len(), 2);
    let bars: Vec<_> = packed.into_iter().map(Bin::from_cuts).collect();
    check_bins(&bars, &[], &[1; 34], 34);
}

#[test]
fn initial_and_partial_swap_budgets_leave_consistent_loads() {
    let mut bars = bins(&[&[4, 3], &[2, 6]]);
    let mut budget = 1;
    assert!(polarize_cascade(&mut bars, 11, &mut budget));
    assert_eq!(budget, 0);
    assert_eq!(bars[1].load, 10);
    check_bins(&bars, &[], &[4, 3, 2, 6], 11);
    let mut bars = bins(&[&[2, 2][..]; 3]);
    assert!(polarize_cascade(&mut bars, 6, &mut 14));
    assert_eq!(bars[0].load, 6);
    check_bins(&bars, &[], &[2; 6], 6);
}

#[test]
fn tabu_budget_can_end_during_an_exploratory_kick() {
    let bars = bins(&[&[3], &[5, 5]]);
    let mut budget = 1;
    assert!(tabu_eliminate_one(&bars, 10, &mut budget).is_none());
    assert_eq!(budget, 0);
    check_bins(&bars, &[], &[3, 5, 5], 10);
}

fn solve_order(
    weights: &[u32],
    cap: u32,
    stock_length: u32,
    limit: usize,
) -> (usize, Option<Vec<PackedBin>>) {
    let stock = Stock1D {
        name: "bar".into(),
        length: stock_length,
        kerf: 0,
        trim: 0,
        cost: 1.0,
        available: Some(limit),
    };
    let pieces: Vec<_> = weights
        .iter()
        .rev()
        .enumerate()
        .map(|(demand_index, &length)| PieceInstance { demand_index, length, name: "cut".into() })
        .collect();
    let mut lower = 0;
    let result = improve(&pieces, &stock, cap, &mut lower, limit);
    if let Some(bars) = &result {
        assert!((lower..=limit).contains(&bars.len()));
        let mut replay = vec![None; pieces.len()];
        for bar in bars {
            assert!((1..=stock_length).contains(&bar.used_length()));
            for piece in &bar.pieces {
                assert!(replay[piece.demand_index].replace(piece.length).is_none());
            }
        }
        assert!(replay.into_iter().eq(weights.iter().rev().copied().map(Some)));
    }
    (lower, result)
}

#[test]
fn replay_rejects_duplicate_cut_ids_across_fixed_and_residual_bars() {
    let stock =
        Stock1D { name: "bar".into(), length: 10, kerf: 0, trim: 0, cost: 1., available: None };
    let pieces =
        [0, 1].map(|demand_index| PieceInstance { demand_index, length: 6, name: "part".into() });
    let fixed = vec![cuts(&[6])];
    assert!(replay(&pieces, &stock, fixed.clone(), fixed.clone()).is_none());
    let remaining = vec![vec![Cut { id: 1, weight: 6 }]];
    assert_eq!(replay(&pieces, &stock, fixed, remaining).expect("distinct cuts").len(), 2);
}

#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "slack_a > 0 && b.load > 0")]
fn polarization_requires_room_to_increase_the_target_load() {
    let [mut target, mut donor] = [Bin::from_cuts(cuts(&[10])), Bin::from_cuts(cuts(&[8]))];
    polarize_1to1(&mut target, &mut donor, 10, &mut 1);
}

#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "slack_a > 0 && b.load > 0")]
fn polarization_requires_a_nonempty_donor() {
    let [mut target, mut donor] = [Bin::from_cuts(cuts(&[9])), Bin::from_cuts(vec![])];
    polarize_1to1(&mut target, &mut donor, 10, &mut 1);
}

#[test]
fn replay_checks_the_physical_bar_even_after_an_exact_reduction() {
    let (lower, packed) = solve_order(&[5; 32], 10, 10, 16);
    assert_eq!(lower, 16);
    assert_eq!(packed.expect("sixteen exact pairs").len(), 16);
    assert!(solve_order(&[5; 32], 10, 9, 16).1.is_none());

    // The repeated residual is already optimal under best-fit.
    let (lower, packed) = solve_order(&[3; 66], 10, 10, 22);
    assert_eq!(lower, 22);
    assert_eq!(packed.expect("twenty-two triples").len(), 22);
}

fn rebalance(rows: &[&[u32]], pad: usize) {
    let mut rows = rows.to_vec();
    rows.extend(std::iter::repeat_n(&[1; 100][..], pad));
    let start = bins(&rows);
    let plan: Vec<_> = start.into_iter().map(|b| b.cuts).collect();
    let mut order: Vec<_> = plan.iter().flatten().copied().collect();
    order.sort_unstable_by_key(|c| c.weight);
    let target = plan.len() - 1;
    assert_eq!(order.iter().map(|c| c.weight).sum::<u32>(), target as u32 * 100);
    let improved = improve_by_rebalancing(plan, &order, 100, target, &mut (PROBES / 2));
    assert_eq!(improved.len(), target);
    let packed: Vec<_> = improved.into_iter().map(Bin::from_cuts).collect();
    check_bins(&packed, &[], &rows.concat(), 100);
}

#[test]
fn pooling_recovers_fragmented_orders_above_the_reordering_limit() {
    // Eleven full bars of unit cuts keep this above the 1024-cut limit.
    // None of the three lightest donors can be absorbed directly.
    rebalance(&[&[19], &[49, 38], &[58, 38], &[35, 35, 28], &[34, 33, 33], &[32, 27, 23, 18]], 11);
    // This time every cut has an exact complement in the sixteen-bar pool.
    rebalance(
        &[
            &[69],
            &[83],
            &[85],
            &[68, 17],
            &[62, 32],
            &[57, 38],
            &[61, 36],
            &[66, 31],
            &[55, 43],
            &[64, 34],
            &[54, 45],
            &[61, 39],
            &[79, 21],
            &[68, 32],
            &[61, 39],
            &[46, 39, 15],
        ],
        11,
    );
}

#[test]
fn polarization_can_merge_bars_or_open_room_for_the_lightest_donor() {
    rebalance(
        &[
            &[15],
            &[45, 44],
            &[24, 22, 19, 16, 16],
            &[42, 40, 17],
            &[67, 33],
            &[63, 37],
            &[53, 47],
            &[40, 39, 21],
            &[39, 39, 22],
            &[37, 37, 26],
            &[36, 35, 29],
            &[35, 34, 31],
            &[28, 28, 28, 16],
        ],
        0,
    );
    rebalance(
        &[
            &[15, 15, 15],
            &[30, 30, 29],
            &[25, 24, 22, 19],
            &[52, 40],
            &[53, 40],
            &[33, 32, 30],
            &[55, 42],
            &[40, 39, 20],
            &[67, 33],
            &[59, 41],
            &[38, 36, 26],
            &[36, 33, 31],
            &[28, 28, 26, 18],
        ],
        0,
    );
}

#[test]
fn exploratory_exchange_can_recover_an_exact_cover() {
    let rows: &[&[u32]] = &[
        &[15],
        &[26, 25, 21, 21],
        &[53, 43],
        &[34, 33, 31],
        &[29, 26, 26, 17],
        &[62, 38],
        &[55, 45],
        &[39, 38, 23],
        &[36, 36, 28],
        &[35, 35, 30],
    ];
    rebalance(rows, 0);
    // Only two bars are already full. The 35 units on the lightest bar
    // must ultimately fill the fragmented slack across the six others.
    rebalance(
        &[
            &[19, 16],
            &[24, 23, 20, 20],
            &[33, 33, 26],
            &[55, 40],
            &[34, 34, 27],
            &[50, 47],
            &[39, 39, 21],
            &[54, 46],
            &[37, 37, 26],
        ],
        0,
    );
}

#[test]
fn repeated_lengths_with_too_few_small_cuts_constrain_the_bar_count() {
    let weights = [&[31; 35][..], &[39; 35], &[42; 26]].concat();
    // Only the 31s fit three per bar. Even eleven triples leave 63 cuts.
    let (lower, packed) = solve_order(&weights, 100, 100, 43);
    assert!(lower <= 43);
    assert_eq!(packed.expect("eleven triples, thirty-one pairs and a single").len(), 43);

    let weights = [&[26; 34][..], &[37; 27], &[42; 35]].concat();
    let (lower, packed) = solve_order(&weights, 100, 100, 37);
    assert!(lower <= 37);
    assert_eq!(packed.expect("23 triples and 27 remaining cuts").len(), 37);

    // Beyond the pricing limit the pair-gap bound gives 35. At most 13
    // triples can use a single small cut, and all others need at least two.
    // That allows at most 23 triples, so even 36 bars would be insufficient.
    let scaled: Vec<_> = weights.iter().map(|w| w * 30).collect();
    let (lower, packed) = solve_order(&scaled, 3000, 3000, 35);
    assert_eq!(lower, 35);
    assert!(packed.is_none());
}

#[test]
fn distinct_lengths_use_general_completion_to_beat_best_fit() {
    let weights: Vec<_> = (18..=49).collect();
    assert!(fast_bfd(&cuts(&weights), 100).len() > 11);
    let (lower, packed) = solve_order(&weights, 100, 100, 11);
    assert_eq!(lower, 11);
    assert_eq!(packed.expect("near-volume cover").len(), 11);
}

#[test]
fn rebalancing_redistributes_fragmented_bars_without_losing_equal_cuts() {
    // The 791 units need at least eight bars. Best fit leaves nine and
    // direct absorption stalls before the final redistribution pass.
    let weights = [
        24, 25, 25, 25, 25, 26, 27, 27, 27, 27, 28, 28, 31, 32, 33, 33, 35, 35, 37, 38, 40, 40, 41,
        41, 41,
    ];
    let order = cuts(&weights);
    let initial = fast_bfd(&order, 100);
    assert_eq!(initial.len(), 9);
    let improved = improve_by_rebalancing(initial, &order, 100, 8, &mut (PROBES / 2));
    assert_eq!(improved.len(), 8);
    let packed: Vec<_> = improved.into_iter().map(Bin::from_cuts).collect();
    check_bins(&packed, &[], &weights, 100);
}

#[test]
fn tabu_kick_unblocks_a_failed_direct_absorption() {
    let rows: &[&[u32]] =
        &[&[26], &[44, 40], &[32, 32, 30], &[36, 36, 26], &[39, 39, 21], &[35, 34, 30]];
    let bars = bins(rows);
    let mut direct = bars[1..].to_vec();
    let mut pending = bars[0].cuts.clone();
    assert!(!absorb_unplaced(&mut direct, &mut pending, 100, &mut 24576));
    let recovered = tabu_eliminate_one(&bars, 100, &mut 24576).expect("exchange frees a slot");
    assert_eq!(recovered.len(), 5);
    check_bins(&recovered, &[], &rows.concat(), 100);
}

#[test]
fn large_orders_stop_after_pooling_when_the_volume_bound_is_unattainable() {
    // There is enough aggregate room, but each 60 needs its own bar.
    let order = cuts(&[60; 1025]);
    let plan = fast_bfd(&order, 100);
    let improved = improve_by_rebalancing(plan, &order, 100, 615, &mut 131072);
    assert_eq!(improved.len(), 1025);
    let bars: Vec<_> = improved.into_iter().map(Bin::from_cuts).collect();
    check_bins(&bars, &[], &[60; 1025], 100);
}

#[test]
fn early_pricing_rejects_a_limit_before_constructing_a_witness() {
    let weights = [&[25; 2][..], &[31; 35], &[39; 35], &[42; 26]].concat();
    let initial = combined_bound(&cuts(&weights), 100);
    let (lower, result) = solve_order(&weights, 100, 100, initial);
    assert!(lower > initial);
    assert!(result.is_none());
}
