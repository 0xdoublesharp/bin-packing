#![cfg(feature = "two-d")]

use bin_packing::{
    BinPackingError,
    two_d::{
        RectDemand2D, RefinementSkipReason2D, Sheet2D, TwoDOptions, TwoDProblem, TwoDRefineOptions,
        solve_2d, solve_2d_grid_refined,
    },
};

fn problem(width: u32, height: u32, pieces: &[(u32, u32, bool)]) -> TwoDProblem {
    TwoDProblem {
        sheets: vec![Sheet2D {
            name: "stock".into(),
            width,
            height,
            cost: 1.0,
            quantity: None,
            kerf: 0,
            edge_kerf_relief: false,
        }],
        demands: pieces
            .iter()
            .enumerate()
            .map(|(index, &(width, height, can_rotate))| RectDemand2D {
                name: format!("part{index}"),
                width,
                height,
                quantity: 1,
                can_rotate,
            })
            .collect(),
    }
}

#[test]
fn zero_budget_preserves_baseline() {
    let input = problem(4, 4, &[(2, 2, false)]);
    let baseline = solve_2d(input.clone(), TwoDOptions::default()).expect("baseline");
    let refined = solve_2d_grid_refined(
        input,
        TwoDOptions::default(),
        TwoDRefineOptions { max_attempts: 0, ..TwoDRefineOptions::default() },
    )
    .expect("refined");
    assert_eq!(baseline, refined.solution);
    assert_eq!(refined.refinement.skip_reason, Some(RefinementSkipReason2D::ZeroBudget));
    assert_eq!(refined.refinement.attempted_placements, 0);
}

#[test]
fn excessive_limits_are_typed_and_checked_first() {
    for (parameter, limits, value, maximum) in [
        ("max_items", TwoDRefineOptions { max_items: 17, ..TwoDRefineOptions::default() }, 17, 16),
        (
            "max_scaled_side",
            TwoDRefineOptions { max_scaled_side: 33, ..TwoDRefineOptions::default() },
            33,
            32,
        ),
        (
            "max_attempts",
            TwoDRefineOptions { max_attempts: 200_001, ..TwoDRefineOptions::default() },
            200_001,
            200_000,
        ),
    ] {
        assert!(matches!(
            solve_2d_grid_refined(TwoDProblem { sheets: vec![], demands: vec![] }, TwoDOptions::default(), limits),
            Err(BinPackingError::InvalidRefinementLimit2D { parameter: p, value: v, maximum: m })
            if p == parameter && v == value && m == maximum
        ));
    }
}

#[test]
fn matching_area_bound_proves_sheet_count_without_search() {
    let refined = solve_2d_grid_refined(
        problem(4, 4, &[(2, 2, false)]),
        TwoDOptions::default(),
        TwoDRefineOptions::default(),
    )
    .expect("refined");
    assert_eq!(refined.refinement.sheet_count_lower_bound, Some(1));
    assert!(refined.refinement.minimum_sheet_count_proven);
    assert_eq!(refined.refinement.attempted_placements, 0);
}

// Independent oracle: individual bool cells, no row masks, lower bounds or
// sheet symmetry. It exhaustively searches all positions for fixed-order pieces.
fn oracle_minimum(input: &TwoDProblem) -> usize {
    let sheet = &input.sheets[0];
    let mut pieces = input
        .demands
        .iter()
        .flat_map(|d| std::iter::repeat_n((d.width, d.height, d.can_rotate), d.quantity))
        .collect::<Vec<_>>();
    pieces.sort_by_key(|&(w, h, _)| std::cmp::Reverse(u64::from(w) * u64::from(h)));
    fn visit(
        pieces: &[(u32, u32, bool)],
        width: u32,
        height: u32,
        cells: &mut [Vec<bool>],
    ) -> bool {
        let Some((&(w, h, rotate), rest)) = pieces.split_first() else {
            return true;
        };
        for (pw, ph) in [(w, h), (h, w)].into_iter().take(if rotate { 2 } else { 1 }) {
            if pw > width || ph > height {
                continue;
            }
            for sheet_index in 0..cells.len() {
                for y in 0..=height - ph {
                    for x in 0..=width - pw {
                        let positions = (y..y + ph)
                            .flat_map(|cy| {
                                (x..x + pw).map(move |cx| {
                                    (u64::from(cy) * u64::from(width) + u64::from(cx)) as usize
                                })
                            })
                            .collect::<Vec<_>>();
                        if positions.iter().any(|&p| cells[sheet_index][p]) {
                            continue;
                        }
                        for &p in &positions {
                            cells[sheet_index][p] = true;
                        }
                        if visit(rest, width, height, cells) {
                            return true;
                        }
                        for &p in &positions {
                            cells[sheet_index][p] = false;
                        }
                    }
                }
            }
        }
        false
    }
    (1..=pieces.len())
        .find(|&count| {
            let mut cells =
                vec![
                    vec![false; (u64::from(sheet.width) * u64::from(sheet.height)) as usize];
                    count
                ];
            visit(&pieces, sheet.width, sheet.height, &mut cells)
        })
        .expect("individual sheets are feasible")
}

fn witness() -> TwoDProblem {
    problem(
        7,
        6,
        &[(2, 1, true), (1, 1, false), (4, 4, true), (5, 3, true), (2, 2, true), (1, 4, true)],
    )
}
fn witness_options() -> TwoDOptions {
    // Auto already closes this instance via the newer dense contour search.
    // Use a shelf baseline to exercise grid repair and the exact budget boundary.
    TwoDOptions {
        algorithm: bin_packing::two_d::TwoDAlgorithm::NextFitDecreasingHeight,
        seed: Some(42),
        multistart_runs: 3,
        beam_width: 4,
        auto_rotation_search_max_types: 4,
        ..TwoDOptions::default()
    }
}

#[test]
fn refinement_improves_shelf_on_independent_oracle_witness() {
    let input = witness();
    assert_eq!(oracle_minimum(&input), 1);
    assert_eq!(solve_2d(input.clone(), witness_options()).expect("baseline").sheet_count, 2);
    let refined = solve_2d_grid_refined(input, witness_options(), TwoDRefineOptions::default())
        .expect("refined");
    assert_eq!(refined.solution.sheet_count, 1);
    assert_eq!(refined.solution.algorithm, "bounded_grid_refinement");
    assert!(!refined.solution.guillotine);
    assert!(refined.refinement.minimum_sheet_count_proven);
    assert!(refined.refinement.attempted_placements > 0);
}

#[test]
fn fixed_seeded_corpus_matches_independent_oracle() {
    let mut state = 42_u64;
    for case in 0..40 {
        let mut next = || {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            (state >> 32) as u32
        };
        let pieces =
            (0..4).map(|_| (next() % 3 + 1, next() % 3 + 1, next() % 2 == 0)).collect::<Vec<_>>();
        let mut input = problem(3, 3, &pieces);
        if case % 2 == 0 {
            input.demands[1] = input.demands[0].clone();
            input.demands[0].quantity = 2;
            input.demands.remove(1);
        }
        let optimal = oracle_minimum(&input);
        let refined =
            solve_2d_grid_refined(input, TwoDOptions::default(), TwoDRefineOptions::default())
                .expect("refined");
        assert_eq!(refined.solution.sheet_count, optimal, "case {case}");
        assert!(refined.refinement.minimum_sheet_count_proven, "case {case}");
        assert_eq!(refined.refinement.sheet_count_lower_bound, Some(optimal));
    }
}

#[test]
fn weaker_area_bound_is_strengthened_by_exhaustive_exclusion() {
    let refined = solve_2d_grid_refined(
        problem(3, 3, &[(2, 2, false), (2, 2, false)]),
        TwoDOptions::default(),
        TwoDRefineOptions::default(),
    )
    .expect("refined");
    assert_eq!(refined.solution.sheet_count, 2);
    assert_eq!(refined.refinement.sheet_count_lower_bound, Some(2));
    assert!(refined.refinement.minimum_sheet_count_proven);
    assert_eq!(refined.refinement.attempted_placements, 20);
    assert!(!refined.refinement.budget_exhausted);
}

#[test]
fn budget_counts_rejections_and_exact_end_is_not_exhausted() {
    let input = problem(3, 3, &[(2, 2, false), (2, 2, false)]);
    for limit in [1, 2, 19, 20] {
        let refined = solve_2d_grid_refined(
            input.clone(),
            TwoDOptions::default(),
            TwoDRefineOptions { max_attempts: limit, ..TwoDRefineOptions::default() },
        )
        .expect("refined");
        assert_eq!(refined.refinement.attempted_placements, limit);
        assert_eq!(refined.refinement.budget_exhausted, limit < 20);
        assert_eq!(refined.refinement.minimum_sheet_count_proven, limit == 20);
        assert_eq!(
            refined.refinement.sheet_count_lower_bound,
            Some(if limit == 20 { 2 } else { 1 })
        );
    }
}

#[test]
fn budgets_are_shared_across_targets_and_keep_learned_bounds() {
    let input = problem(7, 7, &[(4, 4, false), (4, 4, false), (4, 4, false)]);
    assert_eq!(oracle_minimum(&input), 3);
    let full =
        solve_2d_grid_refined(input.clone(), TwoDOptions::default(), TwoDRefineOptions::default())
            .expect("full");
    assert!(full.refinement.minimum_sheet_count_proven);
    assert_eq!(full.refinement.sheet_count_lower_bound, Some(3));
    assert!(full.refinement.attempted_placements > 272);
    let limited = solve_2d_grid_refined(
        input,
        TwoDOptions::default(),
        TwoDRefineOptions { max_attempts: 273, ..TwoDRefineOptions::default() },
    )
    .expect("limited");
    assert_eq!(limited.refinement.attempted_placements, 273);
    assert_eq!(limited.refinement.sheet_count_lower_bound, Some(2));
    assert!(limited.refinement.budget_exhausted);
    assert!(!limited.refinement.minimum_sheet_count_proven);
}

#[test]
fn unsupported_inputs_preserve_the_full_baseline() {
    let base = problem(10, 10, &[(6, 6, false), (6, 6, false)]);
    let options = TwoDOptions::default();
    let limits = TwoDRefineOptions::default();
    let mut multi = base.clone();
    let mut another = multi.sheets[0].clone();
    another.name = "other".into();
    multi.sheets.push(another);
    let mut capped = base.clone();
    capped.sheets[0].quantity = Some(2);
    let mut kerf = base.clone();
    kerf.sheets[0].kerf = 1;
    let mut incomplete = base.clone();
    incomplete.sheets[0].quantity = Some(1);
    for (input, options, limits, reason) in [
        (multi, options.clone(), limits.clone(), RefinementSkipReason2D::MultipleSheetTypes),
        (capped, options.clone(), limits.clone(), RefinementSkipReason2D::CappedInventory),
        (kerf, options.clone(), limits.clone(), RefinementSkipReason2D::NonzeroKerf),
        (
            base.clone(),
            TwoDOptions { guillotine_required: true, ..options.clone() },
            limits.clone(),
            RefinementSkipReason2D::GuillotineRequired,
        ),
        (
            base.clone(),
            options.clone(),
            TwoDRefineOptions { max_items: 0, ..limits.clone() },
            RefinementSkipReason2D::TooManyItems,
        ),
        (
            base.clone(),
            options.clone(),
            TwoDRefineOptions { max_scaled_side: 0, ..limits.clone() },
            RefinementSkipReason2D::GridTooLarge,
        ),
        (incomplete, options.clone(), limits.clone(), RefinementSkipReason2D::IncompleteBaseline),
        (
            base.clone(),
            options.clone(),
            TwoDRefineOptions { max_attempts: 0, ..limits.clone() },
            RefinementSkipReason2D::ZeroBudget,
        ),
        (
            problem(25, 24, &[(1, 1, false)]),
            options.clone(),
            limits.clone(),
            RefinementSkipReason2D::GridTooLarge,
        ),
        (
            problem(4, 4, &[(1, 1, false); 13]),
            options,
            limits,
            RefinementSkipReason2D::TooManyItems,
        ),
    ] {
        let baseline = solve_2d(input.clone(), options.clone()).expect("baseline");
        let refined = solve_2d_grid_refined(input, options, limits).expect("refined");
        assert_eq!(refined.solution, baseline);
        assert_eq!(refined.refinement.skip_reason, Some(reason));
        assert_eq!(refined.refinement.sheet_count_lower_bound, None);
        assert_eq!(refined.refinement.attempted_placements, 0);
        assert!(!refined.refinement.minimum_sheet_count_proven);
        assert!(!refined.refinement.budget_exhausted);
    }
}

#[test]
fn normalization_and_duplicate_display_names_preserve_physical_demands() {
    let mut input = witness();
    for sheet in &mut input.sheets {
        sheet.width = sheet.width.saturating_mul(100);
        sheet.height = sheet.height.saturating_mul(100);
    }
    for demand in &mut input.demands {
        demand.name = "duplicate".into();
        demand.width = demand.width.saturating_mul(100);
        demand.height = demand.height.saturating_mul(100);
    }
    let refined =
        solve_2d_grid_refined(input.clone(), witness_options(), TwoDRefineOptions::default())
            .expect("refined");
    assert_eq!(refined.solution.sheet_count, 1);
    assert_eq!(refined.solution.layouts[0].used_area, 420_000);
    assert!(refined.refinement.minimum_sheet_count_proven);
    let placements = &refined.solution.layouts[0].placements;
    assert_eq!(placements.len(), input.demands.len());
    for demand in &input.demands {
        assert_eq!(
            placements
                .iter()
                .filter(|p| p.name == demand.name
                    && if p.rotated {
                        (p.height, p.width) == (demand.width, demand.height)
                    } else {
                        (p.width, p.height) == (demand.width, demand.height)
                    })
                .count(),
            1
        );
    }
    for placement in placements {
        assert_eq!(placement.x % 100, 0);
        assert_eq!(placement.y % 100, 0);
    }
}

#[test]
fn forbidden_rotations_match_oracle_and_are_never_emitted() {
    let input = problem(4, 3, &[(3, 2, false), (3, 1, false), (1, 3, false)]);
    let optimal = oracle_minimum(&input);
    let refined =
        solve_2d_grid_refined(input, TwoDOptions::default(), TwoDRefineOptions::default())
            .expect("refined");
    assert_eq!(refined.solution.sheet_count, optimal);
    assert!(refined.solution.layouts.iter().flat_map(|l| &l.placements).all(|p| !p.rotated));
}

#[test]
fn replay_is_deterministic_and_auto_options_are_unchanged() {
    let input = witness();
    let options = witness_options();
    let baseline = solve_2d(input.clone(), options.clone()).expect("baseline");
    let first = solve_2d_grid_refined(input.clone(), options.clone(), TwoDRefineOptions::default())
        .expect("first");
    let second =
        solve_2d_grid_refined(input.clone(), options.clone(), TwoDRefineOptions::default())
            .expect("second");
    assert_eq!(first, second);
    assert_eq!(solve_2d(input, options).expect("baseline again"), baseline);
    assert_eq!(TwoDOptions::default().algorithm, bin_packing::two_d::TwoDAlgorithm::Auto);
}

#[test]
fn serde_defaults_and_hard_maxima_are_supported() {
    let defaults: TwoDRefineOptions = serde_json::from_str("{}").expect("defaults");
    assert_eq!(defaults, TwoDRefineOptions::default());
    assert_eq!(
        (defaults.max_items, defaults.max_scaled_side, defaults.max_attempts),
        (12, 24, 50_000)
    );
    let partial: TwoDRefineOptions = serde_json::from_str("{\"max_attempts\":1}").expect("partial");
    assert_eq!(partial, TwoDRefineOptions { max_attempts: 1, ..defaults });
    let refined = solve_2d_grid_refined(
        problem(32, 1, &[(32, 1, false); 16]),
        TwoDOptions::default(),
        TwoDRefineOptions { max_items: 16, max_scaled_side: 32, max_attempts: 200_000 },
    )
    .expect("hard limits");
    assert_eq!(refined.refinement.skip_reason, None);
    assert!(refined.refinement.minimum_sheet_count_proven);
    let serialized = serde_json::to_string(&refined).expect("serialize");
    assert_eq!(
        serde_json::from_str::<bin_packing::two_d::RefinedSolution2D>(&serialized)
            .expect("deserialize"),
        refined
    );
    assert_eq!(
        serde_json::to_string(&RefinementSkipReason2D::GridTooLarge).expect("reason"),
        "\"grid_too_large\""
    );
}

#[test]
fn successful_final_attempt_accepts_candidate_without_exhaustion() {
    let input = witness();
    let options = witness_options();
    let full = solve_2d_grid_refined(input.clone(), options.clone(), TwoDRefineOptions::default())
        .expect("full search");
    let successful_attempts = full.refinement.attempted_placements;
    assert!(successful_attempts > 1);
    assert_eq!(full.solution.sheet_count, 1);
    let exact = solve_2d_grid_refined(
        input.clone(),
        options.clone(),
        TwoDRefineOptions { max_attempts: successful_attempts, ..TwoDRefineOptions::default() },
    )
    .expect("exact budget");
    assert_eq!(exact, full);
    assert!(!exact.refinement.budget_exhausted);
    assert!(exact.refinement.minimum_sheet_count_proven);
    let short = solve_2d_grid_refined(
        input.clone(),
        options.clone(),
        TwoDRefineOptions { max_attempts: successful_attempts - 1, ..TwoDRefineOptions::default() },
    )
    .expect("one fewer attempt");
    assert_eq!(short.solution, solve_2d(input, options).expect("baseline"));
    assert_eq!(short.refinement.attempted_placements, successful_attempts - 1);
    assert!(short.refinement.budget_exhausted);
    assert!(!short.refinement.minimum_sheet_count_proven);
    println!("successful witness attempts: {successful_attempts}");
}
