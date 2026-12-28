//! End-to-end fixtures for the optional Lean certificate checker.

use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

use bin_packing::BinPackingError;
use bin_packing::irregular::{
    Contour2D, CurveSegment2D, IrregularBin, IrregularDemand, IrregularObjective, IrregularOptions,
    IrregularProblem, Point2D, Polygon2D, RotationRange2D, Shape2D, solve_irregular,
    solve_irregular_strip, validate_irregular,
};
use bin_packing::one_d::optimization::{OptimizationOptions, PackingObjective, solve_1d_optimized};
use bin_packing::one_d::{
    CutDemand1D, OneDAlgorithm, OneDOptions, OneDProblem, Stock1D, solve_1d, solve_1d_arc_flow,
    solve_1d_min_cost,
};
use bin_packing::optimization::OptimizationProblem;
use bin_packing::three_d::constrained::{
    ConstrainedOptions3D, ConstrainedProblem3D, solve_3d_constrained,
};
use bin_packing::three_d::loading::{
    AxleLimits3D, AxleLoads3D, FloorAxis3D, LoadingBinRules3D, LoadingOptions3D, LoadingProblem3D,
    StackItemRules3D, UnloadingConstraint3D, WeightDensity3D, solve_loading_3d,
};
use bin_packing::three_d::optimization::{solve_3d_optimized, solve_loading_3d_optimized};
use bin_packing::three_d::{
    Bin3D, BoxDemand3D, Rotation3D, RotationMask3D, ThreeDAlgorithm, ThreeDOptions, ThreeDProblem,
    solve_3d, solve_3d_repaired,
};
use bin_packing::two_d::adaptive::{AdaptiveOptions2D, solve_2d_adaptive};
use bin_packing::two_d::constrained::{
    ConstrainedOptions2D, ConstrainedProblem2D, Defect2D, SheetConstraints2D, solve_2d_constrained,
};
use bin_packing::two_d::optimization::{solve_2d_optimized, solve_2d_staged_optimized};
use bin_packing::two_d::staged::{
    StagedCutType2D, StagedOptions2D, StagedProblem2D, StagedRules2D, solve_2d_staged,
};
use bin_packing::two_d::{
    Placement2D, RectDemand2D, Sheet2D, TwoDAlgorithm, TwoDOptions, TwoDProblem, lower_bound_2d,
    solve_2d, solve_2d_demand_aware, solve_2d_mixed_rotations, solve_2d_recombined,
};
use serde::Serialize;
use serde_json::{Value, json};

#[path = "support/bar_benchmark.rs"]
mod bar_benchmark;
#[path = "support/box_inputs.rs"]
mod box_inputs;
#[path = "support/box_partitions.rs"]
mod box_partitions;
#[path = "support/box_triples.rs"]
mod box_triples;
#[path = "../benches/support/controls.rs"]
mod controls;
#[path = "support/holdout.rs"]
mod holdout;
#[path = "support/packing_inputs.rs"]
mod packing_inputs;
#[path = "support/sheet_benchmark.rs"]
mod sheet_benchmark;

fn certificate(
    dimension: &str,
    label: impl Into<String>,
    problem: &impl Serialize,
    solution: &impl Serialize,
) -> Value {
    json!({
        "dimension": dimension,
        "label": label.into(),
        "problem": problem,
        "solution": solution,
        "accepted": true,
    })
}

fn reject(cases: &mut Vec<Value>, source: &Value, label: &str, mutate: impl FnOnce(&mut Value)) {
    let mut forged = source.clone();
    forged["label"] = json!(label);
    forged["accepted"] = json!(false);
    mutate(&mut forged);
    cases.push(forged);
}

fn linear_cases(cases: &mut Vec<Value>) {
    for (rows, bars) in [(20, 9), (50, 22)] {
        let problem = bar_benchmark::bar_order(rows);
        for algorithm in [
            OneDAlgorithm::FirstFitDecreasing,
            OneDAlgorithm::BestFitDecreasing,
            OneDAlgorithm::LocalSearch,
            OneDAlgorithm::Auto,
        ] {
            let options = OneDOptions { algorithm, seed: Some(13), ..Default::default() };
            let solution = solve_1d(problem.clone(), options).expect("benchmark order");
            assert_eq!(solution.stock_count, bars);
            cases.push(certificate(
                "optimal_1d",
                format!("1D {algorithm:?} benchmark with {rows} rows"),
                &problem,
                &solution,
            ));
        }
    }

    let mut varied = bar_problem(20, 1, 1);
    varied.stock[0].kerf = 1;
    varied.stock[0].trim = 2;
    varied.stock[0].available = Some(11);
    varied.demands = [(2, 3), (3, 9), (4, 4), (5, 4), (9, 2), (11, 4), (12, 2), (13, 3), (14, 1)]
        .into_iter()
        .flat_map(|(w, n)| std::iter::repeat_n(w - 1, n))
        .enumerate()
        .map(|(i, length)| CutDemand1D { name: i.to_string(), length, quantity: 1 })
        .collect();
    let completed = solve_1d(varied.clone(), Default::default()).expect("complements");
    assert_eq!(completed.algorithm, "bin_completion");
    assert!(completed.exact && completed.stock_count == 11);
    cases.push(certificate("optimal_1d", "exact complements", &varied, &completed));
    cases.push(certificate("accounting_1d", "complement totals", &varied, &completed));

    for (label, weights, bars) in [
        ("full_triples", [3, 3, 3, 4, 4, 4, 4, 5, 6].repeat(4), 12),
        ("pair_matching", [5, 7].repeat(20), 20),
        // The material bound gives 19, 18 and 25 respectively. These
        // cases require unit prices, a heavy threshold, and all singletons.
        ("pair_matching", [5, 6].repeat(20), 20),
        ("pair_matching", [[5, 7].repeat(10), vec![6; 8], vec![8; 5]].concat(), 19),
        ("first_fit_decreasing", [7, 7, 7, 8].repeat(10), 40),
    ] {
        let mut order = bar_problem(13, 1, 1);
        order.stock[0].kerf = 1;
        order.stock[0].trim = 2;
        order.stock[0].available = Some(bars);
        order.demands = weights
            .into_iter()
            .enumerate()
            .map(|(i, w)| CutDemand1D { name: format!("cut-{i}"), length: w - 1, quantity: 1 })
            .collect();
        let s = solve_1d(order.clone(), Default::default()).expect("matched order");
        assert_eq!(s.algorithm, label);
        assert!(s.exact && s.stock_count == bars);
        let case = certificate("optimal_1d", format!("{label} {bars} bars"), &order, &s);
        if bars == 19 {
            // Split a genuine pair across two bars. The order is still
            // fulfilled and the metadata still claims optimality.
            let mut split = case.clone();
            split["problem"]["stock"][0]["available"] = json!(20);
            split["solution"]["stock_count"] = json!(20);
            split["solution"]["lower_bound"] = json!(20.0);
            let layouts = split["solution"]["layouts"].as_array_mut().expect("bars");
            let i = s.layouts.iter().position(|b| b.cuts.len() == 2).expect("pair");
            let pair = layouts.swap_remove(i);
            for cut in pair["cuts"].as_array().expect("cuts") {
                let used = cut["length"].as_u64().expect("length");
                layouts.push(json!({
                    "stock_name": "bar", "stock_length": 13, "cuts": [cut],
                    "used_length": used, "remaining_length": 11 - used, "waste": 11 - used,
                }));
            }
            reject(cases, &split, "a split pair cannot justify an extra bar", |_| {});
            split["dimension"] = json!("1d");
            split["label"] = json!("the split pair still fits");
            cases.push(split);
        }
        cases.push(case);
    }

    // Padded load 299 fits the 13-bar material bound exactly. At h=10,
    // k=2 and r=3 the shortfall is 66, allowing just nine extra cuts.
    // A 13-bar packing could therefore contain at most 35 of the 36 cuts.
    let mut shortfall = bar_problem(24, 1, 1);
    shortfall.stock[0].kerf = 1;
    shortfall.stock[0].trim = 2;
    shortfall.stock[0].available = Some(14);
    shortfall.demands = [9, 6, 3, 6, 7, 5]
        .into_iter()
        .enumerate()
        .flat_map(|(i, n)| std::iter::repeat_n(5 + i as u32, n))
        .enumerate()
        .map(|(i, length)| CutDemand1D { name: i.to_string(), length, quantity: 1 })
        .collect();
    let result = solve_1d(shortfall.clone(), Default::default()).expect("shortfall bound");
    assert_eq!(result.algorithm, "bin_completion");
    assert!(result.exact && result.stock_count == 14);
    cases.push(certificate("optimal_1d", "shortfall beats padded material", &shortfall, &result));
    cases.push(certificate("accounting_1d", "shortfall accounting", &shortfall, &result));

    // With unlimited stock and column generation enabled, the same proof
    // must survive even if enumeration alone would hit its pattern cap.
    shortfall.stock[0].available = None;
    let options = OneDOptions {
        auto_exact_max_types: 36,
        auto_exact_max_quantity: 36,
        column_generation_rounds: 0,
        exact_pattern_limit: 5,
        ..Default::default()
    };
    let certified = solve_1d(shortfall.clone(), options).expect("unlimited shortfall");
    assert_eq!(certified.algorithm, "bin_completion");
    assert!(certified.exact && certified.stock_count == 14);
    assert_eq!(certified.lower_bound, Some(14.0));
    assert_eq!(certified.metrics.explored_states, 0);
    let mut longer = solve_1d(
        shortfall.clone(),
        OneDOptions { algorithm: OneDAlgorithm::FirstFitDecreasing, ..Default::default() },
    )
    .expect("first fit on the same cuts");
    assert!(longer.unplaced.is_empty() && longer.stock_count > certified.stock_count);
    longer.exact = true;
    longer.lower_bound = Some(longer.stock_count as f64);
    let valid = certificate("1d", "longer shortfall layout fits", &shortfall, &longer);
    reject(cases, &valid, "shortfall cannot certify extra bars", |case| {
        case["dimension"] = json!("optimal_1d");
    });
    cases.push(valid);

    // Martello-Toth L2 witness: padded cap = 100 (length 101, trim 2, kerf 1 -> usable 99),
    // padded cuts = [81, 51, 51, 38, 38, 38, 2] (sum 299 -> material bound 3;
    // cut 2 <= 100/3 -> pairing N/A; every shortfall h gives <= 3; L2 at alpha=38 proves 4).
    let mut l2_order = bar_problem(101, 1, 1);
    l2_order.stock[0].kerf = 1;
    l2_order.stock[0].trim = 2;
    l2_order.stock[0].available = None;
    l2_order.demands = [80, 50, 50, 37, 37, 37, 1]
        .into_iter()
        .enumerate()
        .map(|(i, length)| CutDemand1D { name: format!("l2-{i}"), length, quantity: 1 })
        .collect();
    let l2_sol = solve_1d(l2_order.clone(), OneDOptions::default()).expect("L2 optimum");
    assert!(l2_sol.exact && l2_sol.stock_count == 4 && l2_sol.unplaced.is_empty());
    let l2_cert = certificate(
        "optimal_1d",
        "Martello-Toth L2 beats material and shortfall",
        &l2_order,
        &l2_sol,
    );
    cases.push(certificate("accounting_1d", "Martello-Toth L2 accounting", &l2_order, &l2_sol));
    // Split a 2-cut bar into two single-cut bars (5 bars): still physically valid ("1d"),
    // but L2 only certifies 4 bars so "optimal_1d" must reject 5.
    let mut l2_split = l2_cert.clone();
    l2_split["solution"]["stock_count"] = json!(5);
    l2_split["solution"]["lower_bound"] = json!(5.0);
    let split_layouts = l2_split["solution"]["layouts"].as_array_mut().expect("L2 layouts");
    let pair_idx = l2_sol.layouts.iter().position(|b| b.cuts.len() == 2).expect("L2 pair bar");
    let pair_bar = split_layouts.swap_remove(pair_idx);
    for cut in pair_bar["cuts"].as_array().expect("pair cuts") {
        let used = cut["length"].as_u64().expect("cut length");
        split_layouts.push(json!({
            "stock_name": "bar", "stock_length": 101, "cuts": [cut],
            "used_length": used, "remaining_length": 99 - used, "waste": 99 - used,
        }));
    }
    reject(cases, &l2_split, "Martello-Toth L2 rejects suboptimal 5-bar claim", |_| {});
    l2_split["dimension"] = json!("1d");
    l2_split["label"] = json!("Martello-Toth L2 5-bar split still fits");
    cases.push(l2_split);
    cases.push(l2_cert);

    let mut repeated = bar_problem(13, 10, 27);
    repeated.stock[0].available = Some(55);
    repeated.stock[0].kerf = 1;
    repeated.stock[0].trim = 2;
    repeated.demands.extend([
        CutDemand1D { name: "long".into(), length: 7, quantity: 23 },
        CutDemand1D { name: "mid".into(), length: 2, quantity: 25 },
        CutDemand1D { name: "short".into(), length: 1, quantity: 31 },
    ]);
    let cover = solve_1d(repeated.clone(), Default::default()).expect("repeated demand");
    assert_eq!(cover.algorithm, "repeated_patterns");
    assert_eq!((cover.exact, cover.stock_count), (true, 55));
    cases.push(certificate("1d", "repeated pattern physical replay", &repeated, &cover));

    let mut capped = bar_problem(9, 3, 1);
    capped.stock[0].available = Some(2);
    capped.stock[0].trim = 2;
    capped.stock[0].kerf = 1;
    capped.demands.extend([
        CutDemand1D { name: "mid".into(), length: 2, quantity: 2 },
        CutDemand1D { name: "short".into(), length: 1, quantity: 3 },
    ]);
    let repaired = solve_1d(capped.clone(), Default::default()).expect("bar exchange");
    assert_eq!(repaired.algorithm, "local_search");
    assert!(repaired.exact && repaired.stock_count == 2);
    cases.push(certificate("optimal_1d", "exchange respects kerf and trim", &capped, &repaired));

    let mut lattice = bar_problem(12, 3, 4);
    lattice.stock[0].kerf = 1;
    lattice.stock[0].trim = 2;
    lattice.stock[0].available = None;
    lattice.demands.push(CutDemand1D { name: "long".into(), length: 5, quantity: 1 });
    let certified = solve_1d(lattice.clone(), Default::default()).expect("divisible bar");
    assert_eq!((certified.stock_count, certified.exact), (3, true));
    cases.push(certificate("optimal_1d", "unreachable bar tail", &lattice, &certified));

    let mut problem = OneDProblem {
        stock: vec![Stock1D {
            name: "bar".into(),
            length: 11,
            kerf: 2,
            trim: 1,
            cost: 1.0,
            available: None,
        }],
        demands: vec![CutDemand1D { name: "rail".into(), length: 4, quantity: 3 }],
    };
    for algorithm in [
        OneDAlgorithm::Auto,
        OneDAlgorithm::FirstFitDecreasing,
        OneDAlgorithm::BestFitDecreasing,
        OneDAlgorithm::LocalSearch,
        OneDAlgorithm::ColumnGeneration,
    ] {
        let options = OneDOptions { algorithm, seed: Some(42), ..OneDOptions::default() };
        let solution = solve_1d(problem.clone(), options).expect("linear fixture should solve");
        assert!(solution.unplaced.is_empty(), "{algorithm:?} dropped a rail");
        cases.push(certificate("1d", format!("1D {algorithm:?}"), &problem, &solution));
        if algorithm == OneDAlgorithm::ColumnGeneration {
            let optimal = certificate("optimal_1d", "1D minimum stock count", &problem, &solution);
            let mut extra_stock = optimal.clone();
            let layouts: Vec<_> = solution
                .layouts
                .iter()
                .flat_map(|layout| {
                    layout.cuts.iter().map(|cut| {
                        json!({
                            "stock_name": layout.stock_name,
                            "stock_length": layout.stock_length,
                            "cuts": [cut],
                            "used_length": 4,
                            "remaining_length": 6,
                            "waste": 6,
                        })
                    })
                })
                .collect();
            extra_stock["solution"]["layouts"] = json!(layouts);
            extra_stock["solution"]["stock_count"] = json!(layouts.len());
            reject(cases, &extra_stock, "1D feasible solution fails optimality witness", |_| {});
            extra_stock["dimension"] = json!("1d");
            extra_stock["label"] = json!("1D same extra-stock witness passes feasibility");
            cases.push(extra_stock);
            cases.push(optimal);
        }
    }
    let options = OneDOptions::default();
    let count = solve_1d_arc_flow(problem.clone(), options.clone()).expect("arc-flow fixture");
    let cost = solve_1d_min_cost(problem.clone(), options).expect("minimum-cost fixture");
    assert!(count.unplaced.is_empty());
    assert!(cost.unplaced.is_empty());
    cases.push(certificate("optimal_1d", "1D arc-flow stock-count witness", &problem, &count));
    cases.push(certificate("optimal_1d", "1D single-price minimum-cost layout", &problem, &cost));

    problem.stock[0].available = Some(1);
    let solution =
        solve_1d(problem.clone(), OneDOptions::default()).expect("capped stock can solve");
    assert_eq!(solution.layouts[0].cuts.len(), 2);
    assert_eq!(solution.unplaced.len(), 1);
    let valid = certificate("1d", "1D trim, kerf, and stock shortage", &problem, &solution);
    reject(cases, &valid, "1D reported usage omits the saw gap", |case| {
        let layout = &mut case["solution"]["layouts"][0];
        layout["used_length"] = json!(8);
        layout["remaining_length"] = json!(2);
        layout["waste"] = json!(2);
    });
    reject(cases, &valid, "1D material cannot reach the final cut after trim", |case| {
        case["problem"]["stock"][0]["trim"] = json!(2);
        case["solution"]["layouts"][0]["used_length"] = json!(9);
    });
    reject(cases, &valid, "1D stock cap exceeded with demand conserved", |case| {
        let layout = case["solution"]["layouts"][0].clone();
        case["solution"]["layouts"].as_array_mut().expect("layout list").push(layout);
        case["solution"]["stock_count"] = json!(2);
        case["problem"]["demands"][0]["quantity"] = json!(5);
    });
    reject(cases, &valid, "1D dropped shortage", |case| {
        case["solution"]["unplaced"] = json!([]);
    });
    cases.push(valid);

    problem.stock.push(Stock1D {
        name: "short bar".into(),
        length: 4,
        kerf: 0,
        trim: 0,
        cost: 1.0,
        available: Some(1),
    });
    problem.demands.push(CutDemand1D { name: "brace".into(), length: 4, quantity: 2 });
    let solution =
        solve_1d(problem.clone(), OneDOptions::default()).expect("mixed stock can solve");
    assert_eq!(solution.layouts.len(), 2);
    assert_eq!(solution.unplaced.len(), 2);
    let valid =
        certificate("1d", "1D mixed stock and equal-length demand types", &problem, &solution);
    let other_demand = if solution.unplaced[0].name == "rail" { "brace" } else { "rail" };
    reject(cases, &valid, "1D per-demand shortage is wrong despite equal totals", |case| {
        case["solution"]["unplaced"][0]["name"] = json!(other_demand);
    });
    reject(cases, &valid, "1D forged stock length", |case| {
        case["solution"]["layouts"][0]["stock_length"] = json!(12);
    });
    cases.push(valid);

    let problem = OneDProblem {
        stock: vec![
            Stock1D {
                name: "long".into(),
                length: 12,
                kerf: 0,
                trim: 0,
                cost: 14.0,
                available: Some(1),
            },
            Stock1D {
                name: "short".into(),
                length: 6,
                kerf: 0,
                trim: 0,
                cost: 6.0,
                available: Some(2),
            },
        ],
        demands: vec![CutDemand1D { name: "rail".into(), length: 6, quantity: 2 }],
    };
    let cheap = solve_1d_min_cost(problem.clone(), OneDOptions::default())
        .expect("two short bars cost less");
    assert_eq!(cheap.stock_count, 2);
    assert_eq!(cheap.total_cost, 12.0);
    let valid = certificate("min_cost_1d", "1D exact multi-stock cost bound", &problem, &cheap);
    reject(cases, &valid, "1D forged total cost below actual stock charge", |case| {
        case["solution"]["total_cost"] = json!(11.0);
    });
    cases.push(valid);

    let fewer = solve_1d(problem.clone(), OneDOptions::default()).expect("one long bar fits");
    assert_eq!(fewer.stock_count, 1);
    assert_eq!(fewer.total_cost, 14.0);
    let mut costly = certificate("min_cost_1d", "1D fewer bars with higher cost", &problem, &fewer);
    costly["accepted"] = json!(false);
    cases.push(costly);

    cases.push(certificate(
        "exact_1d",
        "1D count-first prefers one expensive bar",
        &problem,
        &fewer,
    ));
    cases.push(certificate(
        "exact_min_cost_1d",
        "1D cost-first prefers two cheap bars",
        &problem,
        &cheap,
    ));
    let mut wrong_objective = certificate(
        "exact_1d",
        "1D cost optimum loses under count-first ranking",
        &problem,
        &cheap,
    );
    wrong_objective["accepted"] = json!(false);
    cases.push(wrong_objective);
    let mut wrong_objective = certificate(
        "exact_min_cost_1d",
        "1D count optimum loses under cost-first ranking",
        &problem,
        &fewer,
    );
    wrong_objective["accepted"] = json!(false);
    cases.push(wrong_objective);

    let mut free_stock = problem.clone();
    free_stock.stock[0].cost = 0.0;
    free_stock.stock[1].cost = -0.0;
    let free = solve_1d_min_cost(free_stock.clone(), OneDOptions::default())
        .expect("zero prices use the bar-count tie-breaker");
    assert_eq!(free.stock_count, 1, "signed zero prices must compare equally");
    cases.push(certificate(
        "exact_min_cost_1d",
        "1D positive and negative zero prices are equal",
        &free_stock,
        &free,
    ));

    let mut problem = OneDProblem {
        stock: vec![
            Stock1D {
                name: "wide".into(),
                length: 14,
                kerf: 2,
                trim: 1,
                cost: 8.0,
                available: Some(1),
            },
            Stock1D {
                name: "narrow".into(),
                length: 8,
                kerf: 0,
                trim: 1,
                cost: 7.0,
                available: Some(2),
            },
        ],
        demands: vec![CutDemand1D { name: "rail".into(), length: 6, quantity: 2 }],
    };
    let solution = solve_1d_min_cost(problem.clone(), OneDOptions::default())
        .expect("trim and kerf force two bars");
    assert!(solution.exact);
    assert_eq!(solution.total_cost, 14.0);
    let exact = certificate(
        "exact_min_cost_1d",
        "1D exact cost despite inconclusive usable-length bound",
        &problem,
        &solution,
    );
    reject(cases, &exact, "1D price bound is too weak on the same optimum", |case| {
        case["dimension"] = json!("min_cost_1d");
    });
    reject(cases, &exact, "1D exact search validates reported waste", |case| {
        case["solution"]["total_waste"] = json!(0);
    });
    cases.push(exact);

    problem.stock[1].available = Some(1);
    problem.demands[0].quantity = 3;
    let partial = solve_1d_arc_flow(problem.clone(), OneDOptions::default())
        .expect("inventory forces a shortage");
    assert!(partial.exact);
    assert_eq!(partial.unplaced.len(), 1);
    let exact = certificate("exact_1d", "1D partial fulfillment is optimal", &problem, &partial);
    reject(cases, &exact, "1D better fulfillment becomes possible with more stock", |case| {
        case["problem"]["stock"][1]["available"] = json!(2);
    });
    cases.push(exact);

    problem.stock[1].available = None;
    problem.demands[0].quantity = 8;
    let larger = solve_1d_arc_flow(problem.clone(), OneDOptions::default())
        .expect("larger exact solver fixture");
    assert!(larger.exact);
    cases.push(certificate("1d", "1D feasible above exact proof budget", &problem, &larger));
    let mut over_budget =
        certificate("exact_1d", "1D exact checker fails closed over budget", &problem, &larger);
    over_budget["accepted"] = json!(false);
    cases.push(over_budget);
}

fn sheet_cases(cases: &mut Vec<Value>) {
    // Certify Auto's placements independently of the constructive witness.
    for id in 0..packing_inputs::PER_FAMILY * packing_inputs::FAMILIES.len() as u32 {
        let problem = packing_inputs::verified_problem(id);
        let options = TwoDOptions { seed: Some(13), ..Default::default() };
        let solution = solve_2d(problem.clone(), options).expect("one-sheet challenge");
        assert!(solution.unplaced.is_empty(), "case {id}");
        assert_eq!(solution.sheet_count, 1, "case {id}");
        cases.push(certificate(
            "optimal_2d",
            format!("2D Auto one-sheet challenge {id}"),
            &problem,
            &solution,
        ));
    }

    for (rows, area_bound) in [(16, 1), (32, 2), (64, 4)] {
        for kerf in [0, 2] {
            let problem = sheet_benchmark::sheet_order(rows, kerf);
            for min_usable_side in [0, 4] {
                let options = TwoDOptions {
                    algorithm: TwoDAlgorithm::Auto,
                    seed: Some(17),
                    min_usable_side,
                    ..Default::default()
                };
                let solution = solve_2d(problem.clone(), options).expect("benchmark panel order");
                assert!(solution.unplaced.is_empty());
                let tag = if kerf == 0 {
                    assert_eq!(solution.sheet_count, area_bound);
                    "optimal_2d"
                } else {
                    "2d"
                };
                cases.push(certificate(
                    tag,
                    format!("2D Auto benchmark, {rows} rows, kerf {kerf}, side {min_usable_side}"),
                    &problem,
                    &solution,
                ));
            }
        }
    }

    let mut panels = sheet_problem((29, 22), (1, 1), 1);
    panels.sheets[0].kerf = 1;
    panels.sheets[0].quantity = Some(3);
    panels.demands = [
        (9, [11, 6, 3, 10]),
        (14, [5, 6, 3, 16]),
        (14, [2, 6, 18, 4]),
        (9, [2, 12, 9, 7]),
        (14, [8, 6, 9, 7]),
        (9, [14, 6, 3, 7]),
    ]
    .into_iter()
    .flat_map(|(h, widths)| widths.map(|w| (w - 1, h - 1)))
    .enumerate()
    .map(|(i, (width, height))| RectDemand2D {
        name: i.to_string(),
        width,
        height,
        quantity: 1,
        can_rotate: false,
    })
    .collect();
    let filled =
        solve_2d(panels.clone(), TwoDOptions { guillotine_required: true, ..Default::default() })
            .expect("strips");
    assert_eq!(filled.algorithm, "strip_knapsack");
    assert!(filled.guillotine && filled.sheet_count == 3 && filled.unplaced.is_empty());
    cases.push(certificate("2d", "paired strips with kerf", &panels, &filled));
    cases.push(certificate("accounting_2d", "strip totals", &panels, &filled));

    // Realistic 4x8 ft kerfed plywood cabinet order (mixed grain, panel-saw guillotine).
    let plywood = TwoDProblem {
        sheets: vec![Sheet2D {
            name: "plywood-4x8".into(),
            width: 2440,
            height: 1220,
            cost: 1.0,
            quantity: None,
            kerf: 3,
            edge_kerf_relief: false,
        }],
        demands: vec![
            RectDemand2D {
                name: "side".into(),
                width: 760,
                height: 580,
                quantity: 4,
                can_rotate: false,
            },
            RectDemand2D {
                name: "shelf".into(),
                width: 820,
                height: 560,
                quantity: 4,
                can_rotate: true,
            },
            RectDemand2D {
                name: "door".into(),
                width: 720,
                height: 410,
                quantity: 4,
                can_rotate: false,
            },
            RectDemand2D {
                name: "drawer".into(),
                width: 520,
                height: 190,
                quantity: 6,
                can_rotate: true,
            },
        ],
    };
    let ply_sol = solve_2d(
        plywood.clone(),
        TwoDOptions { guillotine_required: true, seed: Some(7), ..Default::default() },
    )
    .expect("plywood cabinet guillotine");
    assert!(ply_sol.guillotine && ply_sol.unplaced.is_empty());
    let ply_valid = certificate("2d", "kerfed plywood cabinet guillotine", &plywood, &ply_sol);
    reject(cases, &ply_valid, "kerfed plywood rejects touching parts", |case| {
        let p = &mut case["solution"]["layouts"][0]["placements"];
        let x0 = p[0]["x"].as_u64().expect("x0");
        let y0 = p[0]["y"].as_u64().expect("y0");
        let w0 = p[0]["width"].as_u64().expect("w0");
        p[1]["x"] = json!(x0 + w0);
        p[1]["y"] = json!(y0);
    });
    cases.push(ply_valid);
    cases.push(certificate(
        "accounting_2d",
        "kerfed plywood cabinet accounting",
        &plywood,
        &ply_sol,
    ));

    let mut rotations = sheet_problem((27, 19), (5, 4), 6);
    rotations.sheets[0].quantity = None;
    rotations.sheets[0].kerf = 1;
    rotations.demands[0].can_rotate = true;
    rotations.demands.extend([
        RectDemand2D { name: "a".into(), width: 4, height: 5, quantity: 4, can_rotate: true },
        RectDemand2D { name: "b".into(), width: 8, height: 11, quantity: 7, can_rotate: true },
    ]);
    let result = solve_2d(
        rotations.clone(),
        TwoDOptions { algorithm: TwoDAlgorithm::RotationSearch, ..Default::default() },
    )
    .expect("cached rotation replay");
    cases.push(certificate("2d", "shared MaxRects prefixes", &rotations, &result));
    cases.push(certificate("accounting_2d", "shared MaxRects totals", &rotations, &result));

    let mut source = sheet_problem((28, 22), (17, 7), 11);
    source.sheets[0].kerf = 2;
    source.sheets[0].quantity = Some(9);
    source.demands[0].can_rotate = true;
    source.demands.extend([
        RectDemand2D { name: "side".into(), width: 9, height: 14, quantity: 9, can_rotate: true },
        RectDemand2D { name: "door".into(), width: 8, height: 11, quantity: 13, can_rotate: true },
    ]);
    let packed = solve_2d(
        source.clone(),
        TwoDOptions { guillotine_required: true, seed: Some(13), ..Default::default() },
    )
    .expect("padded sheets");
    assert!(packed.guillotine && packed.unplaced.is_empty());
    assert_eq!(packed.algorithm, "slicing_patterns");
    cases.push(certificate("2d", "unit-depth slicing with kerf", &source, &packed));
    cases.push(certificate("accounting_2d", "unit-depth sheet totals", &source, &packed));

    for (width, quantity, algorithm) in [(5, 4, "contour"), (6, 5, "regular_bands")] {
        let mut source = sheet_problem((width, 5), (3, 2), quantity);
        source.demands[0].can_rotate = true;
        let packed = solve_2d_adaptive(source.clone(), Default::default()).expect("one sheet");
        assert!(packed.count_optimal);
        assert_eq!(packed.solution.algorithm, algorithm);
        for tag in ["optimal_2d", "accounting_2d"] {
            cases.push(certificate(
                tag,
                format!("{algorithm} with mixed rotations"),
                &source,
                &packed.solution,
            ));
        }
    }
    let problem = TwoDProblem {
        sheets: vec![Sheet2D {
            name: "sheet".into(),
            width: 48,
            height: 10,
            cost: 1.0,
            quantity: Some(1),
            kerf: 1,
            edge_kerf_relief: true,
        }],
        demands: vec![RectDemand2D {
            name: "panel".into(),
            width: 24,
            height: 10,
            quantity: 3,
            can_rotate: false,
        }],
    };
    for algorithm in [
        TwoDAlgorithm::Auto,
        TwoDAlgorithm::MaxRects,
        TwoDAlgorithm::MaxRectsBestShortSideFit,
        TwoDAlgorithm::MaxRectsBestLongSideFit,
        TwoDAlgorithm::MaxRectsBottomLeft,
        TwoDAlgorithm::MaxRectsContactPoint,
        TwoDAlgorithm::Skyline,
        TwoDAlgorithm::SkylineMinWaste,
        TwoDAlgorithm::Guillotine,
        TwoDAlgorithm::GuillotineBestShortSideFit,
        TwoDAlgorithm::GuillotineBestLongSideFit,
        TwoDAlgorithm::GuillotineShorterLeftoverAxis,
        TwoDAlgorithm::GuillotineLongerLeftoverAxis,
        TwoDAlgorithm::GuillotineMinAreaSplit,
        TwoDAlgorithm::GuillotineMaxAreaSplit,
        TwoDAlgorithm::NextFitDecreasingHeight,
        TwoDAlgorithm::FirstFitDecreasingHeight,
        TwoDAlgorithm::BestFitDecreasingHeight,
        TwoDAlgorithm::MultiStart,
        TwoDAlgorithm::RotationSearch,
    ] {
        let options = TwoDOptions { algorithm, seed: Some(42), ..TwoDOptions::default() };
        let solution = solve_2d(problem.clone(), options).expect("sheet fixture should solve");
        assert_eq!(solution.layouts[0].placements.len(), 2, "{algorithm:?} missed edge relief");
        assert_eq!(solution.unplaced[0].quantity, 1, "{algorithm:?} missed the shortage");
        cases.push(certificate("2d", format!("2D {algorithm:?}"), &problem, &solution));
    }

    let solution =
        solve_2d(problem.clone(), TwoDOptions::default()).expect("edge relief can solve");
    let valid = certificate("2d", "2D edge relief source", &problem, &solution);
    reject(cases, &valid, "2D forbidden edge overrun", |case| {
        case["problem"]["sheets"][0]["edge_kerf_relief"] = json!(false);
    });
    reject(cases, &valid, "2D touching panels violate positive kerf", |case| {
        let placements = &mut case["solution"]["layouts"][0]["placements"];
        placements[0]["x"] = json!(0);
        placements[1]["x"] = json!(24);
    });
    reject(cases, &valid, "2D overlapping panels", |case| {
        let placements = &mut case["solution"]["layouts"][0]["placements"];
        placements[0]["x"] = json!(0);
        placements[1]["x"] = json!(23);
    });
    reject(cases, &valid, "2D forged unplaced identity", |case| {
        case["solution"]["unplaced"][0]["name"] = json!("unknown panel");
    });
    reject(cases, &valid, "2D forged layout count", |case| {
        case["solution"]["sheet_count"] = json!(2);
    });
    reject(cases, &valid, "2D unknown stock identity", |case| {
        case["solution"]["layouts"][0]["sheet_name"] = json!("unknown sheet");
    });

    let mut tiled = problem.clone();
    tiled.sheets[0].quantity = None;
    tiled.demands[0].quantity = 5;
    let solution = solve_2d(tiled.clone(), TwoDOptions::default()).expect("uncapped sheet tiling");
    assert_eq!(solution.sheet_count, 3);
    assert!(solution.unplaced.is_empty());
    cases.push(certificate("optimal_2d", "2D minimum sheet count", &tiled, &solution));

    let mut rotated = problem;
    rotated.demands[0] = RectDemand2D {
        width: 10,
        height: 24,
        quantity: 1,
        can_rotate: true,
        name: "rotated panel".into(),
    };
    let solution =
        solve_2d(rotated.clone(), TwoDOptions::default()).expect("quarter turn should fit");
    assert!(solution.layouts[0].placements[0].rotated);
    let valid = certificate("2d", "2D forced quarter turn", &rotated, &solution);
    reject(cases, &valid, "2D forbidden quarter turn", |case| {
        case["problem"]["demands"][0]["can_rotate"] = json!(false);
    });
    cases.push(valid);

    let square = Sheet2D {
        name: "square".into(),
        width: 5,
        height: 5,
        cost: 1.0,
        quantity: None,
        kerf: 0,
        edge_kerf_relief: false,
    };
    let problem = TwoDProblem {
        sheets: vec![square.clone()],
        demands: vec![RectDemand2D {
            name: "tile".into(),
            width: 3,
            height: 3,
            quantity: 2,
            can_rotate: false,
        }],
    };
    let solution =
        solve_2d(problem.clone(), TwoDOptions::default()).expect("two tiles need two sheets");
    assert_eq!(solution.sheet_count, 2);
    assert!(solution.unplaced.is_empty());
    let exact = certificate(
        "exact_count_2d",
        "2D exact count despite a loose area bound",
        &problem,
        &solution,
    );
    reject(cases, &exact, "2D area alone cannot certify this result", |case| {
        case["dimension"] = json!("optimal_2d");
    });
    let mut mixed = problem;
    mixed.sheets.push(Sheet2D { name: "wide".into(), width: 6, quantity: Some(0), ..square });
    let capped = certificate(
        "exact_count_2d",
        "2D cheaper layout requires unavailable stock",
        &mixed,
        &solution,
    );
    reject(cases, &capped, "2D wider sheet makes the same feasible result suboptimal", |case| {
        case["problem"]["sheets"][1]["quantity"] = json!(1);
    });
    cases.extend([exact, capped]);
}

// The controls use the same options as the Criterion runs. For the
// dense pair and triple, capacity alone cannot prove the count. Check
// the layouts, including accounting for unplaced items under shortage.
fn control_cases(cases: &mut Vec<Value>) {
    let cuts = controls::short_bars();
    for algorithm in
        [OneDAlgorithm::FirstFitDecreasing, OneDAlgorithm::BestFitDecreasing, OneDAlgorithm::Auto]
    {
        let options = OneDOptions { algorithm, seed: Some(13), ..Default::default() };
        let s = solve_1d(cuts.clone(), options).expect("complementary cuts");
        cases.push(certificate("optimal_1d", format!("short bars {algorithm:?}"), &cuts, &s));
    }
    for rotate in [false, true] {
        let p = controls::millimetre_panels(rotate);
        let options =
            TwoDOptions { guillotine_required: true, seed: Some(17), ..Default::default() };
        let s = solve_2d(p.clone(), options).expect("panel order");
        assert!(s.guillotine);
        cases.push(certificate("optimal_2d", format!("large panels {rotate}"), &p, &s));
    }
    for stock in [None, Some(1)] {
        let p = controls::dense_sheet(stock);
        let s = solve_2d(p.clone(), TwoDOptions { seed: Some(17), ..Default::default() })
            .expect("conflicting panels");
        let kind = if stock.is_none() { "conflict_2d" } else { "2d" };
        cases.push(certificate(kind, format!("dense pair {stock:?}"), &p, &s));
        let p = controls::dense_bin(stock);
        let options = ThreeDOptions { seed: Some(7), multistart_runs: 0, ..Default::default() };
        let s = solve_3d(p.clone(), options).expect("conflicting boxes");
        assert_eq!(s.exact, stock.is_none());
        let kind = if stock.is_none() { "conflict_3d" } else { "3d" };
        let witness = certificate(kind, format!("dense triple {stock:?}"), &p, &s);
        if stock.is_none() {
            let mut opened = witness.clone();
            for d in opened["problem"]["demands"].as_array_mut().expect("cartons") {
                d["allowed_rotations"] = json!(RotationMask3D::ALL);
            }
            reject(cases, &opened, "all rotations break the forced triple", |_| {});
            opened["dimension"] = json!("3d");
            opened["label"] = json!("same layout remains feasible after allowing rotations");
            cases.push(opened);
        }
        cases.push(witness);
    }
}

// On a miss, certify the planted optimum separately from the solver's
// actual placements. A miss must be feasible and cannot claim exactness.
// The small negative controls require independent exhaustive exclusion.
fn holdout_cases(cases: &mut Vec<Value>) {
    for (i, (problem, options, optimum)) in holdout::bars().enumerate() {
        let s = solve_1d(problem.clone(), options).expect("repeated bar order");
        assert!(s.unplaced.is_empty() && s.stock_count == optimum);
        assert!(s.lower_bound.is_none_or(|b| b <= optimum as f64));
        cases.push(certificate("optimal_1d", format!("1D repeated {i}"), &problem, &s));
    }
    let sheets =
        holdout::sheets().map(|p| (p, false)).chain(holdout::sheet_negatives().map(|p| (p, true)));
    for (i, ((problem, options, optimum), negative)) in sheets.enumerate() {
        let s = solve_2d(problem.clone(), options).expect("evaluation sheet");
        assert!(s.unplaced.is_empty() && s.sheet_count >= optimum);
        assert!(lower_bound_2d(&problem).expect("valid sheet") <= optimum);
        let kind = if negative {
            "exact_count_2d"
        } else if s.sheet_count == optimum {
            "optimal_2d"
        } else {
            let stock = &problem.sheets[0];
            let placements: Vec<_> = holdout::partition::<2>(i, holdout::SEED)
                .1
                .into_iter()
                .zip(&problem.demands)
                .map(|(([x, y], _), d)| Placement2D {
                    name: d.name.clone(),
                    x,
                    y,
                    width: d.width,
                    height: d.height,
                    rotated: false,
                })
                .collect();
            let layout = json!({
                "sheet_name": stock.name, "width": stock.width, "height": stock.height,
                "placements": placements,
            });
            let witness = json!({
                "sheet_count": optimum, "layouts": vec![layout; optimum], "unplaced": [],
            });
            cases.push(certificate("optimal_2d", format!("2D witness {i}"), &problem, &witness));
            "2d"
        };
        cases.push(certificate(kind, format!("2D evaluation {i}"), &problem, &s));
    }
    let boxes =
        holdout::boxes().map(|p| (p, false)).chain(holdout::box_negatives().map(|p| (p, true)));
    for (i, ((problem, options, optimum), negative)) in boxes.enumerate() {
        if let Some(expanded) = holdout::expanded(&problem) {
            let s = solve_3d(expanded.clone(), options.clone()).expect("expanded carton order");
            assert!(s.unplaced.is_empty() && s.bin_count == optimum);
            assert!(s.lower_bound.is_none_or(|b| b <= optimum as f64));
            cases.push(certificate("optimal_3d", format!("3D expanded {i}"), &expanded, &s));
        }
        let s = solve_3d(problem.clone(), options).expect("evaluation bin");
        assert!(s.unplaced.is_empty() && s.bin_count >= optimum);
        assert!(s.lower_bound.is_none_or(|b| b <= optimum as f64));
        assert!(!s.exact || s.bin_count == optimum);
        let kind = if negative {
            "exact_count_3d"
        } else if s.bin_count == optimum {
            "optimal_3d"
        } else {
            let stock = &problem.bins[0];
            let placements: Vec<_> = holdout::partition::<3>(i, holdout::SEED)
                .1
                .into_iter()
                .zip(&problem.demands)
                .map(|(([x, y, z], _), d)| bin_packing::three_d::Placement3D {
                    name: d.name.clone(),
                    x,
                    y,
                    z,
                    width: d.width,
                    height: d.height,
                    depth: d.depth,
                    rotation: Rotation3D::Xyz,
                })
                .collect();
            let layout = json!({
                "bin_name": stock.name, "width": stock.width, "height": stock.height,
                "depth": stock.depth, "placements": placements,
            });
            let witness = json!({
                "bin_count": optimum, "layouts": vec![layout; optimum], "unplaced": [],
            });
            cases.push(certificate("optimal_3d", format!("3D witness {i}"), &problem, &witness));
            "3d"
        };
        cases.push(certificate(kind, format!("3D evaluation {i}"), &problem, &s));
    }
    // Real orders have no supplied count certificates. Check every
    // physical placement, quantity, rotation and stock against the input.
    if let Some(dir) = std::env::var_os("BIN_PACKING_GLASS_DIR") {
        for (i, (p, options)) in holdout::industrial_sheets(Path::new(&dir)).into_iter().enumerate()
        {
            let s = solve_2d(p.clone(), options).expect("glass order");
            assert!(s.unplaced.is_empty());
            cases.push(certificate("2d", format!("glass order {i}"), &p, &s));
        }
    }
    if let Some(dir) = std::env::var_os("BIN_PACKING_SHELF_DIR") {
        for (i, (p, options)) in holdout::industrial_boxes(Path::new(&dir)).into_iter().enumerate()
        {
            let s = solve_3d(p.clone(), options).expect("shelf order");
            assert!(s.unplaced.is_empty());
            cases.push(certificate("3d", format!("shelf order {i}"), &p, &s));
        }
    }
}

fn box_cases(cases: &mut Vec<Value>) {
    // Independently enumerate all feasible placements into fewer bins.
    // At most 36 origins per box in the two candidate bins, so even the
    // largest triple stays within the Lean checker's exhaustive limit.
    for (sizes, problem) in box_triples::instances() {
        let solution = solve_3d(problem.clone(), Default::default()).expect("tiny triple");
        assert!(solution.exact && solution.unplaced.is_empty(), "{sizes:?}");
        cases.push(certificate(
            "exact_count_3d",
            format!("3D Auto {sizes:?}"),
            &problem,
            &solution,
        ));
    }

    let single = (0..box_inputs::PER_FAMILY * box_inputs::FAMILIES.len() as u32).map(|id| {
        let options = ThreeDOptions { seed: Some(13), ..Default::default() };
        (format!("3D Auto one-bin challenge {id}"), box_inputs::verified_problem(id), options, 1)
    });
    let partitions = box_partitions::planted().enumerate().map(|(id, (p, options, bins))| {
        (format!("3D Auto planted partition {id}"), p, options, bins)
    });
    for (label, problem, options, bins) in single.chain(partitions) {
        let solution = solve_3d(problem.clone(), options).expect("Auto partition");
        assert!(solution.exact && solution.unplaced.is_empty(), "{label}");
        assert_eq!(solution.bin_count, bins, "{label}");
        cases.push(certificate("optimal_3d", label, &problem, &solution));
    }

    let mut tiled = box_problem((30, 23, 17), (1, 1, 1), 1);
    tiled.bins[0].quantity = Some(2);
    tiled.demands = [
        (4, 23, 17),
        (27, 23, 6),
        (30, 9, 3),
        (6, 2, 7),
        (6, 7, 7),
        (24, 9, 7),
        (30, 14, 10),
        (3, 23, 4),
        (26, 23, 17),
        (27, 23, 1),
        (3, 23, 2),
        (3, 23, 1),
    ]
    .into_iter()
    .enumerate()
    .map(|(i, (width, height, depth))| BoxDemand3D {
        name: i.to_string(),
        width,
        height,
        depth,
        quantity: 1,
        allowed_rotations: RotationMask3D::XYZ,
    })
    .collect();
    let cover =
        solve_3d(tiled.clone(), ThreeDOptions { guillotine_required: true, ..Default::default() })
            .expect("full roots");
    assert_eq!(cover.algorithm, "face_blocks");
    assert!(cover.guillotine && cover.exact && cover.bin_count == 2);
    cases.push(certificate("optimal_3d", "disjoint face cover", &tiled, &cover));
    cases.push(certificate("accounting_3d", "cover totals", &tiled, &cover));

    // Generalized widened + fully rotatable S3 face_blocks recovery (sub-bin embedding).
    let mut widened = tiled.clone();
    widened.bins[0].width += 1;
    for d in &mut widened.demands {
        d.allowed_rotations = RotationMask3D::ALL;
    }
    let widened_sol = solve_3d(
        widened.clone(),
        ThreeDOptions { guillotine_required: true, ..Default::default() },
    )
    .expect("widened rotatable face cover");
    assert_eq!(widened_sol.algorithm, "face_blocks");
    assert!(
        widened_sol.guillotine && widened_sol.unplaced.is_empty() && widened_sol.bin_count == 2
    );
    let widened_cert = certificate("3d", "widened S3 rotatable face cover", &widened, &widened_sol);
    reject(cases, &widened_cert, "widened S3 face cover rejects duplicate placement", |case| {
        let p = &mut case["solution"]["layouts"][0]["placements"];
        p[1] = p[0].clone();
    });
    cases.push(widened_cert);
    cases.push(certificate(
        "accounting_3d",
        "widened S3 rotatable face cover accounting",
        &widened,
        &widened_sol,
    ));

    let mut spaces = box_problem((10, 9, 8), (8, 3, 3), 1);
    let masks = [RotationMask3D::XYZ, RotationMask3D::UPRIGHT, RotationMask3D::ALL];
    for (i, (width, height, depth)) in
        [(6, 3, 2), (5, 4, 5), (2, 3, 4), (8, 6, 5), (5, 5, 7)].into_iter().enumerate()
    {
        spaces.demands.push(BoxDemand3D {
            name: i.to_string(),
            width,
            height,
            depth,
            quantity: 1,
            allowed_rotations: masks[(i + 1) % 3],
        });
    }
    let next = solve_3d(spaces.clone(), ThreeDOptions { multistart_runs: 0, ..Default::default() })
        .expect("mixed rotation space splitting");
    assert_eq!(next.algorithm, "adaptive_spaces");
    assert!(next.exact && next.bin_count == 1);
    cases.push(certificate("optimal_3d", "adaptive spaces", &spaces, &next));
    cases.push(certificate("accounting_3d", "adaptive space totals", &spaces, &next));

    let mut blocks = box_problem((10, 10, 9), (6, 6, 9), 1);
    for (name, width, height, depth, quantity) in
        [("a", 7, 4, 9, 1), ("b", 3, 4, 9, 1), ("c", 2, 6, 3, 6)]
    {
        blocks.demands.push(BoxDemand3D {
            name: name.into(),
            width,
            height,
            depth,
            quantity,
            allowed_rotations: RotationMask3D::XYZ,
        });
    }
    let packed = solve_3d(blocks.clone(), Default::default()).expect("face joins");
    assert_eq!(packed.algorithm, "face_blocks");
    assert!(packed.exact && packed.bin_count == 1);
    cases.push(certificate("optimal_3d", "face joins", &blocks, &packed));
    cases.push(certificate("accounting_3d", "face join totals", &blocks, &packed));

    // Two copies have the same dimensions but different demand labels.
    // Swapping a label must fail even though geometry and totals still fit.
    blocks.demands[3].quantity -= 1;
    blocks.demands.push(BoxDemand3D {
        name: "last".into(),
        quantity: 1,
        ..blocks.demands[3].clone()
    });
    let named = solve_3d(blocks.clone(), Default::default()).expect("distinct copies");
    assert_eq!(named.algorithm, "face_blocks");
    let valid = certificate("optimal_3d", "equal boxes with distinct names", &blocks, &named);
    reject(cases, &valid, "face cover reuses one demand and loses another", |case| {
        let placements =
            case["solution"]["layouts"][0]["placements"].as_array_mut().expect("boxes");
        let last = placements.iter_mut().find(|p| p["name"] == "last").expect("named box");
        last["name"] = json!("c");
    });
    cases.push(valid);

    for (label, stock, a, b, count) in [
        ("three to two", (60, 52, 64), (36, 28, 24, 50), (40, 32, 20, 60), 16),
        ("mixed final cut", (25, 21, 25), (7, 8, 3, 56), (12, 11, 4, 28), 2),
    ] {
        let mut p = box_problem(stock, (a.0, a.1, a.2), a.3);
        p.bins[0].quantity = None;
        p.demands[0].allowed_rotations = RotationMask3D::ALL;
        p.demands.push(BoxDemand3D {
            name: "second".into(),
            width: b.0,
            height: b.1,
            depth: b.2,
            quantity: b.3,
            allowed_rotations: RotationMask3D::ALL,
        });
        let s = solve_3d(p.clone(), Default::default()).expect("slicing layout");
        assert_eq!(s.algorithm, "slicing_patterns");
        assert_eq!(s.bin_count, count);
        cases.push(certificate("3d", label, &p, &s));
        cases.push(certificate("accounting_3d", label, &p, &s));
    }
    let mut problem = ThreeDProblem {
        bins: vec![Bin3D {
            name: "crate".into(),
            width: 6,
            height: 5,
            depth: 4,
            cost: 1.0,
            quantity: Some(1),
        }],
        demands: vec![BoxDemand3D {
            name: "box".into(),
            width: 2,
            height: 4,
            depth: 5,
            quantity: 4,
            allowed_rotations: RotationMask3D::XZY,
        }],
    };
    for algorithm in [
        ThreeDAlgorithm::Auto,
        ThreeDAlgorithm::ExtremePoints,
        ThreeDAlgorithm::ExtremePointsResidualSpace,
        ThreeDAlgorithm::ExtremePointsFreeVolume,
        ThreeDAlgorithm::ExtremePointsBottomLeftBack,
        ThreeDAlgorithm::ExtremePointsContactPoint,
        ThreeDAlgorithm::ExtremePointsEuclidean,
        ThreeDAlgorithm::Guillotine3D,
        ThreeDAlgorithm::Guillotine3DBestShortSideFit,
        ThreeDAlgorithm::Guillotine3DBestLongSideFit,
        ThreeDAlgorithm::Guillotine3DShorterLeftoverAxis,
        ThreeDAlgorithm::Guillotine3DLongerLeftoverAxis,
        ThreeDAlgorithm::Guillotine3DMinVolumeSplit,
        ThreeDAlgorithm::Guillotine3DMaxVolumeSplit,
        ThreeDAlgorithm::LayerBuilding,
        ThreeDAlgorithm::LayerBuildingMaxRects,
        ThreeDAlgorithm::LayerBuildingSkyline,
        ThreeDAlgorithm::LayerBuildingGuillotine,
        ThreeDAlgorithm::LayerBuildingShelf,
        ThreeDAlgorithm::WallBuilding,
        ThreeDAlgorithm::ColumnBuilding,
        ThreeDAlgorithm::DeepestBottomLeft,
        ThreeDAlgorithm::DeepestBottomLeftFill,
        ThreeDAlgorithm::FirstFitDecreasingVolume,
        ThreeDAlgorithm::BestFitDecreasingVolume,
        ThreeDAlgorithm::MultiStart,
        ThreeDAlgorithm::Grasp,
        ThreeDAlgorithm::LocalSearch,
    ] {
        let options = ThreeDOptions { algorithm, seed: Some(42), ..ThreeDOptions::default() };
        let solution = solve_3d(problem.clone(), options).expect("box fixture should solve");
        assert!(!solution.layouts[0].placements.is_empty(), "{algorithm:?} placed no boxes");
        assert!(!solution.unplaced.is_empty(), "{algorithm:?} exceeded physical capacity");
        cases.push(certificate("3d", format!("3D {algorithm:?}"), &problem, &solution));
    }
    let solution = solve_3d(problem.clone(), ThreeDOptions::default()).expect("box rotation fits");
    let valid = certificate("3d", "3D restricted orientation source", &problem, &solution);
    reject(cases, &valid, "3D forbidden orientation", |case| {
        case["problem"]["demands"][0]["allowed_rotations"] = json!(1);
    });
    reject(cases, &valid, "3D overlap from duplicated coordinates", |case| {
        let placements = &mut case["solution"]["layouts"][0]["placements"];
        placements[1] = placements[0].clone();
    });
    reject(cases, &valid, "3D depth outside the bin", |case| {
        case["solution"]["layouts"][0]["placements"][0]["z"] = json!(u32::MAX);
    });

    // Branch-and-bound requires a single uncapped stock and identity-only demands.
    problem.bins[0].quantity = None;
    problem.demands[0].height = 5;
    problem.demands[0].depth = 4;
    problem.demands[0].allowed_rotations = RotationMask3D::XYZ;
    let options =
        ThreeDOptions { algorithm: ThreeDAlgorithm::BranchAndBound, ..ThreeDOptions::default() };
    let solution = solve_3d(problem.clone(), options).expect("restricted exact fixture can solve");
    assert!(solution.unplaced.is_empty());
    cases.push(certificate("3d", "3D BranchAndBound", &problem, &solution));
    cases.push(certificate("optimal_3d", "3D minimum bin count", &problem, &solution));

    problem.bins[0].width = 5;
    problem.bins[0].depth = 5;
    problem.demands[0].width = 3;
    problem.demands[0].height = 3;
    problem.demands[0].depth = 3;
    problem.demands[0].quantity = 2;
    let solution =
        solve_3d(problem.clone(), ThreeDOptions::default()).expect("two cubes need two bins");
    assert!(solution.exact);
    assert_eq!(solution.algorithm, "regular_grid");
    assert_eq!(solution.bin_count, 2);
    assert!(solution.unplaced.is_empty());
    let exact = certificate(
        "exact_count_3d",
        "3D exact count despite a loose volume bound",
        &problem,
        &solution,
    );
    reject(cases, &exact, "3D volume alone cannot certify this result", |case| {
        case["dimension"] = json!("optimal_3d");
    });
    reject(cases, &exact, "3D longer bins make a one-bin packing possible", |case| {
        case["problem"]["bins"][0]["depth"] = json!(6);
        for layout in case["solution"]["layouts"].as_array_mut().expect("layout array") {
            layout["depth"] = json!(6);
        }
    });
    cases.push(exact);
}

fn constrained_cases(cases: &mut Vec<Value>) {
    let problem = ConstrainedProblem2D {
        problem: TwoDProblem {
            sheets: vec![Sheet2D {
                name: "trimmed".into(),
                width: 12,
                height: 8,
                cost: 1.0,
                quantity: Some(1),
                kerf: 1,
                edge_kerf_relief: false,
            }],
            demands: [4, 3]
                .into_iter()
                .map(|width| RectDemand2D {
                    name: "reused label".into(),
                    width,
                    height: 6,
                    quantity: 1,
                    can_rotate: false,
                })
                .collect(),
        },
        constraints: vec![SheetConstraints2D {
            trim_top: 1,
            trim_bottom: 1,
            trim_right: 1,
            trim_left: 1,
            defects: vec![Defect2D { x: 6, y: 1, width: 1, height: 6 }],
        }],
    };
    let solution = solve_2d_constrained(problem.clone(), ConstrainedOptions2D::default())
        .expect("constrained sheet fixture should solve");
    assert_eq!(solution.solution.layouts[0].placements.len(), 2);
    assert!(solution.solution.unplaced.is_empty());
    let valid = certificate(
        "constrained_2d",
        "2D trimmed sheet, defect and duplicate labels",
        &problem,
        &solution,
    );
    reject(cases, &valid, "2D constrained defect violates blade clearance", |case| {
        case["problem"]["constraints"][0]["defects"][0]["x"] = json!(5);
    });
    reject(cases, &valid, "2D constrained part enters top trim", |case| {
        case["problem"]["constraints"][0]["trim_top"] = json!(2);
    });
    reject(cases, &valid, "2D constrained swaps equal labels across source indices", |case| {
        case["solution"]["demand_indices"][0].as_array_mut().expect("indices").swap(0, 1);
    });
    cases.push(valid);

    let problem = ConstrainedProblem3D {
        problem: ThreeDProblem {
            bins: vec![Bin3D {
                name: "payload restricted".into(),
                width: 7,
                height: 3,
                depth: 3,
                cost: 1.0,
                quantity: Some(1),
            }],
            demands: [1, 2]
                .into_iter()
                .map(|quantity| BoxDemand3D {
                    name: "same shell".into(),
                    width: 2,
                    height: 3,
                    depth: 3,
                    quantity,
                    allowed_rotations: RotationMask3D::XYZ,
                })
                .collect(),
        },
        item_weights: vec![4, 6],
        bin_max_weights: vec![Some(10)],
    };
    let solution = solve_3d_constrained(problem.clone(), ConstrainedOptions3D::default())
        .expect("constrained bin fixture should solve");
    assert_eq!(solution.bin_weights, [10]);
    assert_eq!(solution.solution.unplaced.len(), 1);
    let valid = certificate(
        "constrained_3d",
        "3D indexed payload with duplicate labels",
        &problem,
        &solution,
    );
    reject(cases, &valid, "3D constrained actual payload exceeds cap", |case| {
        case["problem"]["bin_max_weights"][0] = json!(9);
    });
    reject(cases, &valid, "3D constrained forged payload total", |case| {
        case["solution"]["bin_weights"][0] = json!(9);
    });
    cases.push(valid);
}

fn staged_cases(cases: &mut Vec<Value>) {
    let mut problem = StagedProblem2D {
        packing: ConstrainedProblem2D {
            problem: TwoDProblem {
                sheets: vec![Sheet2D {
                    name: "board".into(),
                    width: 13,
                    height: 6,
                    cost: 1.0,
                    quantity: Some(1),
                    kerf: 1,
                    edge_kerf_relief: false,
                }],
                demands: vec![
                    RectDemand2D {
                        name: "strip".into(),
                        width: 5,
                        height: 4,
                        quantity: 1,
                        can_rotate: false,
                    };
                    2
                ],
            },
            constraints: vec![SheetConstraints2D {
                trim_top: 1,
                trim_bottom: 1,
                trim_right: 1,
                trim_left: 1,
                ..SheetConstraints2D::default()
            }],
        },
        rules: StagedRules2D {
            max_stages: Some(1),
            cut_type: StagedCutType2D::Exact,
            maximum_number_1_cuts: Some(1),
            minimum_distance_1_cuts: 5,
            ..StagedRules2D::default()
        },
        groups: vec![Some(7), Some(7)],
    };
    let solution = solve_2d_staged(problem.clone(), StagedOptions2D::default())
        .expect("staged cut with trims and kerf should solve");
    assert_eq!(solution.trees[0].nodes.len(), 3);
    assert_eq!(solution.production_order.len(), 2);
    assert_eq!(solution.solution.total_kerf_area, 4);
    let valid = certificate(
        "staged_2d",
        "staged exact guillotine cut with trims and kerf",
        &problem,
        &solution,
    );
    reject(cases, &valid, "staged wrong reconstructed child bounds", |case| {
        case["solution"]["trees"][0]["nodes"][1]["region"]["x"] = json!(2);
    });
    reject(cases, &valid, "staged kerf area altered", |case| {
        case["solution"]["solution"]["total_kerf_area"] = json!(0);
    });
    reject(cases, &valid, "staged omitted production entry", |case| {
        case["solution"]["production_order"].as_array_mut().expect("production list").truncate(1);
    });
    reject(cases, &valid, "staged productive strip too narrow", |case| {
        case["problem"]["rules"]["minimum_distance_1_cuts"] = json!(6);
    });
    reject(cases, &valid, "staged cutting count exceeded", |case| {
        case["problem"]["rules"]["maximum_number_1_cuts"] = json!(0);
    });
    reject(cases, &valid, "staged finishing priority inverted", |case| {
        let node_indices: Vec<_> = case["solution"]["production_order"]
            .as_array()
            .expect("production order")
            .iter()
            .map(|p| usize::try_from(p["node_index"].as_u64().expect("number")).expect("index"))
            .collect();
        case["solution"]["trees"][0]["nodes"][node_indices[0]]["action"]["demand_index"] = json!(1);
        case["solution"]["trees"][0]["nodes"][node_indices[1]]["action"]["demand_index"] = json!(0);
        case["solution"]["demand_indices"][0] = json!([1, 0]);
    });
    reject(cases, &valid, "staged reused child index", |case| {
        let children = &mut case["solution"]["trees"][0]["nodes"][0]["action"]["children"];
        children[1] = children[0].clone();
        case["rejection"] = json!("cut tree reuses a node");
    });
    cases.push(valid);

    let stock = &mut problem.packing.problem.sheets[0];
    stock.width = 10;
    stock.height = 10;
    stock.kerf = 0;
    problem.packing.problem.demands.truncate(1);
    problem.packing.problem.demands[0].quantity = 2;
    problem.groups.clear();
    problem.packing.constraints = vec![SheetConstraints2D {
        defects: vec![Defect2D { x: 4, y: 8, width: 2, height: 1 }],
        ..SheetConstraints2D::default()
    }];
    problem.rules = StagedRules2D {
        max_stages: Some(2),
        cut_type: StagedCutType2D::Exact,
        cut_through_defects: true,
        ..StagedRules2D::default()
    };
    let options = StagedOptions2D { max_states: 0, ..StagedOptions2D::default() };
    let solution = solve_2d_staged(problem.clone(), options).expect("allowed defect crossing");
    assert!(solution.solution.unplaced.is_empty());
    let valid = certificate(
        "staged_2d",
        "staged explicitly allowed zero-width blade crossing",
        &problem,
        &solution,
    );
    reject(cases, &valid, "staged zero-width blade crosses protected defect", |case| {
        case["problem"]["rules"]["cut_through_defects"] = json!(false);
    });
    cases.push(valid);
}

fn loading_cases(cases: &mut Vec<Value>) {
    let mut problem = LoadingProblem3D {
        packing: ConstrainedProblem3D {
            problem: ThreeDProblem {
                bins: vec![Bin3D {
                    name: "loading bay".into(),
                    width: 5,
                    height: 10,
                    depth: 5,
                    cost: 1.0,
                    quantity: Some(1),
                }],
                demands: vec![BoxDemand3D {
                    name: "nested crate".into(),
                    width: 5,
                    height: 6,
                    depth: 5,
                    quantity: 2,
                    allowed_rotations: RotationMask3D::XYZ,
                }],
            },
            item_weights: vec![3],
            bin_max_weights: vec![Some(6)],
        },
        item_rules: vec![StackItemRules3D {
            nesting_height: 2,
            maximum_stackability: Some(2),
            maximum_weight_above: Some(3),
            ..StackItemRules3D::default()
        }],
        bin_rules: vec![LoadingBinRules3D {
            maximum_stack_density: Some(WeightDensity3D { numerator: 6, denominator: 25 }),
            axle_limits: Some(AxleLimits3D {
                axis: FloorAxis3D::Z,
                front_position: 0,
                rear_position: 4,
                front_maximum: 5,
                rear_maximum: 5,
                front_tare: 0,
                rear_tare: 0,
            }),
            defects: Vec::new(),
        }],
        unloading: UnloadingConstraint3D::None,
    };
    let solution = solve_loading_3d(problem.clone(), LoadingOptions3D::default())
        .expect("nested cargo with fractional reactions should solve");
    assert!(solution.unplaced.is_empty());
    assert_eq!(solution.layouts[0].stacks[0].items[1].y, 4);
    assert_eq!(solution.layouts[0].axle_loads, Some(AxleLoads3D { front: 3, rear: 4 }));
    let valid = certificate(
        "loading_3d",
        "loading nested cargo, exact density and axle reactions",
        &problem,
        &solution,
    );
    reject(cases, &valid, "loading forged nesting height", |case| {
        case["solution"]["layouts"][0]["stacks"][0]["items"][1]["y"] = json!(3);
    });
    reject(cases, &valid, "loading front reaction rounded down", |case| {
        case["solution"]["layouts"][0]["axle_loads"]["front"] = json!(2);
    });
    reject(cases, &valid, "loading maximum footprint density exceeded", |case| {
        case["problem"]["bin_rules"][0]["maximum_stack_density"]["numerator"] = json!(5);
    });
    reject(cases, &valid, "loading maximum weight above exceeded", |case| {
        case["problem"]["item_rules"][0]["maximum_weight_above"] = json!(2);
    });
    reject(cases, &valid, "loading column crosses a floor defect", |case| {
        case["problem"]["bin_rules"][0]["defects"] =
            json!([{ "x": 2, "z": 2, "width": 1, "depth": 1 }]);
    });
    cases.push(valid);

    let stock = &mut problem.packing.problem.bins[0];
    stock.width = 2;
    stock.height = 1;
    stock.depth = 1;
    problem.packing.problem.demands = vec![
        BoxDemand3D {
            name: "delivery".into(),
            width: 1,
            height: 1,
            depth: 1,
            quantity: 1,
            allowed_rotations: RotationMask3D::XYZ,
        };
        2
    ];
    problem.packing.item_weights.clear();
    problem.packing.bin_max_weights.clear();
    problem.item_rules = vec![
        StackItemRules3D::default(),
        StackItemRules3D { group_id: 1, ..StackItemRules3D::default() },
    ];
    problem.bin_rules.clear();
    problem.unloading = UnloadingConstraint3D::OnlyXMovements;
    let solution = solve_loading_3d(problem.clone(), LoadingOptions3D::default())
        .expect("delivery lanes should solve");
    assert!(solution.unplaced.is_empty());
    let valid =
        certificate("loading_3d", "loading two delivery groups in one lane", &problem, &solution);
    reject(cases, &valid, "loading later delivery group blocks the lane", |case| {
        let stacks = case["solution"]["layouts"][0]["stacks"].as_array_mut().expect("two stacks");
        let x = stacks[0]["x"].clone();
        stacks[0]["x"] = stacks[1]["x"].clone();
        stacks[1]["x"] = x;
    });
    cases.push(valid);
}

fn irregular_cases(cases: &mut Vec<Value>) {
    let circle = |x, y, radius| Shape2D {
        components: vec![Polygon2D {
            exterior: Contour2D::Circle { center: Point2D { x, y }, radius },
            holes: Vec::new(),
        }],
    };
    let mut problem = IrregularProblem {
        bins: vec![IrregularBin {
            name: "round stock".into(),
            shape: circle(5.0, 5.0, 5.0),
            quantity: Some(1),
            cost: 1.0,
            spacing: 0.0,
            defects: Vec::new(),
        }],
        demands: vec![IrregularDemand {
            name: "round detail".into(),
            shape: circle(0.0, 0.0, 5.0),
            quantity: 1,
            allowed_rotations: vec![RotationRange2D { start: 0.0, end: 0.0 }],
            can_mirror: false,
            profit: 1.0,
        }],
    };
    let options = IrregularOptions::default();
    let solution = solve_irregular(problem.clone(), options.clone()).expect("exact circle fits");
    assert!(solution.feasible);
    let input = json!({ "source": problem, "options": options });
    let valid =
        certificate("irregular_circles", "irregular equal circular boundaries", &input, &solution);
    reject(cases, &valid, "irregular circle shifted outside circular stock", |case| {
        case["solution"]["layouts"][0]["placements"][0]["x"] = json!(5.125);
    });
    cases.push(valid);

    problem.bins[0].shape = Shape2D {
        components: vec![Polygon2D {
            exterior: Contour2D::Polygon {
                vertices: vec![
                    Point2D { x: 0.0, y: 0.0 },
                    Point2D { x: 20.0, y: 0.0 },
                    Point2D { x: 20.0, y: 10.0 },
                    Point2D { x: 0.0, y: 10.0 },
                ],
            },
            holes: Vec::new(),
        }],
    };
    problem.bins[0].defects.push(circle(16.0, 6.0, 0.75));
    problem.demands[0].shape = circle(0.25, -0.125, 1.0);
    problem.demands[0].quantity = 2;
    let options = IrregularOptions {
        item_spacing: 0.5,
        defect_spacing: 0.25,
        bin_spacing: 0.125,
        ..IrregularOptions::default()
    };
    let solution = solve_irregular(problem.clone(), options.clone())
        .expect("off-origin circles and defect should solve");
    assert!(solution.feasible);
    let input = json!({ "source": problem, "options": options });
    let valid = certificate(
        "irregular_circles",
        "irregular signed centers, defect and spacing",
        &input,
        &solution,
    );
    reject(cases, &valid, "irregular overlapping discs", |case| {
        let placements = &mut case["solution"]["layouts"][0]["placements"];
        placements[1] = placements[0].clone();
    });
    reject(cases, &valid, "irregular output weakens source spacing", |case| {
        case["solution"]["options"]["item_spacing"] = json!(0.0);
    });
    reject(cases, &valid, "irregular circle intersects protected defect", |case| {
        let x = solution.layouts[0].placements[0].x + 0.25;
        let y = solution.layouts[0].placements[0].y - 0.125;
        case["problem"]["source"]["bins"][0]["defects"][0]["components"][0]["exterior"]["center"] =
            json!({ "x": x, "y": y });
    });
    cases.push(valid);

    problem.bins[0].defects.clear();
    problem.demands[0].shape = Shape2D {
        components: vec![Polygon2D {
            exterior: Contour2D::Polygon {
                vertices: vec![
                    Point2D { x: 0.0, y: 0.0 },
                    Point2D { x: 2.0, y: 0.0 },
                    Point2D { x: 0.0, y: 1.0 },
                ],
            },
            holes: Vec::new(),
        }],
    };
    let solution =
        solve_irregular(problem.clone(), options.clone()).expect("polygonal nesting should solve");
    assert!(solution.feasible);
    let input = json!({ "source": problem, "options": options });
    let valid = certificate(
        "irregular_polygons",
        "irregular triangle hulls have a separating projection",
        &input,
        &solution,
    );
    reject(cases, &valid, "irregular transformed polygons have no separating axis", |case| {
        let placements = &mut case["solution"]["layouts"][0]["placements"];
        placements[1] = placements[0].clone();
    });
    cases.push(valid);

    let point = |x, y| Point2D { x, y };
    let start = point(-1.5, -1.0);
    problem.demands[0].quantity = 1;
    problem.demands[0].shape.components[0].exterior = Contour2D::Curve {
        start,
        segments: vec![
            CurveSegment2D::Line { end: point(1.5, -1.0) },
            CurveSegment2D::Arc { end: point(1.5, 1.0), center: point(1.5, 0.0), clockwise: false },
            CurveSegment2D::Line { end: point(-1.5, 1.0) },
            CurveSegment2D::Arc { end: start, center: point(-1.5, 0.0), clockwise: false },
        ],
    };
    let solution = solve_irregular(problem.clone(), options.clone()).expect("curved capsule");
    assert!(solution.feasible);
    let input = json!({ "source": problem, "options": options });
    let valid = certificate("irregular_envelopes", "curved capsule envelope", &input, &solution);
    reject(cases, &valid, "curved capsule shifted through stock boundary", |case| {
        case["solution"]["layouts"][0]["placements"][0]["y"] = json!(0.5);
    });
    reject(cases, &valid, "curved contour endpoints disagree about radius", |case| {
        case["problem"]["source"]["demands"][0]["shape"]["components"][0]["exterior"]["segments"]
            [1]["end"]["y"] = json!(2.0);
        case["rejection"] = json!("arc endpoints need the same exact positive radius");
    });
    cases.push(valid);
}

fn polygon_material_cases(cases: &mut Vec<Value>) {
    let outline = |points: &[(f64, f64)]| Contour2D::Polygon {
        vertices: points.iter().map(|&(x, y)| Point2D { x, y }).collect(),
    };
    let shape = |points: &[(f64, f64)]| Shape2D {
        components: vec![Polygon2D { exterior: outline(points), holes: Vec::new() }],
    };
    let rectangle = |w, h| shape(&[(0.0, 0.0), (w, 0.0), (w, h), (0.0, h)]);
    let demand = |name: &str, shape| IrregularDemand {
        name: name.into(),
        shape,
        quantity: 1,
        allowed_rotations: vec![RotationRange2D { start: 0.0, end: 0.0 }],
        can_mirror: false,
        profit: 1.0,
    };
    let mut frame = rectangle(4.0, 4.0);
    frame.components[0].holes.push(outline(&[(1.0, 1.0), (1.0, 3.0), (3.0, 3.0), (3.0, 1.0)]));
    let mut problem = IrregularProblem {
        bins: vec![IrregularBin {
            name: "stock".into(),
            shape: rectangle(4.0, 4.0),
            cost: 1.0,
            quantity: Some(1),
            defects: Vec::new(),
            spacing: 0.0,
        }],
        demands: vec![demand("frame", frame), demand("insert", rectangle(2.0, 2.0))],
    };
    let options = IrregularOptions::default();
    let solution = solve_irregular(problem.clone(), options.clone()).expect("part fits in hole");
    assert!(solution.feasible);
    let insert = solution.layouts[0]
        .placements
        .iter()
        .position(|p| p.demand_index == 1)
        .expect("insert is placed");
    let input = json!({ "source": problem, "options": options });
    let valid = certificate(
        "irregular_orthogonal",
        "orthogonal insert occupies a material hole",
        &input,
        &solution,
    );
    reject(cases, &valid, "orthogonal insert overlaps the frame", |case| {
        case["solution"]["layouts"][0]["placements"][insert]["x"] = json!(0.75);
    });
    cases.push(valid);

    problem.bins[0].shape = rectangle(2.0, 3.0);
    problem.demands = vec![
        demand(
            "lower L",
            shape(&[(0.0, 0.0), (2.0, 0.0), (2.0, 1.0), (1.0, 1.0), (1.0, 2.0), (0.0, 2.0)]),
        ),
        demand(
            "upper L",
            shape(&[(1.0, 0.0), (2.0, 0.0), (2.0, 2.0), (0.0, 2.0), (0.0, 1.0), (1.0, 1.0)]),
        ),
    ];
    let solution =
        solve_irregular(problem.clone(), options.clone()).expect("interlocking L shapes");
    assert!(solution.feasible);
    assert_eq!(solution.layouts.len(), 1);
    let input = json!({ "source": problem, "options": options });
    cases.push(certificate(
        "irregular_orthogonal",
        "concave L shapes interlock without material overlap",
        &input,
        &solution,
    ));

    problem.bins[0].shape = rectangle(4.0, 4.0);
    problem.demands = vec![
        demand(
            "left",
            shape(&[(0.0, 0.0), (2.0, 0.0), (3.0, 1.0), (1.0, 3.0), (2.0, 4.0), (0.0, 4.0)]),
        ),
        demand(
            "right",
            shape(&[(2.0, 0.0), (4.0, 0.0), (4.0, 4.0), (2.0, 4.0), (1.0, 3.0), (3.0, 1.0)]),
        ),
    ];
    let solution =
        solve_irregular(problem.clone(), options.clone()).expect("complementary sloped outlines");
    assert!(solution.feasible);
    let right = solution.layouts[0]
        .placements
        .iter()
        .position(|p| p.demand_index == 1)
        .expect("right part");
    let input = json!({ "source": problem, "options": options });
    let valid = certificate(
        "irregular_sloped",
        "concave polygons share sloped boundaries",
        &input,
        &solution,
    );
    reject(cases, &valid, "sloped polygons have positive material overlap", |case| {
        case["solution"]["layouts"][0]["placements"][right]["x"] = json!(-0.25);
    });
    cases.push(valid);

    // A sloped seam must survive the same JSON handoff used by callers.
    let options = IrregularOptions { objective: IrregularObjective::OpenDimensionX, ..options };
    let joined = solve_irregular_strip(problem.clone(), options.clone()).expect("strip fronts");
    assert_eq!(joined.algorithm, "native_irregular_strip");
    let input = json!({"source":problem,"options":options});
    let valid = certificate("irregular_sloped", "two strip fronts interlock", &input, &joined);
    reject(cases, &valid, "sloped strip crosses seam", |case| {
        let x = joined.layouts[0].placements[0].x;
        case["solution"]["layouts"][0]["placements"][0]["x"] = json!(x + 0.25);
    });
    reject(cases, &valid, "unsupported polygon rotation", |case| {
        let row = joined.layouts[0].placements[0].demand_index;
        case["problem"]["source"]["demands"][row]["allowed_rotations"][0]["end"] = json!(45);
        case["solution"]["layouts"][0]["placements"][0]["rotation_degrees"] = json!(45);
        case["rejection"] = json!(
            "this checker supports only multiples of 90 degrees for points other than the origin"
        );
    });
    cases.push(valid);

    // Holdout order 04. Two translations 154 mm apart in binary became
    // 153.999999999999994 mm apart as shortest JSON decimals. Check the
    // actual serialized layout at full clearance, with no epsilon.
    problem.bins[0].shape = rectangle(2440., 226.);
    let ribs = |name, vertices| IrregularDemand { quantity: 3, ..demand(name, shape(vertices)) };
    problem.demands = vec![
        ribs("rib", &[(0., 26.), (153., 0.), (153., 33.), (35., 131.), (0., 105.)]),
        ribs(
            "seat",
            &[
                (0., 0.),
                (118., 0.),
                (118., 26.),
                (153., 26.),
                (153., 131.),
                (127., 131.),
                (0., 35.),
            ],
        ),
        ribs("support", &[(0., 0.), (26., 0.), (61., 105.), (35., 131.), (0., 26.)]),
        IrregularDemand {
            quantity: 2,
            allowed_rotations: vec![
                RotationRange2D { start: 0., end: 0. },
                RotationRange2D { start: 180., end: 180. },
            ],
            ..demand("rail", shape(&[(0., 0.), (153., 0.), (118., 26.), (26., 26.)]))
        },
    ];
    let options = IrregularOptions { item_spacing: 1., ..options };
    let result = solve_irregular_strip(problem.clone(), options.clone()).expect("compact ribs");
    assert_eq!(result.algorithm, "native_irregular_strip");
    validate_irregular(&problem, &result).expect("strict validation");
    let input = json!({"source": problem, "options": options});
    let valid = certificate("irregular_sloped_cleared", "decimal rib contacts", &input, &result);
    reject(cases, &valid, "rib spacing increased after packing", |case| {
        case["problem"]["options"]["item_spacing"] = json!(2);
        case["solution"]["options"]["item_spacing"] = json!(2);
    });
    cases.push(valid);
}

fn bar_problem(length: u32, piece: u32, quantity: usize) -> OneDProblem {
    OneDProblem {
        stock: vec![Stock1D {
            name: "bar".into(),
            length,
            kerf: 0,
            trim: 0,
            cost: 2.0,
            available: Some(1),
        }],
        demands: vec![CutDemand1D { name: "rail".into(), length: piece, quantity }],
    }
}

fn sheet_problem(stock: (u32, u32), piece: (u32, u32), quantity: usize) -> TwoDProblem {
    TwoDProblem {
        sheets: vec![Sheet2D {
            name: "sheet".into(),
            width: stock.0,
            height: stock.1,
            cost: 2.0,
            quantity: Some(1),
            kerf: 0,
            edge_kerf_relief: false,
        }],
        demands: vec![RectDemand2D {
            name: "panel".into(),
            width: piece.0,
            height: piece.1,
            quantity,
            can_rotate: false,
        }],
    }
}

fn box_problem(stock: (u32, u32, u32), piece: (u32, u32, u32), quantity: usize) -> ThreeDProblem {
    ThreeDProblem {
        bins: vec![Bin3D {
            name: "bin".into(),
            width: stock.0,
            height: stock.1,
            depth: stock.2,
            cost: 2.0,
            quantity: Some(1),
        }],
        demands: vec![BoxDemand3D {
            name: "crate".into(),
            width: piece.0,
            height: piece.1,
            depth: piece.2,
            quantity,
            allowed_rotations: RotationMask3D::XYZ,
        }],
    }
}

fn accounting_and_specialized_cases(cases: &mut Vec<Value>) {
    let mut bars = bar_problem(12, 4, 2);
    bars.stock[0].kerf = 1;
    bars.stock[0].trim = 2;
    let result = solve_1d(bars.clone(), OneDOptions::default()).expect("trimmed rail packing");
    assert!(result.unplaced.is_empty());
    let valid = certificate("accounting_1d", "1D trimmed bar with kerf", &bars, &result);
    reject(cases, &valid, "1D accounting understates total waste", |case| {
        case["solution"]["total_waste"] = json!(0);
    });
    reject(cases, &valid, "1D accounting understates total cost", |case| {
        case["solution"]["total_cost"] = json!(1);
    });
    cases.push(valid);

    // Adding these prices in layout order gives a different last digit.
    let mut priced = bar_problem(21, 12, 2);
    priced.stock[0].available = Some(2);
    priced.stock[0].cost = 0.1;
    priced.stock.push(Stock1D {
        name: "short".into(),
        length: 20,
        kerf: 1,
        trim: 0,
        cost: 1.0,
        available: None,
    });
    priced.demands.push(CutDemand1D { name: "brace".into(), length: 7, quantity: 3 });
    let result = solve_1d_min_cost(priced.clone(), OneDOptions::default()).expect("mixed prices");
    assert_eq!((result.exact, result.total_waste, result.total_cost), (true, 16, 1.2));
    let valid = certificate("accounting_1d", "1D mixed fractional prices", &priced, &result);
    reject(cases, &valid, "1D accounting moves the last digit of the cost", |case| {
        case["solution"]["total_cost"] = json!(1.2_f64.next_up());
    });
    cases.push(valid);

    let mut sheets = sheet_problem((48, 10), (24, 10), 2);
    sheets.sheets[0].kerf = 1;
    sheets.sheets[0].edge_kerf_relief = true;
    let options = TwoDOptions { seed: Some(0), ..TwoDOptions::default() };
    let ordinary = solve_2d(sheets.clone(), options.clone()).expect("stock with edge relief");
    assert_eq!(ordinary.layouts[0].placements.len(), 2);
    let valid = certificate("accounting_2d", "2D edge relief accounting", &sheets, &ordinary);
    reject(cases, &valid, "2D accounting forges used area", |case| {
        case["solution"]["layouts"][0]["used_area"] = json!(0);
    });
    cases.push(valid);

    // One sheet type charges price times count: 1.0 here, not ten rounded sums.
    let mut repeated = sheet_problem((4, 4), (4, 4), 10);
    repeated.sheets[0].quantity = None;
    repeated.sheets[0].cost = 0.1;
    // Several types add sorted prices. Layout order would give 1.2000000000000002.
    let mut mixed = sheet_problem((10, 10), (10, 10), 1);
    mixed.sheets[0].cost = 1.0;
    mixed.sheets.push(Sheet2D {
        name: "offcut".into(),
        width: 4,
        height: 4,
        cost: 0.1,
        quantity: None,
        kerf: 0,
        edge_kerf_relief: false,
    });
    mixed.demands.push(RectDemand2D {
        name: "tile".into(),
        width: 4,
        height: 4,
        quantity: 2,
        can_rotate: false,
    });
    for (label, problem, total) in [("repeated", repeated, 1.0), ("mixed", mixed, 1.2)] {
        let packed = solve_2d(problem.clone(), TwoDOptions::default()).expect(label);
        assert!(packed.unplaced.is_empty());
        assert_eq!(packed.total_cost, total);
        let ordered: f64 = packed.layouts.iter().map(|layout| layout.cost).sum();
        assert_ne!(ordered, total, "{label} must distinguish the two sums");
        let valid =
            certificate("accounting_2d", format!("2D {label} sheet prices"), &problem, &packed);
        reject(cases, &valid, &format!("2D {label} prices added in layout order"), |case| {
            case["solution"]["total_cost"] = json!(ordered);
        });
        cases.push(valid);
    }

    sheets = sheet_problem((6, 6), (4, 2), 3);
    sheets.demands[0].can_rotate = true;
    let adaptive =
        solve_2d_adaptive(sheets.clone(), AdaptiveOptions2D::default()).expect("adaptive packing");
    assert_eq!(adaptive.lower_bound, lower_bound_2d(&sheets).expect("adaptive source bound"));
    for (label, result) in [
        ("demand aware", solve_2d_demand_aware(sheets.clone(), options.clone())),
        ("mixed rotations", solve_2d_mixed_rotations(sheets.clone(), options.clone())),
        ("recombined", solve_2d_recombined(sheets.clone(), options)),
        ("adaptive", Ok(adaptive.solution)),
    ] {
        let result = result.expect(label);
        assert!(result.unplaced.is_empty(), "{label}");
        let valid = certificate("2d", format!("2D {label} packing"), &sheets, &result);
        reject(cases, &valid, &format!("2D {label} part outside stock"), |case| {
            case["solution"]["layouts"][0]["placements"][0]["x"] = json!(6);
        });
        cases.push(valid);
        cases.push(certificate(
            "accounting_2d",
            format!("2D {label} accounting"),
            &sheets,
            &result,
        ));
    }

    let boxes = box_problem((6, 4, 4), (3, 4, 3), 2);
    let options = ThreeDOptions { seed: Some(0), ..ThreeDOptions::default() };
    let ordinary = solve_3d(boxes.clone(), options.clone()).expect("ordinary box packing");
    assert!(ordinary.unplaced.is_empty());
    cases.push(certificate("accounting_3d", "3D ordinary accounting", &boxes, &ordinary));
    let repaired = solve_3d_repaired(boxes.clone(), options).expect("repaired box packing");
    assert!(repaired.unplaced.is_empty());
    let valid = certificate("3d", "3D repaired packing", &boxes, &repaired);
    reject(cases, &valid, "3D repaired packing with obstructed coordinates", |case| {
        let placements = &mut case["solution"]["layouts"][0]["placements"];
        placements[1] = placements[0].clone();
    });
    cases.push(valid);
    let valid = certificate("accounting_3d", "3D repaired accounting", &boxes, &repaired);
    reject(cases, &valid, "3D accounting forges layout waste volume", |case| {
        case["solution"]["layouts"][0]["waste_volume"] = json!(0);
    });
    cases.push(valid);
}

fn bound_cases(cases: &mut Vec<Value>) {
    // Full-height strips isolate each improvement over the old scale set.
    // FS k=4 gives (7 + 4×14)/28. At threshold 5 the two eights
    // each cost the full width, giving (5 + 2×12)/12. With kerf 1,
    // the two fives require 12 padded units in a width of 11.
    for (label, width, kerf, first, rest, quantity, expected) in [
        ("FS", 7, 0, 2, 3, 4, 3),
        ("demand breakpoint", 12, 0, 5, 8, 2, 3),
        ("kerf padding", 10, 1, 5, 5, 1, 2),
    ] {
        let mut order = sheet_problem((width, 4), (first, 4), 1);
        order.sheets[0].kerf = kerf;
        order.sheets[0].quantity = None;
        order.demands.push(RectDemand2D {
            name: "strip".into(),
            width: rest,
            quantity,
            ..order.demands[0].clone()
        });
        let bound = lower_bound_2d(&order).expect("strip order");
        assert_eq!(bound, expected);
        let valid = certificate("lower_bound_2d", format!("2D {label}"), &order, &bound);
        reject(cases, &valid, &format!("2D {label} omitted"), |case| {
            case["solution"] = json!(bound - 1);
        });
        reject(cases, &valid, &format!("2D {label} inflated"), |case| {
            case["solution"] = json!(bound + 1);
        });
        cases.push(valid);
    }

    // Check the public bound independently at each arithmetic width. Full
    // sheets keep the expected count exact without expanding any copies.
    for (side, copies) in [(1, u32::MAX / 36), (1, u32::MAX), (1 << 30, u32::MAX)] {
        let mut order = sheet_problem((side, side), (side, side), copies as usize);
        order.sheets[0].quantity = None;
        let bound = lower_bound_2d(&order).expect("full sheets");
        assert_eq!(bound, copies as usize);
        cases.push(certificate(
            "lower_bound_2d",
            format!("2D full sheets, side {side}, copies {copies}"),
            &order,
            &bound,
        ));
    }

    let mut sheets = sheet_problem((10, 6), (6, 4), 2);
    for (name, width, height) in [("upright", 4, 6), ("short", 4, 3)] {
        sheets.demands.push(RectDemand2D {
            name: name.into(),
            width,
            height,
            ..sheets.demands[0].clone()
        });
    }
    let load = sheets
        .demands
        .iter()
        .map(|d| u64::from(d.width) * u64::from(d.height) * d.quantity as u64)
        .sum::<u64>();
    let area_bound = load.div_ceil(60);
    let geometric = lower_bound_2d(&sheets).expect("single-stock geometric bound");
    assert_eq!(area_bound, 2);
    assert_eq!(geometric, 3);
    let valid = certificate("lower_bound_2d", "2D geometric bound beats area", &sheets, &geometric);
    reject(cases, &valid, "2D inflated geometric bound", |case| {
        case["solution"] = json!(geometric + 1);
    });
    cases.push(valid);

    sheets.sheets.push(Sheet2D {
        name: "smaller stock".into(),
        width: 6,
        ..sheets.sheets[0].clone()
    });
    let area = lower_bound_2d(&sheets).expect("multi-stock area bound");
    assert_eq!(area as u64, area_bound);
    let valid = certificate("lower_bound_2d", "2D multi-stock area bound", &sheets, &area);
    reject(cases, &valid, "2D inflated multi-stock bound", |case| {
        case["solution"] = json!(area + 1);
    });
    cases.push(valid);

    let mut boxes = box_problem((5, 5, 5), (3, 3, 3), 2);
    boxes.bins[0].quantity = None;
    let options =
        ThreeDOptions { algorithm: ThreeDAlgorithm::BranchAndBound, ..ThreeDOptions::default() };
    let result = solve_3d(boxes.clone(), options).expect("exact 3D bound fixture");
    assert!(result.exact && result.unplaced.is_empty());
    let bound = result.lower_bound.expect("branch-and-bound lower bound");
    let valid = certificate("lower_bound_3d", "3D exact solver lower bound", &boxes, &bound);
    reject(cases, &valid, "3D inflated geometric bound", |case| {
        case["solution"] = json!(bound + 1.0);
    });
    cases.push(valid);

    // Every projection can reach nine with threes, but a line containing
    // a four reaches only eight. Raw volume and all standard scales give one.
    let mut cubes = box_problem((9, 9, 9), (4, 4, 4), 7);
    cubes.bins[0].quantity = None;
    cubes.demands.push(BoxDemand3D {
        name: "small".into(),
        width: 3,
        height: 3,
        depth: 3,
        quantity: 4,
        allowed_rotations: RotationMask3D::XYZ,
    });
    let search = solve_3d(
        cubes.clone(),
        ThreeDOptions { algorithm: ThreeDAlgorithm::BranchAndBound, ..Default::default() },
    )
    .expect("conditional search");
    assert!(search.exact && search.bin_count == 2);
    cases.push(certificate(
        "lower_bound_3d",
        "conditional floor improvement",
        &cubes,
        &search.lower_bound,
    ));
    let mut slabs = box_problem((5, 6, 8), (3, 2, 4), 19);
    slabs.bins[0].quantity = Some(2);
    slabs.demands[0].allowed_rotations = RotationMask3D::ALL;
    let layout = solve_3d(slabs.clone(), Default::default()).expect("paired slabs");
    assert_eq!(layout.algorithm, "mixed_slabs");
    let mut scaled = cubes.clone();
    for d in &mut scaled.demands {
        d.width = d.width.saturating_mul(101);
        d.height = d.height.saturating_mul(101);
        d.depth = d.depth.saturating_mul(101);
        d.allowed_rotations = RotationMask3D::ALL;
    }
    scaled.bins[0].width = 909;
    scaled.bins[0].height = 909;
    scaled.bins[0].depth = 909;
    for (name, p) in [("4 and 3 cubes", cubes), ("mixed slabs", slabs), ("rounded axes", scaled)] {
        let s = solve_3d(p.clone(), Default::default()).expect("single stock");
        cases.push(certificate("3d", name, &p, &s));
        let bound = s.lower_bound.expect("conditional or volume bound");
        let valid = certificate("conditional_3d", name, &p, &bound);
        reject(cases, &valid, "overstated conditional bound", |case| {
            case["solution"] = json!(bound + 1.0);
        });
        cases.push(valid);
    }
}

fn hybrid_bound_cases(cases: &mut Vec<Value>) {
    // Volume, conditional scales and the nine equal-k triples all give one.
    // Independent axis choices certify two even with free rotations.
    let mut problem = box_problem((12, 16, 20), (10, 15, 13), 1);
    problem.bins[0].quantity = Some(2);
    problem.demands[0].allowed_rotations = RotationMask3D::ALL;
    for (width, height, depth) in [(12, 2, 13), (1, 4, 20), (3, 6, 9), (2, 16, 15), (1, 16, 13)] {
        problem.demands.push(BoxDemand3D {
            name: format!("box {width}x{height}x{depth}"),
            width,
            height,
            depth,
            quantity: 1,
            allowed_rotations: RotationMask3D::ALL,
        });
    }
    let solution = solve_3d(problem.clone(), Default::default()).expect("mixed-axis bound");
    assert!(solution.exact && solution.bin_count == 2 && solution.unplaced.is_empty());
    assert_eq!(solution.lower_bound, Some(2.0));
    cases.push(certificate("3d", "mixed-axis layout", &problem, &solution));
    cases.push(certificate("conditional_3d", "earlier volume and conditional bound", &problem, &1));
    let valid = certificate("hybrid_3d", "mixed-axis bound", &problem, &solution.lower_bound);
    reject(cases, &valid, "inflated mixed-axis bound", |case| {
        case["solution"] = json!(3.0);
    });
    reject(cases, &valid, "empty rotation set", |case| {
        case["problem"]["demands"][0]["allowed_rotations"] = json!(0);
    });
    cases.push(valid);
    cases.push(certificate("hybrid_3d", "partially evaluated table", &problem, &1));

    // Rounding at exact division points would double-charge two half-bin boxes.
    let halves = box_problem((10, 10, 10), (5, 10, 10), 2);
    let fitting = certificate("hybrid_3d", "exact half lengths", &halves, &1);
    reject(cases, &fitting, "overcharged exact half lengths", |case| {
        case["solution"] = json!(2);
    });
    cases.push(fitting);
}

fn joint_bound_cases(cases: &mut Vec<Value>) {
    let mut p = box_problem((8, 9, 10), (4, 5, 4), 1);
    p.bins[0].quantity = Some(2);
    p.demands[0].allowed_rotations = RotationMask3D::ALL;
    for (width, height, depth) in [(6, 7, 3), (6, 9, 6)] {
        p.demands.push(BoxDemand3D {
            name: format!("box {width}x{height}x{depth}"),
            width,
            height,
            depth,
            quantity: 1,
            allowed_rotations: RotationMask3D::ALL,
        });
    }
    let s = solve_3d(p.clone(), Default::default()).expect("joint rotation bound");
    assert!(s.exact && s.bin_count == 2 && s.unplaced.is_empty());
    assert_eq!(s.lower_bound, Some(2.0));
    cases.push(certificate("3d", "two-bin physical layout", &p, &s));
    let single = certificate("hybrid_3d", "individual scale maximum", &p, &1);
    reject(cases, &single, "no single triple proves two", |case| {
        case["solution"] = json!(2);
    });
    cases.push(single);

    // Independent witness. The first four average exactly one bin. The
    // repeated fifth raises the minimum across rotations to 91/90 bins.
    let witness = json!({
        "lower_bound": s.lower_bound,
        "triples": [[1,1,3], [1,2,1], [2,1,1], [1,2,3], [2,1,1]],
    });
    let valid = certificate("joint_3d", "shared rotation", &p, &witness);
    reject(cases, &valid, "missing final charge", |case| {
        case["solution"]["triples"].as_array_mut().expect("array").truncate(4);
    });
    reject(cases, &valid, "envelope used as a scale", |case| {
        case["solution"]["triples"][0][0] = json!(9);
    });
    reject(cases, &valid, "inflated joint count", |case| {
        case["solution"]["lower_bound"] = json!(3);
    });
    reject(cases, &valid, "no measurements", |case| {
        case["solution"]["triples"] = json!([]);
    });
    cases.push(valid);
}

fn physical_sheet(problem: TwoDProblem) -> ConstrainedProblem2D {
    ConstrainedProblem2D { problem, constraints: Vec::new() }
}

fn physical_box(problem: ThreeDProblem) -> ConstrainedProblem3D {
    ConstrainedProblem3D { problem, item_weights: Vec::new(), bin_max_weights: Vec::new() }
}

fn optimization_problem<P>(packing: P) -> OptimizationProblem<P> {
    OptimizationProblem { packing, profits: Vec::new(), minimum_quantities: Vec::new() }
}

fn optimization_case(
    tag: &str,
    label: impl Into<String>,
    problem: &impl Serialize,
    options: &OptimizationOptions,
    solution: &impl Serialize,
) -> Value {
    let input = json!({ "problem": problem, "options": options });
    certificate(tag, label, &input, solution)
}

fn exact_pair(cases: &mut Vec<Value>, good: Value, worse: Value, exact_tag: &str) {
    // Both outputs must pass report and geometry checks before Lean searches for a better plan.
    for (mut case, accepted) in [(good, true), (worse, false)] {
        cases.push(case.clone());
        case["label"] = json!(format!("{exact_tag}: {}", case["label"].as_str().expect("label")));
        case["dimension"] = json!(exact_tag);
        case["accepted"] = json!(accepted);
        cases.push(case);
    }
}

fn exact_knapsack_cases(cases: &mut Vec<Value>) {
    let mut bars = bar_problem(2, 2, 1);
    bars.demands.push(CutDemand1D { name: "valuable rail".into(), ..bars.demands[0].clone() });
    let mut sheets = sheet_problem((2, 2), (2, 2), 1);
    sheets
        .demands
        .push(RectDemand2D { name: "valuable panel".into(), ..sheets.demands[0].clone() });
    let mut boxes = box_problem((2, 2, 2), (2, 2, 2), 1);
    boxes.demands.push(BoxDemand3D { name: "valuable crate".into(), ..boxes.demands[0].clone() });

    let options = OptimizationOptions {
        objective: PackingObjective::Knapsack,
        ..OptimizationOptions::default()
    };
    for (good, mut worse, exact_tag) in [
        knapsack_pair(bars, solve_1d_optimized, &options, "optimized_1d", "exact_knapsack_1d"),
        knapsack_pair(
            physical_sheet(sheets),
            solve_2d_optimized,
            &options,
            "optimized_2d",
            "exact_knapsack_2d",
        ),
        knapsack_pair(
            physical_box(boxes),
            solve_3d_optimized,
            &options,
            "optimized_3d",
            "exact_knapsack_3d",
        ),
    ] {
        worse["problem"] = good["problem"].clone();
        worse["solution"]["report"]["total_profit"] = json!(2);
        worse["solution"]["report"]["primary_value"] = json!(2);
        reject(cases, &good, &format!("{exact_tag}: forged profit"), |case| {
            case["solution"]["report"]["total_profit"] = json!(9);
        });
        reject(cases, &good, &format!("{exact_tag}: forged quantities"), |case| {
            case["solution"]["report"]["selected_quantities"] = json!([1, 1]);
        });
        reject(cases, &good, &format!("{exact_tag}: forged optimality flag"), |case| {
            case["solution"]["report"]["primary_optimal"] = json!(true);
        });
        exact_pair(cases, good, worse, exact_tag);
    }

    // Competitor stock slot sums exceeding 2^53 scaled dyadic units (2^37 + 2^-16)
    // can round in Rust binary64 and must be rejected by exact knapsack certification.
    let boundary_bars = OneDProblem {
        stock: vec![
            Stock1D {
                name: "max_exact".into(),
                length: 5,
                kerf: 0,
                trim: 0,
                cost: (1u64 << 37) as f64,
                available: Some(1),
            },
            Stock1D {
                name: "free_wide".into(),
                length: 2,
                kerf: 0,
                trim: 0,
                cost: 0.0,
                available: Some(1),
            },
            Stock1D {
                name: "tiny_exact".into(),
                length: 1,
                kerf: 0,
                trim: 0,
                cost: 1.0 / 65_536.0,
                available: Some(1),
            },
        ],
        demands: vec![
            CutDemand1D { name: "long".into(), length: 5, quantity: 1 },
            CutDemand1D { name: "short".into(), length: 1, quantity: 1 },
        ],
    };
    let boundary_source = OptimizationProblem {
        packing: boundary_bars,
        profits: vec![1.0, 1.0],
        minimum_quantities: vec![1, 1],
    };
    let boundary_out =
        solve_1d_optimized(boundary_source.clone(), options.clone()).expect("boundary knapsack");
    let boundary_rounded = optimization_case(
        "exact_knapsack_1d",
        "1D exact knapsack rejects rounded 2^37 + 2^-16 total",
        &boundary_source,
        &options,
        &boundary_out,
    );
    reject(
        cases,
        &boundary_rounded,
        "1D exact knapsack rejects rounded 2^37 + 2^-16 total",
        |case| {
            case["rejection"] = json!(
                "exact binary64 certificate requires nonnegative dyadic amounts with denominator dividing 2^16 and totals at most 2^53 / 2^16"
            );
        },
    );

    // Also test the higher-waste exact-cost layout (max_exact + free_wide, total cost 2^37):
    // optimized_1d accepts it, while exact_knapsack_1d rejects because competing slot costs
    // sum to 2^53 + 1 dyadic units.
    let mut wide_only = boundary_source.clone();
    wide_only.packing.stock.pop();
    let wide_out = solve_1d_optimized(wide_only, options.clone()).expect("wide-only knapsack");
    let mut wide_case = optimization_case(
        "optimized_1d",
        "1D optimized accepts max_exact + free_wide within 2^53 units",
        &boundary_source,
        &options,
        &wide_out,
    );
    wide_case["solution"]["effective_problem"] = json!(boundary_source.packing);
    reject(
        cases,
        &wide_case,
        "1D exact knapsack rejects competing slot cost sum exceeding 2^53 dyadic units",
        |case| {
            case["dimension"] = json!("exact_knapsack_1d");
        },
    );
    cases.push(wide_case);
}

fn knapsack_pair<P: Clone + Serialize, S: Serialize>(
    packing: P,
    solve: impl Fn(
        OptimizationProblem<P>,
        OptimizationOptions,
    ) -> bin_packing::Result<bin_packing::optimization::OptimizedSolution<S, P>>,
    options: &OptimizationOptions,
    optimized_tag: &str,
    exact_tag: &'static str,
) -> (Value, Value, &'static str) {
    let mut source =
        OptimizationProblem { packing, profits: vec![2.0, 8.0], minimum_quantities: Vec::new() };
    let best = solve(source.clone(), options.clone()).expect("profitable packing");
    assert_eq!(best.report.selected_quantities, [0, 1]);
    let good =
        optimization_case(optimized_tag, "knapsack selects higher profit", &source, options, &best);
    source.profits.reverse();
    let other = solve(source.clone(), options.clone()).expect("alternative knapsack layout");
    assert_eq!(other.report.selected_quantities, [1, 0]);
    let worse =
        optimization_case(optimized_tag, "knapsack selects lower profit", &source, options, &other);
    (good, worse, exact_tag)
}

fn exact_cost_cases(cases: &mut Vec<Value>) {
    let options = OptimizationOptions {
        objective: PackingObjective::TotalCost,
        ..OptimizationOptions::default()
    };
    let mut sheets = sheet_problem((2, 2), (2, 2), 1);
    sheets.sheets.push(Sheet2D {
        name: "expensive sheet".into(),
        cost: 8.0,
        ..sheets.sheets[0].clone()
    });
    let mut source = optimization_problem(physical_sheet(sheets));
    let best = solve_2d_optimized(source.clone(), options.clone()).expect("cheap sheet");
    assert_eq!(best.stock_indices, [0]);
    assert!(best.report.complete);
    let good =
        optimization_case("optimized_2d", "2D cheaper complete packing", &source, &options, &best);
    source.packing.problem.sheets[0].cost = 8.0;
    source.packing.problem.sheets[1].cost = 2.0;
    let other = solve_2d_optimized(source.clone(), options.clone()).expect("alternative sheet");
    assert_eq!(other.stock_indices, [1]);
    let worse =
        optimization_case("optimized_2d", "2D costly complete packing", &source, &options, &other);
    exact_pair(cases, good.clone(), reprice_cost_case(worse, &good), "exact_cost_2d");

    let mut boxes = box_problem((2, 2, 2), (2, 2, 2), 1);
    boxes.bins.push(Bin3D { name: "expensive bin".into(), cost: 8.0, ..boxes.bins[0].clone() });
    let mut source = optimization_problem(physical_box(boxes));
    let best = solve_3d_optimized(source.clone(), options.clone()).expect("cheap bin");
    assert_eq!(best.stock_indices, [0]);
    assert!(best.report.complete);
    let good =
        optimization_case("optimized_3d", "3D cheaper complete packing", &source, &options, &best);
    source.packing.problem.bins[0].cost = 8.0;
    source.packing.problem.bins[1].cost = 2.0;
    let other = solve_3d_optimized(source.clone(), options.clone()).expect("alternative bin");
    assert_eq!(other.stock_indices, [1]);
    let worse =
        optimization_case("optimized_3d", "3D costly complete packing", &source, &options, &other);
    exact_pair(cases, good.clone(), reprice_cost_case(worse, &good), "exact_cost_3d");

    let mut sheets = sheet_problem((2, 2), (2, 2), 3);
    sheets.sheets[0].quantity = Some(3);
    sheets.sheets[0].cost = 0.125;
    let source = optimization_problem(physical_sheet(sheets));
    let output = solve_2d_optimized(source.clone(), options.clone()).expect("three priced sheets");
    assert!(output.report.complete);
    assert_eq!(output.solution.sheet_count, 3);
    assert_eq!(output.solution.total_cost, 0.375);
    let valid = optimization_case(
        "exact_cost_2d",
        "2D exact cost for three dyadically priced sheets",
        &source,
        &options,
        &output,
    );
    reject(cases, &valid, "2D exact cost rejects three 0.1 sheets and forged 0.3 total", |case| {
        case["problem"]["problem"]["packing"]["problem"]["sheets"][0]["cost"] = json!(0.1);
        let output = &mut case["solution"];
        output["effective_problem"]["problem"]["sheets"][0]["cost"] = json!(0.1);
        for layout in output["solution"]["layouts"].as_array_mut().expect("priced layouts") {
            layout["cost"] = json!(0.1);
        }
        output["solution"]["total_cost"] = json!(0.3);
        output["report"]["primary_value"] = json!(0.3);
        output["report"]["primary_bound"] = json!(0.1);
        case["rejection"] = json!(concat!(
            "exact binary64 certificate requires nonnegative dyadic amounts ",
            "with denominator dividing 2^16 and totals at most 2^53 / 2^16"
        ));
    });
    cases.push(valid);
}

fn reprice_cost_case(mut worse: Value, good: &Value) -> Value {
    worse["problem"] = good["problem"].clone();
    worse["solution"]["effective_problem"] = good["solution"]["effective_problem"].clone();
    worse["solution"]["solution"]["layouts"][0]["cost"] = json!(8);
    worse["solution"]["solution"]["total_cost"] = json!(8);
    worse["solution"]["report"]["primary_value"] = json!(8);
    worse["solution"]["report"]["primary_optimal"] = json!(false);
    worse
}

fn exact_open_cases(cases: &mut Vec<Value>) {
    let mut bars = bar_problem(8, 2, 2);
    bars.stock[0].trim = 1;
    bars.stock[0].kerf = 1;
    // The material bound now gives the exact bar length on the first
    // evaluation. Use the same cuts on the original, longer bar as a
    // feasible counterexample for the optimality checker.
    let source = optimization_problem(bars);
    let options = OptimizationOptions {
        objective: PackingObjective::OpenDimensionX,
        max_evaluations: 1,
        ..OptimizationOptions::default()
    };
    let best = solve_1d_optimized(source.clone(), options.clone()).expect("minimum length");
    assert!(best.report.complete && best.report.primary_optimal);
    assert_eq!(best.report.open_extents, [6]);
    let good = optimization_case("optimized_1d", "minimum length", &source, &options, &best);
    let mut longer = best;
    let length = source.packing.stock[0].length;
    let extra = length - longer.report.open_extents[0];
    longer.effective_problem.stock[0].length = length;
    let layout = &mut longer.solution.layouts[0];
    layout.stock_length = length;
    layout.remaining_length += extra;
    layout.waste += extra;
    longer.solution.total_waste += u64::from(extra);
    longer.report.open_extents[0] = length;
    longer.report.primary_value = f64::from(length);
    longer.report.primary_optimal = false;
    let worse = optimization_case("optimized_1d", "nonminimal length", &source, &options, &longer);
    exact_pair(cases, good, worse, "exact_open_1d");
    open_pair(
        cases,
        physical_sheet(sheet_problem((3, 3), (2, 1), 1)),
        solve_2d_optimized,
        PackingObjective::OpenDimensionY,
        "optimized_2d",
        "exact_open_2d",
    );
    open_pair(
        cases,
        physical_sheet(sheet_problem((3, 3), (2, 1), 1)),
        solve_2d_optimized,
        PackingObjective::OpenDimensionXy,
        "optimized_2d",
        "exact_open_2d",
    );
    open_pair(
        cases,
        physical_box(box_problem((2, 2, 4), (2, 2, 2), 1)),
        solve_3d_optimized,
        PackingObjective::OpenDimensionZ,
        "optimized_3d",
        "exact_open_3d",
    );

    let source = optimization_problem(bar_problem(4, 1, 3));
    let options = OptimizationOptions {
        objective: PackingObjective::OpenDimensionX,
        ..OptimizationOptions::default()
    };
    let mut output =
        solve_1d_optimized(source.clone(), options.clone()).expect("minimum open bar extent");
    assert!(output.report.complete);
    assert_eq!(output.report.open_extents, [3]);
    output.solution.unplaced = output.solution.layouts.drain(..).flat_map(|row| row.cuts).collect();
    assert_eq!(output.solution.unplaced.len(), 3);
    output.solution.stock_count = 0;
    output.solution.stock_requirements.clear();
    output.solution.total_cost = 0.0;
    output.solution.total_waste = 0;
    output.solution.exact = false;
    output.solution.lower_bound = None;
    output.stock_indices.clear();
    output.demand_indices.clear();
    output.report.selected_quantities = vec![0];
    output.report.complete = false;
    output.report.total_profit = 0.0;
    output.report.primary_optimal = false;
    let partial = optimization_case(
        "optimized_1d",
        "1D open report accounts for every unplaced cut at the minimum extent",
        &source,
        &options,
        &output,
    );
    reject(
        cases,
        &partial,
        "1D exact open rejects an empty incumbent at the minimum extent",
        |case| {
            case["dimension"] = json!("exact_open_1d");
        },
    );
    cases.push(partial);
}

fn open_pair<P: Clone + Serialize, S: Serialize>(
    cases: &mut Vec<Value>,
    packing: P,
    solve: impl Fn(
        OptimizationProblem<P>,
        OptimizationOptions,
    ) -> bin_packing::Result<bin_packing::optimization::OptimizedSolution<S, P>>,
    objective: PackingObjective,
    optimized_tag: &str,
    exact_tag: &str,
) {
    let source = optimization_problem(packing);
    let options = OptimizationOptions { objective, ..OptimizationOptions::default() };
    let best = solve(source.clone(), options.clone()).expect("open dimension can shrink");
    let good =
        optimization_case(optimized_tag, format!("{objective:?} crop"), &source, &options, &best);
    let short_search = OptimizationOptions { max_evaluations: 1, ..options };
    let other = solve(source.clone(), short_search.clone()).expect("uncropped layout fits");
    assert!(best.report.complete && other.report.complete);
    assert!(best.report.primary_value < other.report.primary_value);
    let worse = optimization_case(
        optimized_tag,
        format!("{objective:?} nonminimal extent"),
        &source,
        &short_search,
        &other,
    );
    exact_pair(cases, good, worse, exact_tag);
}

fn other_optimization_cases(cases: &mut Vec<Value>) {
    let problem = optimization_problem(bar_problem(3, 2, 2));
    let options = OptimizationOptions {
        objective: PackingObjective::Feasibility,
        ..OptimizationOptions::default()
    };
    let output = solve_1d_optimized(problem.clone(), options.clone()).expect("partial capped bar");
    assert!(!output.report.complete);
    cases.push(optimization_case(
        "optimized_1d",
        "1D feasibility with shortage",
        &problem,
        &options,
        &output,
    ));

    let problem = optimization_problem(StagedProblem2D {
        packing: physical_sheet(sheet_problem((4, 2), (2, 2), 2)),
        rules: StagedRules2D {
            max_stages: Some(1),
            cut_type: StagedCutType2D::Exact,
            ..StagedRules2D::default()
        },
        groups: vec![Some(1)],
    });
    let options = OptimizationOptions::default();
    let output =
        solve_2d_staged_optimized(problem.clone(), options.clone()).expect("staged bin count");
    assert!(output.report.complete);
    let valid = optimization_case(
        "optimized_staged_2d",
        "2D staged bin count",
        &problem,
        &options,
        &output,
    );
    reject(cases, &valid, "2D staged optimization forges quantities", |case| {
        case["solution"]["report"]["selected_quantities"] = json!([1]);
    });
    cases.push(valid);

    let mut packing = physical_sheet(sheet_problem((4, 4), (2, 2), 1));
    packing.constraints.push(SheetConstraints2D {
        defects: vec![Defect2D { x: 1, y: 3, width: 3, height: 1 }],
        ..SheetConstraints2D::default()
    });
    let problem = optimization_problem(packing);
    let options = OptimizationOptions {
        objective: PackingObjective::OpenDimensionX,
        ..OptimizationOptions::default()
    };
    let output =
        solve_2d_optimized(problem.clone(), options.clone()).expect("sheet crop clips a defect");
    assert!(output.report.complete);
    assert_eq!(output.report.open_extents, [2, 4]);
    assert_eq!(output.effective_problem.constraints[0].defects[0].width, 1);
    let valid = optimization_case(
        "optimized_2d",
        "2D open crop clips a defect",
        &problem,
        &options,
        &output,
    );
    reject(cases, &valid, "2D open crop drops its surviving defect", |case| {
        case["solution"]["effective_problem"]["constraints"][0]["defects"] = json!([]);
    });
    cases.push(valid);

    let mut packing = physical_box(box_problem((2, 2, 4), (2, 2, 2), 1));
    packing.item_weights = vec![2];
    let problem = optimization_problem(LoadingProblem3D {
        packing,
        item_rules: Vec::new(),
        bin_rules: vec![LoadingBinRules3D {
            axle_limits: Some(AxleLimits3D {
                axis: FloorAxis3D::Z,
                front_position: 0,
                rear_position: 2,
                front_maximum: 4,
                rear_maximum: 4,
                front_tare: 0,
                rear_tare: 0,
            }),
            ..LoadingBinRules3D::default()
        }],
        unloading: UnloadingConstraint3D::None,
    });
    let options = OptimizationOptions {
        objective: PackingObjective::OpenDimensionZ,
        ..OptimizationOptions::default()
    };
    let output = solve_loading_3d_optimized(problem.clone(), options.clone())
        .expect("loading crop retains axle");
    assert!(output.report.complete);
    assert_eq!(output.report.open_extents, [2, 2, 2]);
    let valid = optimization_case(
        "optimized_loading_3d",
        "3D open loading preserves axle",
        &problem,
        &options,
        &output,
    );
    reject(cases, &valid, "3D open loading changes the fixed rear axle", |case| {
        case["solution"]["effective_problem"]["bin_rules"][0]["axle_limits"]["rear_position"] =
            json!(1);
    });
    cases.push(valid);
}

fn infeasible_cases(cases: &mut Vec<Value>) {
    let bars = bar_problem(3, 2, 1);
    let sheets = sheet_problem((3, 2), (2, 2), 1);
    let boxes = box_problem((3, 2, 2), (2, 2, 2), 1);
    let linear = |p| solve_1d(p, OneDOptions::default());
    let planar = |p| solve_2d(p, TwoDOptions::default());
    let spatial = |p| solve_3d(p, ThreeDOptions::default());
    assert!(linear(bars.clone()).expect("feasible bar").unplaced.is_empty());
    assert!(planar(sheets.clone()).expect("feasible sheet").unplaced.is_empty());
    assert!(spatial(boxes.clone()).expect("feasible bin").unplaced.is_empty());
    let feasible =
        [json!(bars), json!(physical_sheet(sheets.clone())), json!(physical_box(boxes.clone()))];

    for witness in ["oversize", "inventory", "exhaustive"] {
        let (mut bars, mut sheets, mut boxes) = (bars.clone(), sheets.clone(), boxes.clone());
        if witness == "oversize" {
            bars.demands[0].length = 4;
            sheets.demands[0].width = 4;
            boxes.demands[0].width = 4;
            assert!(matches!(
                linear(bars.clone()),
                Err(BinPackingError::Infeasible1D { length: 4, .. })
            ));
            assert!(matches!(
                planar(sheets.clone()),
                Err(BinPackingError::Infeasible2D { width: 4, .. })
            ));
            assert!(matches!(
                spatial(boxes.clone()),
                Err(BinPackingError::Infeasible3D { width: 4, .. })
            ));
        } else {
            bars.demands[0].quantity = 3;
            sheets.demands[0].quantity = 3;
            boxes.demands[0].quantity = 3;
            if witness == "exhaustive" {
                // Two slots have sufficient total material, but each holds only one part.
                bars.stock[0].available = Some(2);
                sheets.sheets[0].quantity = Some(2);
                boxes.bins[0].quantity = Some(2);
            }
            assert!(!linear(bars.clone()).expect("partial bar packing").unplaced.is_empty());
            assert!(!planar(sheets.clone()).expect("partial sheet packing").unplaced.is_empty());
            assert!(!spatial(boxes.clone()).expect("partial bin packing").unplaced.is_empty());
        }
        let problems = [json!(bars), json!(physical_sheet(sheets)), json!(physical_box(boxes))];
        for ((tag, problem), feasible) in ["infeasible_1d", "infeasible_2d", "infeasible_3d"]
            .into_iter()
            .zip(problems)
            .zip(&feasible)
        {
            let valid = certificate(tag, format!("{tag}: {witness} witness"), &problem, &witness);
            reject(cases, &valid, &format!("{tag}: false {witness} witness"), |case| {
                case["problem"] = feasible.clone();
            });
            cases.push(valid);
        }
    }

    // Keep the input compact and let Lean check the witness directly from the rows.
    let quantity = 1_000_000;
    let mut bars = bar_problem(3, 4, quantity);
    let mut sheets = sheet_problem((3, 2), (4, 2), quantity);
    bars.stock[0].available = None;
    sheets.sheets[0].quantity = None;
    cases.push(certificate("infeasible_1d", "1D oversize with a million cuts", &bars, &"oversize"));
    cases.push(certificate(
        "infeasible_2d",
        "2D oversize with a million parts",
        &physical_sheet(sheets.clone()),
        &"oversize",
    ));
    bars.demands[0].length = 2;
    sheets.demands[0].width = 2;
    bars.stock[0].available = Some(quantity / 2);
    sheets.sheets[0].quantity = Some(quantity / 2);
    cases.push(certificate(
        "infeasible_1d",
        "1D inventory with a million cuts",
        &bars,
        &"inventory",
    ));
    cases.push(certificate(
        "infeasible_2d",
        "2D inventory with a million parts",
        &physical_sheet(sheets),
        &"inventory",
    ));
}

fn irregular_exact_cases(cases: &mut Vec<Value>) {
    let point = |x, y| Point2D { x, y };
    let outline = |vertices: &[(f64, f64)]| Contour2D::Polygon {
        vertices: vertices.iter().map(|&(x, y)| point(x, y)).collect(),
    };
    let shape = |exterior, holes| Shape2D { components: vec![Polygon2D { exterior, holes }] };
    let stock = shape(outline(&[(0.0, 0.0), (40.0, 0.0), (40.0, 20.0), (0.0, 20.0)]), vec![]);
    let defect = shape(outline(&[(30.0, 8.0), (32.0, 8.0), (32.0, 10.0), (30.0, 10.0)]), vec![]);
    let sloped = shape(
        outline(&[(0.0, 0.0), (6.0, 0.0), (6.0, 4.0), (3.0, 3.0), (0.0, 4.0)]),
        vec![outline(&[(1.0, 1.0), (1.0, 2.0), (2.0, 2.0), (2.0, 1.0)])],
    );
    let mut source = IrregularProblem {
        bins: vec![IrregularBin {
            name: "stock".into(),
            shape: stock,
            cost: 2.0,
            quantity: Some(1),
            defects: vec![defect],
            spacing: 0.0,
        }],
        demands: vec![IrregularDemand {
            name: "sloped part".into(),
            shape: sloped,
            quantity: 2,
            allowed_rotations: vec![RotationRange2D { start: 0.0, end: 0.0 }],
            can_mirror: false,
            profit: 1.0,
        }],
    };
    let options = IrregularOptions {
        item_spacing: 0.5,
        bin_spacing: 0.5,
        defect_spacing: 0.5,
        ..IrregularOptions::default()
    };
    let output = solve_irregular(source.clone(), options.clone()).expect("sloped parts with holes");
    assert!(output.feasible);
    validate_irregular(&source, &output).expect("validate sloped solution");
    let input = json!({ "source": source, "options": options });
    let valid = certificate(
        "irregular_sloped_cleared",
        "sloped concave stock parts with holes and positive spacing",
        &input,
        &output,
    );
    let mut forged = output;
    forged.options.item_spacing = 40.0;
    assert!(matches!(
        validate_irregular(&source, &forged),
        Err(BinPackingError::InvalidSolution { .. })
    ));
    reject(
        cases,
        &valid,
        "sloped parts fail required clearance with transforms unchanged",
        |case| {
            case["problem"]["options"]["item_spacing"] = json!(40);
            case["solution"] = json!(forged);
        },
    );
    reject(cases, &valid, "sloped part fails positive boundary clearance", |case| {
        case["solution"]["layouts"][0]["placements"][0]["x"] = json!(0);
    });
    assert_eq!(
        valid["solution"]["layouts"][0]["placements"].as_array().expect("sloped placements").len(),
        2
    );
    reject(cases, &valid, "sloped coincident parts have holes equal to their exteriors", |case| {
        let component = &mut case["problem"]["source"]["demands"][0]["shape"]["components"][0];
        component["holes"] = json!([component["exterior"]]);
        let placements = &mut case["solution"]["layouts"][0]["placements"];
        placements[1] = placements[0].clone();
        case["rejection"] = json!("polygon hole must lie strictly inside its exterior");
    });
    reject(cases, &valid, "sloped ring self-crosses with nonzero signed area", |case| {
        let component = &mut case["problem"]["source"]["demands"][0]["shape"]["components"][0];
        component["exterior"] = json!({
            "kind": "polygon",
            "vertices": [
                { "x": 0.0, "y": 0.0 },
                { "x": 4.0, "y": 0.0 },
                { "x": 1.0, "y": 3.0 },
                { "x": 3.0, "y": 3.0 },
            ],
        });
        component["holes"] = json!([]);
        case["rejection"] =
            json!("polygon ring has intersecting edges or collinear consecutive edges");
    });
    reject(cases, &valid, "sloped ring has all collinear vertices", |case| {
        let component = &mut case["problem"]["source"]["demands"][0]["shape"]["components"][0];
        component["exterior"] = json!({
            "kind": "polygon",
            "vertices": [
                { "x": 0.0, "y": 0.0 },
                { "x": 2.0, "y": 2.0 },
                { "x": 4.0, "y": 4.0 },
            ],
        });
        component["holes"] = json!([]);
        case["rejection"] = json!("polygon ring has zero signed area");
    });
    cases.push(valid);

    let start = point(-1.5, -1.0);
    source.demands[0].name = "capsule".into();
    source.demands[0].shape = shape(
        Contour2D::Curve {
            start,
            segments: vec![
                CurveSegment2D::Line { end: point(1.5, -1.0) },
                CurveSegment2D::Arc {
                    end: point(1.5, 1.0),
                    center: point(1.5, 0.0),
                    clockwise: false,
                },
                CurveSegment2D::Line { end: point(-1.5, 1.0) },
                CurveSegment2D::Arc { end: start, center: point(-1.5, 0.0), clockwise: false },
            ],
        },
        vec![],
    );
    source.demands[0].allowed_rotations = vec![RotationRange2D { start: 45.0, end: 45.0 }];
    // Allow room for Lean's conservative arc and general-angle envelopes.
    let padded = IrregularOptions {
        item_spacing: 8.0,
        bin_spacing: 5.0,
        defect_spacing: 5.0,
        ..options.clone()
    };
    let mut output = solve_irregular(source.clone(), padded).expect("angled capsules");
    output.options = options.clone();
    assert!(output.feasible);
    assert_eq!(output.layouts[0].placements[0].rotation_degrees, 45.0);
    validate_irregular(&source, &output).expect("validate capsule solution and clearance");
    let input = json!({ "source": source, "options": options });
    let valid =
        certificate("irregular_curved_exact", "curved capsule arcs at 45 degrees", &input, &output);
    reject(cases, &valid, "angled capsule arcs overlap", |case| {
        let placements = &mut case["solution"]["layouts"][0]["placements"];
        placements[1] = placements[0].clone();
    });
    cases.push(valid);
}

#[test]
fn solvers_reject_invalid_boundary_inputs() {
    let invalid = bar_problem(2, 0, 1);
    assert!(matches!(
        solve_1d(invalid, OneDOptions::default()),
        Err(BinPackingError::InvalidInput(_))
    ));
    let invalid = sheet_problem((3, 3), (2, 2), 0);
    assert!(matches!(lower_bound_2d(&invalid), Err(BinPackingError::InvalidInput(_))));
    let mut invalid = box_problem((3, 3, 3), (2, 2, 2), 1);
    invalid.bins[0].cost = f64::NAN;
    assert!(matches!(
        solve_3d_repaired(invalid, ThreeDOptions::default()),
        Err(BinPackingError::InvalidInput(_))
    ));
    let options = AdaptiveOptions2D { max_candidates: 12, ..AdaptiveOptions2D::default() };
    assert!(matches!(
        solve_2d_adaptive(sheet_problem((3, 3), (2, 2), 1), options),
        Err(BinPackingError::InvalidConstraint { field, .. }) if field == "max_candidates"
    ));
    let options = OptimizationOptions { max_evaluations: 0, ..OptimizationOptions::default() };
    assert!(matches!(
        solve_1d_optimized(optimization_problem(bar_problem(3, 2, 1)), options),
        Err(BinPackingError::InvalidConstraint { field, .. }) if field == "search"
    ));
}

#[test]
#[ignore = "requires the pinned Lean toolchain; run scripts/check-proofs.sh"]
fn lean_checks_solver_certificates() {
    let mut cases = Vec::new();
    linear_cases(&mut cases);
    sheet_cases(&mut cases);
    box_cases(&mut cases);
    holdout_cases(&mut cases);
    control_cases(&mut cases);
    constrained_cases(&mut cases);
    staged_cases(&mut cases);
    loading_cases(&mut cases);
    irregular_cases(&mut cases);
    polygon_material_cases(&mut cases);
    accounting_and_specialized_cases(&mut cases);
    bound_cases(&mut cases);
    hybrid_bound_cases(&mut cases);
    joint_bound_cases(&mut cases);
    exact_knapsack_cases(&mut cases);
    exact_cost_cases(&mut cases);
    exact_open_cases(&mut cases);
    other_optimization_cases(&mut cases);
    infeasible_cases(&mut cases);
    irregular_exact_cases(&mut cases);

    let proofs = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../proofs");
    let toolchain = fs::read_to_string(proofs.join("lean-toolchain")).expect("Lean toolchain pin");
    let json = serde_json::to_vec(&cases).expect("serialize Rust solver output");
    let built = Command::new("elan")
        .current_dir(&proofs)
        .args(["run", toolchain.trim(), "lake", "build", "Packing"])
        .status()
        .expect("build Lean proof modules via elan");
    assert!(built.success(), "Lean module build failed");

    let mut checker = Command::new("elan")
        .current_dir(proofs)
        .args(["run", toolchain.trim(), "lake", "env", "lean", "--run", "Check.lean"])
        .stdin(Stdio::piped())
        .spawn()
        .expect("start Lean via elan");
    let sent = checker.stdin.take().expect("Lean input pipe").write_all(&json);
    assert!(checker.wait().expect("wait for Lean").success(), "Lean certificate check failed");
    sent.expect("send Rust solver output to Lean");
}
