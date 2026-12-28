use bin_packing::one_d::{CutDemand1D, OneDAlgorithm, OneDOptions, OneDProblem, Stock1D, solve_1d};
use bin_packing::three_d::{
    Bin3D, BoxDemand3D, RotationMask3D, ThreeDAlgorithm, ThreeDOptions, ThreeDProblem, solve_3d,
};
use bin_packing::two_d::{
    RectDemand2D, Sheet2D, TwoDAlgorithm, TwoDOptions, TwoDProblem, lower_bound_2d, solve_2d,
};
use criterion::{BatchSize, BenchmarkId, Criterion, Throughput, criterion_group, criterion_main};
use std::hint::black_box;

#[path = "../tests/support/bar_benchmark.rs"]
mod bar_benchmark;
#[path = "support/controls.rs"]
mod controls;
#[path = "../tests/support/sheet_benchmark.rs"]
mod sheet_benchmark;

fn benchmark_one_d(c: &mut Criterion) {
    let mut group = c.benchmark_group("solve_1d");

    // The initial material bound certifies this heuristic packing.
    let repeated = OneDProblem {
        stock: vec![Stock1D {
            name: "bar".into(),
            length: 144,
            kerf: 1,
            trim: 2,
            cost: 1.0,
            available: None,
        }],
        demands: [12, 19, 26, 33, 40, 47, 18, 25]
            .into_iter()
            .map(|length| CutDemand1D { name: format!("cut_{length}"), length, quantity: 3 })
            .collect(),
    };
    group.throughput(Throughput::Elements(24));
    group.bench_function("ColumnGeneration/24", |bench| {
        bench.iter(|| {
            let solution = solve_1d(
                black_box(repeated.clone()),
                OneDOptions {
                    algorithm: OneDAlgorithm::ColumnGeneration,
                    seed: Some(13),
                    ..OneDOptions::default()
                },
            )
            .expect("benchmark should solve");
            assert!(solution.exact);
            assert_eq!(solution.stock_count, 5);
            black_box(solution)
        });
    });

    // Separate pricing and integer search from the early certificate case.
    for (label, length, demands, bars, search) in [
        ("Pricing", 10, &[(6, 3), (7, 3), (3, 1)][..], 6, false),
        ("PatternSearch", 13, &[(8, 1), (7, 5), (5, 3), (4, 4), (3, 3), (2, 4)][..], 7, true),
    ] {
        let problem = OneDProblem {
            stock: vec![Stock1D {
                name: "bar".into(),
                length,
                kerf: 0,
                trim: 0,
                cost: 1.0,
                available: None,
            }],
            demands: demands
                .iter()
                .enumerate()
                .map(|(i, &(length, quantity))| CutDemand1D {
                    name: format!("p{i}"),
                    length,
                    quantity,
                })
                .collect(),
        };
        let count = demands.iter().map(|pair| pair.1).sum::<usize>();
        group.throughput(Throughput::Elements(count as u64));
        group.bench_function(BenchmarkId::new(label, count), |bench| {
            bench.iter(|| {
                let solution = solve_1d(
                    black_box(problem.clone()),
                    OneDOptions {
                        algorithm: OneDAlgorithm::ColumnGeneration,
                        seed: Some(13),
                        ..Default::default()
                    },
                )
                .expect("benchmark should solve");
                assert!(solution.exact);
                assert_eq!(solution.stock_count, bars);
                assert!(solution.metrics.generated_patterns > 0);
                assert_eq!(solution.metrics.explored_states > 0, search);
                black_box(solution)
            });
        });
    }

    // Repeated orders with a fractional pattern mix and a residual search.
    let bulk = OneDProblem {
        stock: vec![Stock1D {
            name: "bar".into(),
            length: 13,
            kerf: 1,
            trim: 2,
            cost: 1.0,
            available: None,
        }],
        demands: [(10, 27), (7, 23), (2, 25), (1, 31)]
            .into_iter()
            .map(|(length, quantity)| CutDemand1D {
                name: format!("cut_{length}"),
                length,
                quantity,
            })
            .collect(),
    };
    group.throughput(Throughput::Elements(106));
    group.bench_function("RepeatedPatterns/106", |bench| {
        bench.iter(|| {
            let s = solve_1d(black_box(bulk.clone()), OneDOptions::default()).expect("bulk order");
            assert_eq!(s.algorithm, "repeated_patterns");
            assert!(s.exact && s.stock_count == 55 && s.metrics.explored_states > 0);
            black_box(s)
        });
    });

    let triples = OneDProblem {
        stock: vec![Stock1D { length: 100, trim: 0, kerf: 0, ..bulk.stock[0].clone() }],
        demands: (0..120)
            .flat_map(|i| [25 + i % 9, 29 + i % 11, 46 - i % 9 - i % 11])
            .enumerate()
            .map(|(i, length)| CutDemand1D { name: i.to_string(), length, quantity: 1 })
            .collect(),
    };
    group.throughput(Throughput::Elements(360));
    group.bench_function("FullTriples/360", |bench| {
        bench.iter(|| {
            let result = solve_1d(black_box(triples.clone()), Default::default()).expect("triples");
            assert_eq!(result.algorithm, "full_triples");
            assert!(result.exact && result.stock_count == 120);
            black_box(result)
        });
    });

    // Every order has three potential bar occupancies. The material
    // bound alone misses the required count by one bar.
    let shortfall = OneDProblem {
        stock: vec![Stock1D {
            length: 24,
            trim: 2,
            kerf: 1,
            available: None,
            ..bulk.stock[0].clone()
        }],
        demands: [9, 6, 3, 6, 7, 5]
            .into_iter()
            .enumerate()
            .flat_map(|(i, n)| std::iter::repeat_n(5 + i as u32, n))
            .enumerate()
            .map(|(i, length)| CutDemand1D { name: i.to_string(), length, quantity: 1 })
            .collect(),
    };
    group.throughput(Throughput::Elements(36));
    group.bench_function("BinCompletion/36", |bench| {
        bench.iter(|| {
            let r = solve_1d(black_box(shortfall.clone()), Default::default()).expect("completion");
            assert_eq!(r.algorithm, "bin_completion");
            assert!(r.exact && r.stock_count == 14);
            black_box(r)
        });
    });

    for pieces in [20_usize, 50, 100] {
        let problem = bar_benchmark::bar_order(pieces);

        let total_pieces = problem.demands.iter().map(|demand| demand.quantity).sum::<usize>();
        group.throughput(Throughput::Elements(total_pieces as u64));
        for algorithm in
            [OneDAlgorithm::BestFitDecreasing, OneDAlgorithm::LocalSearch, OneDAlgorithm::Auto]
        {
            group.bench_with_input(
                BenchmarkId::new(format!("{algorithm:?}"), pieces),
                &problem,
                |bench, problem| {
                    bench.iter(|| {
                        let _ = solve_1d(
                            black_box(problem.clone()),
                            OneDOptions { algorithm, seed: Some(13), ..OneDOptions::default() },
                        )
                        .expect("bench solve_1d should succeed");
                    });
                },
            );
        }
    }

    group.finish();
}

fn benchmark_two_d(c: &mut Criterion) {
    let mut group = c.benchmark_group("solve_2d");

    // Ten binary decisions, twenty identical copies per decision.
    let runs = TwoDProblem {
        sheets: vec![Sheet2D {
            name: "sheet".into(),
            width: 50,
            height: 42,
            cost: 1.0,
            kerf: 1,
            quantity: None,
            edge_kerf_relief: false,
        }],
        demands: (0..10)
            .map(|i| RectDemand2D {
                name: i.to_string(),
                width: 16 + i,
                height: 3 + i % 7,
                quantity: 20,
                can_rotate: true,
            })
            .collect(),
    };
    group.throughput(Throughput::Elements(200));
    group.bench_function("RotationSearch/200", |bench| {
        bench.iter(|| {
            let result = solve_2d(
                black_box(runs.clone()),
                TwoDOptions { algorithm: TwoDAlgorithm::RotationSearch, ..Default::default() },
            )
            .expect("shared prefixes");
            assert!(result.unplaced.is_empty());
            black_box(result)
        });
    });

    // Most work follows the last rotation. Under parallelism this should
    // keep the batch sweep. A single worker can still use the cache.
    let mut tail = TwoDProblem {
        sheets: vec![Sheet2D { width: 60, height: 60, kerf: 0, ..runs.sheets[0].clone() }],
        demands: (0..10)
            .map(|i| RectDemand2D {
                name: i.to_string(),
                width: 8 + i % 4,
                height: 7 - i % 3,
                quantity: 1,
                can_rotate: true,
            })
            .collect(),
    };
    tail.demands.push(RectDemand2D {
        name: "tail".into(),
        width: 2,
        height: 1,
        quantity: 100,
        can_rotate: true,
    });
    group.throughput(Throughput::Elements(110));
    group.bench_function("RotationSearchLateCopies/110", |bench| {
        bench.iter(|| {
            let result = solve_2d(
                black_box(tail.clone()),
                TwoDOptions { algorithm: TwoDAlgorithm::RotationSearch, ..Default::default() },
            )
            .expect("late copies");
            assert!(result.unplaced.is_empty() && result.sheet_count == 1);
            black_box(result)
        });
    });

    for count in [16_usize, 32, 64] {
        // Benchmark with kerf = 0 (pre-kerf-aware baseline) and kerf = 2
        // (table-saw-scale) so regressions introduced by kerf enforcement
        // are visible against the historical record.
        for kerf in [0_u32, 2] {
            let problem = sheet_benchmark::sheet_order(count, kerf);
            // Benchmark with min_usable_side = 0 (baseline) and min_usable_side = 4
            // so regressions introduced by drop-filtering are visible separately.
            for min_usable_side in [0_u32, 4] {
                let item_count = problem.demands.iter().map(|item| item.quantity).sum::<usize>();
                group.throughput(Throughput::Elements(item_count as u64));
                for algorithm in [
                    TwoDAlgorithm::MaxRects,
                    TwoDAlgorithm::Skyline,
                    TwoDAlgorithm::Guillotine,
                    TwoDAlgorithm::Auto,
                ] {
                    let kerf_tag = if kerf == 0 { "" } else { "_kerf" };
                    let drops_tag = if min_usable_side == 0 { "" } else { "_drops" };
                    group.bench_with_input(
                        BenchmarkId::new(format!("{algorithm:?}{kerf_tag}{drops_tag}"), count),
                        &problem,
                        |bench, problem| {
                            bench.iter(|| {
                                let _ = solve_2d(
                                    black_box(problem.clone()),
                                    TwoDOptions {
                                        algorithm,
                                        seed: Some(17),
                                        min_usable_side,
                                        ..TwoDOptions::default()
                                    },
                                )
                                .expect("bench solve_2d should succeed");
                            });
                        },
                    );
                }
            }
        }
    }

    group.finish();
}

fn benchmark_three_d(c: &mut Criterion) {
    let mut group = c.benchmark_group("solve_3d");

    let joined = ThreeDProblem {
        bins: vec![Bin3D {
            name: "stock".into(),
            width: 10,
            height: 10,
            depth: 9,
            cost: 1.0,
            quantity: None,
        }],
        demands: [(6, 6, 9, 1), (7, 4, 9, 1), (3, 4, 9, 1), (2, 6, 3, 6)]
            .into_iter()
            .enumerate()
            .map(|(i, (width, height, depth, quantity))| BoxDemand3D {
                name: i.to_string(),
                width,
                height,
                depth,
                quantity,
                allowed_rotations: RotationMask3D::XYZ,
            })
            .collect(),
    };
    group.throughput(Throughput::Elements(9));
    group.bench_function("FaceBlocks/9", |bench| {
        bench.iter(|| {
            let result = solve_3d(black_box(joined.clone()), Default::default()).expect("joined");
            assert_eq!(result.algorithm, "face_blocks");
            assert!(result.exact && result.bin_count == 1);
            black_box(result)
        });
    });

    let masks = [RotationMask3D::XYZ, RotationMask3D::UPRIGHT, RotationMask3D::ALL];
    let mixed = ThreeDProblem {
        bins: vec![Bin3D { height: 9, depth: 8, quantity: Some(1), ..joined.bins[0].clone() }],
        demands: [(8, 3, 3), (6, 3, 2), (5, 4, 5), (2, 3, 4), (8, 6, 5), (5, 5, 7)]
            .into_iter()
            .enumerate()
            .map(|(i, (width, height, depth))| BoxDemand3D {
                name: i.to_string(),
                width,
                height,
                depth,
                quantity: 1,
                allowed_rotations: masks[i % 3],
            })
            .collect(),
    };
    group.throughput(Throughput::Elements(6));
    group.bench_function("AdaptiveSpaces/6", |bench| {
        bench.iter(|| {
            let r = solve_3d(
                black_box(mixed.clone()),
                ThreeDOptions { multistart_runs: 0, ..Default::default() },
            )
            .expect("mixed rotations");
            assert_eq!(r.algorithm, "adaptive_spaces");
            assert!(r.exact && r.bin_count == 1 && r.unplaced.is_empty());
            black_box(r)
        });
    });

    for count in [8_usize, 16, 32] {
        let problem = ThreeDProblem {
            bins: vec![Bin3D {
                name: "container".to_string(),
                width: 120,
                height: 80,
                depth: 60,
                cost: 1.0,
                quantity: None,
            }],
            demands: (0..count)
                .map(|index| BoxDemand3D {
                    name: format!("item_{index}"),
                    width: 8 + ((index * 7) % 20) as u32,
                    height: 6 + ((index * 11) % 16) as u32,
                    depth: 5 + ((index * 13) % 12) as u32,
                    quantity: 1 + (index % 2),
                    allowed_rotations: RotationMask3D::ALL,
                })
                .collect(),
        };

        let item_count = problem.demands.iter().map(|item| item.quantity).sum::<usize>();
        group.throughput(Throughput::Elements(item_count as u64));

        for algorithm in [
            ThreeDAlgorithm::ExtremePoints,
            ThreeDAlgorithm::Guillotine3D,
            ThreeDAlgorithm::LayerBuilding,
            ThreeDAlgorithm::MultiStart,
            ThreeDAlgorithm::Auto,
        ] {
            group.bench_with_input(
                BenchmarkId::new(format!("{algorithm:?}"), count),
                &problem,
                |bench, problem: &ThreeDProblem| {
                    bench.iter(|| {
                        let _ = solve_3d(
                            black_box(problem.clone()),
                            ThreeDOptions { algorithm, seed: Some(7), ..ThreeDOptions::default() },
                        )
                        .expect("bench solve_3d should succeed");
                    });
                },
            );
        }
    }

    group.finish();
}

// Keep order generation, cloning and correctness checks out of the timed
// loop. Run each check only when its benchmark passes the Criterion filter.
fn benchmark_controls(c: &mut Criterion) {
    let mut group = c.benchmark_group("solver_controls");
    let cuts = controls::short_bars();
    group.throughput(Throughput::Elements(cuts.demands.len() as u64));
    for algorithm in
        [OneDAlgorithm::FirstFitDecreasing, OneDAlgorithm::BestFitDecreasing, OneDAlgorithm::Auto]
    {
        group.bench_function(format!("ShortBars/{algorithm:?}"), |bench| {
            let solve =
                |p| solve_1d(p, OneDOptions { algorithm, seed: Some(13), ..Default::default() });
            let s = solve(cuts.clone()).expect("short order");
            assert!(s.unplaced.is_empty() && s.stock_count == 6);
            bench.iter_batched(|| cuts.clone(), solve, BatchSize::SmallInput);
        });
    }
    for (label, rotate) in [("Fixed", false), ("Rotatable", true)] {
        let panels = controls::millimetre_panels(rotate);
        group.throughput(Throughput::Elements(panels.demands.len() as u64));
        group.bench_function(BenchmarkId::new("PanelLowerBound", label), |bench| {
            assert_eq!(lower_bound_2d(&panels).expect("panel bound"), 4);
            bench.iter(|| lower_bound_2d(black_box(&panels)));
        });
        group.bench_function(BenchmarkId::new("PanelGuillotineAuto", label), |bench| {
            let solve = |p| {
                solve_2d(
                    p,
                    TwoDOptions { guillotine_required: true, seed: Some(17), ..Default::default() },
                )
            };
            let s = solve(panels.clone()).expect("panels");
            assert!(s.unplaced.is_empty() && s.guillotine);
            assert_eq!(s.sheet_count, 4);
            bench.iter_batched(|| panels.clone(), solve, BatchSize::SmallInput);
        });
    }
    for (label, stock) in [("Unlimited", None), ("Single", Some(1))] {
        let sheets = controls::dense_sheet(stock);
        group.throughput(Throughput::Elements(sheets.demands.len() as u64));
        group.bench_function(BenchmarkId::new("DenseSheetAuto", label), |bench| {
            let solve = |p| solve_2d(p, TwoDOptions { seed: Some(17), ..Default::default() });
            let s = solve(sheets.clone()).expect("incompatible pair");
            assert_eq!(s.unplaced.is_empty(), stock.is_none());
            assert_eq!(s.sheet_count, stock.unwrap_or(2));
            bench.iter_batched(|| sheets.clone(), solve, BatchSize::SmallInput);
        });
        let bins = controls::dense_bin(stock);
        group.throughput(Throughput::Elements(bins.demands.len() as u64));
        group.bench_function(BenchmarkId::new("DenseBinAuto", label), |bench| {
            let solve = |p| {
                solve_3d(
                    p,
                    ThreeDOptions { seed: Some(7), multistart_runs: 0, ..Default::default() },
                )
            };
            let s = solve(bins.clone()).expect("forced depth");
            assert_eq!(s.unplaced.is_empty(), stock.is_none());
            assert_eq!(s.bin_count, stock.unwrap_or(2));
            assert!(!s.exact || s.unplaced.is_empty());
            bench.iter_batched(|| bins.clone(), solve, BatchSize::SmallInput);
        });
    }
    group.finish();
}

criterion_group!(benches, benchmark_one_d, benchmark_two_d, benchmark_three_d, benchmark_controls);
criterion_main!(benches);
