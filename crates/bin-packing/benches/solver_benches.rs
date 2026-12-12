use bin_packing::one_d::{CutDemand1D, OneDAlgorithm, OneDOptions, OneDProblem, Stock1D, solve_1d};
use bin_packing::three_d::{
    Bin3D, BoxDemand3D, RotationMask3D, ThreeDAlgorithm, ThreeDOptions, ThreeDProblem, solve_3d,
};
use bin_packing::two_d::{
    RectDemand2D, Sheet2D, TwoDAlgorithm, TwoDOptions, TwoDProblem, solve_2d,
};
use criterion::{BenchmarkId, Criterion, Throughput, black_box, criterion_group, criterion_main};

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

    for pieces in [20_usize, 50, 100] {
        let problem = OneDProblem {
            stock: vec![Stock1D {
                name: "bar".to_string(),
                length: 144,
                kerf: 1,
                trim: 2,
                cost: 1.0,
                available: None,
            }],
            demands: (0..pieces)
                .map(|index| CutDemand1D {
                    name: format!("piece_{index}"),
                    length: 12 + ((index * 7) % 36) as u32,
                    quantity: 1 + (index % 3),
                })
                .collect(),
        };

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

    for count in [16_usize, 32, 64] {
        // Benchmark with kerf = 0 (pre-kerf-aware baseline) and kerf = 2
        // (table-saw-scale) so regressions introduced by kerf enforcement
        // are visible against the historical record.
        for kerf in [0_u32, 2] {
            // Benchmark with min_usable_side = 0 (baseline) and min_usable_side = 4
            // so regressions introduced by drop-filtering are visible separately.
            for min_usable_side in [0_u32, 4] {
                let problem = TwoDProblem {
                    sheets: vec![Sheet2D {
                        name: "sheet".to_string(),
                        width: 120,
                        height: 96,
                        cost: 1.0,
                        quantity: None,
                        kerf,
                        edge_kerf_relief: false,
                    }],
                    demands: (0..count)
                        .map(|index| RectDemand2D {
                            name: format!("panel_{index}"),
                            width: 10 + ((index * 5) % 28) as u32,
                            height: 8 + ((index * 11) % 20) as u32,
                            quantity: 1 + (index % 2),
                            can_rotate: index % 3 != 0,
                        })
                        .collect(),
                };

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

criterion_group!(benches, benchmark_one_d, benchmark_two_d, benchmark_three_d);
criterion_main!(benches);
