//! Fixed-work controls. The earlier Auto tests a uniform grid then all
//! eligible constructors. Only the stopping bound varies between the DFS runs.
use std::time::{Duration, Instant};

use super::*;
use crate::three_d::{
    Bin3D, BoxDemand3D, MAX_BIN_COUNT_3D, MAX_DIMENSION_3D, RotationMask3D, bounds, conditional,
    exact, extreme_points, hybrid,
};

fn problem(
    [width, height, depth]: [u32; 3],
    rows: &[([u32; 3], usize)],
    mask: RotationMask3D,
) -> ThreeDProblem {
    ThreeDProblem {
        bins: vec![Bin3D { name: "stock".into(), width, height, depth, quantity: None, cost: 1.0 }],
        demands: rows
            .iter()
            .enumerate()
            .map(|(i, &([width, height, depth], quantity))| BoxDemand3D {
                name: i.to_string(),
                width,
                height,
                depth,
                quantity,
                allowed_rotations: mask,
            })
            .collect(),
    }
}

fn random_jobs(mask: RotationMask3D) -> Vec<ThreeDProblem> {
    let mut seed = 0x937a_25f6u32;
    let mut draw = |n| {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        seed % n
    };
    (0..80)
        .map(|i| {
            let bin = [9 + draw(13), 9 + draw(13), 9 + draw(13)];
            let rows: Vec<_> = (0..(6 + i % 7))
                .map(|_| {
                    let shape = bin.map(|side| 1 + draw(side));
                    (shape, 1)
                })
                .collect();
            problem(bin, &rows, mask)
        })
        .collect()
}

// Verify the returned physical placement independently of solver state.
fn check(p: &ThreeDProblem, s: &ThreeDSolution) {
    assert!(s.unplaced.is_empty());
    assert_eq!(s.bin_count, s.layouts.len());
    let mut left: Vec<_> = p.demands.iter().map(|d| d.quantity).collect();
    for l in &s.layouts {
        let b = &p.bins[0];
        assert_eq!((l.width, l.height, l.depth), (b.width, b.height, b.depth));
        for (i, a) in l.placements.iter().enumerate() {
            let j = a.name.parse::<usize>().expect("source id");
            let d = &p.demands[j];
            assert!(d.allowed_rotations.contains(a.rotation));
            assert_eq!(a.rotation.apply(d.width, d.height, d.depth), (a.width, a.height, a.depth));
            left[j] = left[j].checked_sub(1).expect("duplicate");
            assert!(
                a.x + a.width <= b.width && a.y + a.height <= b.height && a.z + a.depth <= b.depth
            );
            for t in &l.placements[..i] {
                assert!(
                    a.x + a.width <= t.x
                        || t.x + t.width <= a.x
                        || a.y + a.height <= t.y
                        || t.y + t.height <= a.y
                        || a.z + a.depth <= t.z
                        || t.z + t.depth <= a.z
                );
            }
        }
    }
    assert!(left.iter().all(|&n| n == 0));
}

fn original(p: &ThreeDProblem, opts: &ThreeDOptions) -> Result<ThreeDSolution> {
    match regular_grid(p)?.0 {
        Some(s) => Ok(s),
        None => solve_portfolio::<false>(p, opts, Some(0)),
    }
}

// A separate control keeps the slabs and early exit, using only raw
// volume. This isolates the extra work saved by the conditional scale.
fn volume_only(p: &ThreeDProblem, opts: &ThreeDOptions) -> Result<ThreeDSolution> {
    if let Some(s) = regular_grid(p)?.0 {
        return Ok(s);
    }
    let b = &p.bins[0];
    let total: u64 =
        p.demands.iter().map(|d| volume_u64(d.width, d.height, d.depth) * d.quantity as u64).sum();
    let lower = total.div_ceil(volume_u64(b.width, b.height, b.depth));
    if let Some(s) = crate::three_d::slabs::mixed_slabs(p, lower)? {
        return Ok(s);
    }
    solve_portfolio::<false>(p, opts, Some(lower))
}

// Auto immediately before adding the product family. The candidate list,
// tie order, grid, slabs and conditional volume proof are identical.
fn conditional_only(p: &ThreeDProblem, opts: &ThreeDOptions) -> Result<ThreeDSolution> {
    let (grid, grid_bound) = regular_grid(p)?;
    if let Some(s) = grid {
        return Ok(s);
    }
    let lower = grid_bound.max(conditional::lower_bound(p));
    if let Some(s) = crate::three_d::slabs::mixed_slabs(p, lower)? {
        return Ok(s);
    }
    solve_portfolio::<false>(p, opts, Some(lower))
}

// Independent denominators k*C. Recompute every triple and rotation,
// without the common denominator, envelope, deduplication or early exits.
fn exhaustive_scales(p: &ThreeDProblem) -> (u64, u64) {
    fn numerator(edge: u32, capacity: u32, k: u128) -> u128 {
        let x = u128::from(edge);
        let c = u128::from(capacity);
        if k == 0 {
            x
        } else if ((k + 1) * x).is_multiple_of(c) {
            k * x
        } else {
            ((k + 1) * x / c) * c
        }
    }
    let b = &p.bins[0];
    let mut diagonal = 0;
    let mut best = 0;
    for i in 0..=8u128 {
        for j in 0..=8u128 {
            for k in 0..=8u128 {
                let capacity = u128::from(volume_u64(b.width, b.height, b.depth))
                    * i.max(1)
                    * j.max(1)
                    * k.max(1);
                let mut load = 0;
                for item in &p.demands {
                    let least = item
                        .allowed_rotations
                        .iter()
                        .map(|r| r.apply(item.width, item.height, item.depth))
                        .filter(|&(x, y, z)| x <= b.width && y <= b.height && z <= b.depth)
                        .map(|(x, y, z)| {
                            numerator(x, b.width, i)
                                * numerator(y, b.height, j)
                                * numerator(z, b.depth, k)
                        })
                        .min()
                        .expect("fitting rotation");
                    load += least * item.quantity as u128;
                }
                let count = load.div_ceil(capacity) as u64;
                if i == j && j == k {
                    diagonal = diagonal.max(count);
                }
                best = best.max(count);
            }
        }
    }
    (diagonal, best)
}

#[test]
fn one_rotation_must_serve_all_scale_coordinates() {
    let p =
        problem([8, 9, 10], &[([4, 5, 4], 1), ([6, 7, 3], 1), ([6, 9, 6], 1)], RotationMask3D::ALL);
    assert_eq!(exhaustive_scales(&p).1, 1);
    assert_eq!(conditional::lower_bound(&p), 1);
    assert_eq!(hybrid::strengthen::<true>(&p, 1, 2), 2);
    let sol = solve_auto(&p, &Default::default()).expect("joint proof");
    check(&p, &sol);
    assert!(sol.exact && sol.bin_count == 2);
}

#[test]
fn reflected_pairs_and_pinwheels_recover_the_last_bin_only_when_allowed() {
    let pairs = problem([14; 3], &[([2, 6, 8], 20), ([8, 4, 10], 50)], RotationMask3D::ALL);
    let wheel = problem(
        [21, 18, 24],
        &[([5, 11, 14], 30), ([9, 12, 10], 28), ([7, 13, 17], 37), ([10, 10, 8], 23)],
        RotationMask3D::ALL,
    );
    for (mut p, count) in [(pairs, 9), (wheel, 16)] {
        let mut opts = ThreeDOptions { seed: Some(0), ..Default::default() };
        let layout = solve_auto(&p, &opts).expect("unrestricted packing");
        check(&p, &layout);
        assert_eq!(layout.algorithm, "interlocking_patterns");
        assert_eq!(layout.bin_count, count);
        assert!(!layout.guillotine);
        opts.guillotine_required = true;
        let cuttable = solve_auto(&p, &opts).expect("through-cuts");
        check(&p, &cuttable);
        assert!(cuttable.guillotine);
        assert_ne!(cuttable.algorithm, "interlocking_patterns");
        p.bins[0].quantity = Some(count);
        assert!(crate::three_d::patterns::candidate(&p, 0, false).is_none());
        let tight = crate::three_d::patterns::candidate(&p, 0, true).expect("stock limit");
        check(&p, &tight);
        p.bins[0].quantity = Some(count - 1);
        assert!(crate::three_d::patterns::candidate(&p, 0, true).is_none());
    }
}

#[test]
fn integer_bin_contents_strengthen_the_global_volume_bound() {
    let p = problem([60, 40, 72], &[([36, 28, 24], 50), ([40, 32, 20], 60)], RotationMask3D::ALL);
    let global = exhaustive_scales(&p).1;
    assert!(global < 19);
    assert_eq!(hybrid::strengthen::<true>(&p, global, u64::MAX), 19);
    let layout = solve_auto(&p, &Default::default()).expect("matching packing");
    check(&p, &layout);
    assert!(layout.exact && layout.bin_count == 19);
}

#[test]
fn slicing_patterns_reconstruct_a_complete_mixed_order_and_respect_inventory() {
    let mut p = problem([10, 6, 16], &[([2, 6, 8], 20), ([8, 4, 10], 50)], RotationMask3D::ALL);
    let opts = ThreeDOptions { guillotine_required: true, seed: Some(0), ..Default::default() };
    p.bins[0].quantity = Some(25);
    let s = crate::three_d::patterns::candidate(&p, 0, false).expect("pattern");
    check(&p, &s);
    assert!(s.guillotine && !s.exact && s.bin_count == 25);
    let chosen = solve_auto(&p, &opts).expect("auto");
    check(&p, &chosen);
    assert!(chosen.guillotine && chosen.exact && chosen.bin_count == 25);
    p.bins[0].quantity = Some(24);
    assert!(crate::three_d::patterns::candidate(&p, 0, false).is_none());
}

#[test]
fn exchanges_and_mixed_cuts_work_at_the_stock_limit() {
    // In the first order the greedy mix needs 17 bins. In the second,
    // matching the same score on both sides of a cut needs three.
    for (mut p, count) in [
        (problem([60, 52, 64], &[([36, 28, 24], 50), ([40, 32, 20], 60)], RotationMask3D::ALL), 16),
        (problem([25, 21, 25], &[([7, 8, 3], 56), ([12, 11, 4], 28)], RotationMask3D::ALL), 2),
    ] {
        p.bins[0].quantity = Some(count);
        let s = crate::three_d::patterns::candidate(&p, 0, false).expect("complete exchange");
        check(&p, &s);
        assert_eq!(s.bin_count, count);
        assert!(s.guillotine && !s.exact);
        p.bins[0].quantity = Some(count - 1);
        assert!(crate::three_d::patterns::candidate(&p, 0, false).is_none());
    }
}

#[test]
fn patterns_trim_to_demand_across_masks_and_fall_back_at_limits() {
    for mask in [RotationMask3D::XYZ, RotationMask3D::UPRIGHT, RotationMask3D::ALL] {
        for i in 0..10 {
            let p =
                problem([6, 5, 4], &[([2, 2, 3], 11), ([3, 2, 2], 5 + i), ([1, 2, 3], 1)], mask);
            let sol = crate::three_d::patterns::candidate(&p, 0, false).expect("mixed demand");
            check(&p, &sol);
            assert!(sol.guillotine);
        }
    }
    let p =
        problem([MAX_DIMENSION_3D; 3], &[([1, 1, 1], 12), ([2, 2, 2], 12)], RotationMask3D::ALL);
    assert!(crate::three_d::patterns::candidate(&p, 0, false).is_none());
    let p = problem([80, 1, 1], &[([1, 1, 1], 12), ([2, 1, 1], 12)], RotationMask3D::XYZ);
    assert!(crate::three_d::patterns::candidate(&p, 0, false).is_none());
}

#[test]
fn envelope_pruning_matches_every_scale_product() {
    for mask in [RotationMask3D::XYZ, RotationMask3D::UPRIGHT, RotationMask3D::ALL] {
        for mut p in random_jobs(mask).into_iter().take(12) {
            for (i, demand) in p.demands.iter_mut().enumerate() {
                demand.quantity = 1 + i % 5;
            }
            let lower = conditional::lower_bound(&p);
            let expected = lower.max(exhaustive_scales(&p).1);
            assert_eq!(hybrid::strengthen::<false>(&p, lower, u64::MAX), expected);
            assert_eq!(hybrid::strengthen::<false>(&p, lower, expected), expected);
        }
    }
    // The unexpanded table must handle all 32 quantity bits even at
    // maximum dimensions. Every edge exceeds half of its axis.
    let mut p = problem(
        [MAX_DIMENSION_3D; 3],
        &[([MAX_DIMENSION_3D / 2 + 1; 3], u32::MAX as usize)],
        RotationMask3D::ALL,
    );
    assert_eq!(hybrid::strengthen::<false>(&p, 1, u64::MAX), u64::from(u32::MAX));
    for count in [MAX_BIN_COUNT_3D, MAX_BIN_COUNT_3D + 1] {
        p.demands[0].quantity = count;
        assert_eq!(hybrid::strengthen::<false>(&p, 1, u64::MAX), count as u64);
        assert_eq!(check_bin_count_cap(count - 1).is_ok(), count == MAX_BIN_COUNT_3D);
    }
}

#[test]
fn envelope_work_without_early_stopping() {
    for mask in [RotationMask3D::XYZ, RotationMask3D::ALL] {
        hybrid::take_probes();
        for p in random_jobs(mask) {
            let baseline = conditional::lower_bound(&p);
            let score = hybrid::strengthen::<false>(&p, baseline, u64::MAX);
            assert_eq!(score, baseline.max(exhaustive_scales(&p).1));
        }
        let probes = hybrid::take_probes();
        eprintln!("{mask:?} without early stopping: {probes:?}");
        assert_eq!(probes.searches, 80);
        // Count both kinds of probe. The raw volume diagonal is already known.
        assert!(probes.products + probes.envelopes < probes.searches * 728 / 4);
    }
}

#[test]
fn pointwise_maximum_is_never_a_bin_count_certificate() {
    // The boxes stack to 85. Maximizing separately gives 1 for the
    // 51-unit edge and at least 1/2 for the 34-unit edge, which would
    // incorrectly certify two bins if used as a lower bound.
    let p = problem([1, 100, 1], &[([1, 51, 1], 1), ([1, 34, 1], 1)], RotationMask3D::XYZ);
    assert_eq!(exhaustive_scales(&p), (1, 1));
    assert_eq!(hybrid::strengthen::<false>(&p, 1, u64::MAX), 1);
}

#[test]
fn hybrid_skips_multiple_stocks_and_caps_table_size() {
    let mut p = problem([10; 3], &[([6; 3], 1)], RotationMask3D::ALL);
    p.bins.push(p.bins[0].clone());
    assert_eq!(hybrid::strengthen::<false>(&p, 1, 2), 1);
    let p = problem([10; 3], &[([6; 3], 1); 513], RotationMask3D::ALL);
    let lower = conditional::lower_bound(&p);
    hybrid::take_probes();
    assert_eq!(hybrid::strengthen::<false>(&p, lower, u64::MAX), lower);
    assert_eq!(hybrid::take_probes().searches, 0);
}

#[test]
fn off_diagonal_products_close_a_rotation_gap_but_never_certify_shortage() {
    let mut p = random_jobs(RotationMask3D::ALL).swap_remove(42);
    assert_eq!(conditional::lower_bound(&p), 1);
    assert_eq!(exhaustive_scales(&p), (1, 2));
    let opts = ThreeDOptions { seed: Some(13), ..Default::default() };
    p.bins[0].quantity = Some(2);
    let s = solve_auto(&p, &opts).expect("two bins");
    check(&p, &s);
    assert!(s.exact && s.bin_count == 2 && s.lower_bound == Some(2.0));
    assert!(s.metrics.notes.iter().any(|n| n.starts_with("auto: tried 1 algorithm,")));

    p.bins[0].quantity = Some(1);
    let s = solve_auto(&p, &opts).expect("partial");
    assert!(!s.unplaced.is_empty() && !s.exact);
    assert_eq!(s.lower_bound, None);
}

#[test]
fn proof_shortcuts_keep_or_improve_the_original_ranking() {
    for mask in [RotationMask3D::XYZ, RotationMask3D::UPRIGHT, RotationMask3D::ALL] {
        for (i, p) in random_jobs(mask).into_iter().take(12).enumerate() {
            let opts = ThreeDOptions {
                guillotine_required: i % 2 == 0,
                multistart_runs: 0,
                seed: Some(13),
                ..Default::default()
            };
            let first = original(&p, &opts).expect("old portfolio");
            let before = conditional_only(&p, &opts).expect("conditional-only portfolio");
            let next = solve_auto(&p, &opts).expect("certified portfolio");
            check(&p, &next);
            assert!(!first.is_better_than(&next));
            assert_eq!(next.layouts, before.layouts);
            assert_eq!(next.algorithm, before.algorithm);
            assert!(next.lower_bound >= before.lower_bound);
            assert!(!before.exact || next.exact);
            assert!(conditional::lower_bound(&p) <= first.bin_count as u64);
            assert!(!opts.guillotine_required || next.guillotine);
        }
    }
}

fn batches() -> [(&'static str, Vec<ThreeDProblem>, bool); 4] {
    let pairs = (1..=8)
        .flat_map(|a| {
            (1..=10).map(move |b| problem([9; 3], &[([4; 3], a), ([3; 3], b)], RotationMask3D::XYZ))
        })
        .collect();
    let slabs =
        (1..=30).map(|q| problem([5, 6, 8], &[([3, 2, 4], q)], RotationMask3D::ALL)).collect();
    [
        ("two cube sizes", pairs, true),
        ("random fixed", random_jobs(RotationMask3D::XYZ), true),
        ("random rotatable", random_jobs(RotationMask3D::ALL), false),
        ("repeated", slabs, false),
    ]
}

#[test]
#[ignore = "compare in release mode with a single Rayon worker"]
fn hybrid_comparison() {
    assert_eq!(std::env::var("RAYON_NUM_THREADS").as_deref(), Ok("1"));
    let opts =
        ThreeDOptions { seed: Some(13), branch_and_bound_node_limit: 2000, ..Default::default() };
    let mut batch = [[Duration::ZERO; 7]; 2];
    let mut total = [0; 2];
    let mut bins = 0;
    let mut work = hybrid::Probes::default();
    hybrid::take_probes();
    for (label, inputs, _) in batches() {
        let mut times = [[Duration::ZERO; 7]; 2];
        let mut proofs = [0; 2];
        let mut probes = hybrid::Probes::default();
        for pass in 0..=7 {
            for (i, p) in inputs.iter().enumerate() {
                let mut run = |mode: usize, solve: SolverFn| {
                    let start = Instant::now();
                    let s = solve(p, &opts).expect("comparison solver");
                    let elapsed = start.elapsed();
                    if pass == 0 {
                        check(p, &s);
                        proofs[mode] += usize::from(s.exact);
                        total[mode] += usize::from(s.exact);
                    } else {
                        times[mode][pass - 1] += elapsed;
                        batch[mode][pass - 1] += elapsed;
                    }
                    s
                };
                let (before, after) = if (pass + i) % 2 == 0 {
                    (run(0, conditional_only), run(1, solve_auto))
                } else {
                    let after = run(1, solve_auto);
                    (run(0, conditional_only), after)
                };
                assert_eq!(before.layouts, after.layouts);
                assert_eq!(before.algorithm, after.algorithm);
                assert!(before.lower_bound <= after.lower_bound && (!before.exact || after.exact));
                if pass == 0 {
                    bins += after.bin_count;
                }
            }
            let measured = hybrid::take_probes();
            if pass == 0 {
                probes = measured;
                work.searches += probes.searches;
                work.products += probes.products;
                work.envelopes += probes.envelopes;
            } else {
                assert_eq!(measured, probes);
            }
        }
        for samples in &mut times {
            samples.sort_unstable();
        }
        eprintln!(
            "{label} conditional / hybrid proofs={proofs:?} medians={:?} {probes:?}",
            times.map(|t| t[3])
        );
    }
    eprintln!("conditional / hybrid samples={batch:?}");
    eprintln!(
        "per batch {work:?}, {} loads vs {} remaining products without pruning",
        work.products + work.envelopes,
        work.searches * 728
    );
    for samples in &mut batch {
        samples.sort_unstable();
    }
    eprintln!("identical layouts bins={bins} proofs={total:?} medians={:?}", batch.map(|t| t[3]));
}

#[test]
#[ignore = "measure Auto with one Rayon worker"]
fn auto_volume_timing() {
    assert_eq!(std::env::var("RAYON_NUM_THREADS").as_deref(), Ok("1"));
    let opts =
        ThreeDOptions { seed: Some(13), branch_and_bound_node_limit: 2000, ..Default::default() };
    let mut total = [Duration::ZERO; 5];
    for (label, inputs, _) in batches() {
        let mut results = Vec::new();
        let mut times = [Duration::ZERO; 5];
        for pass in 0..=5 {
            for (i, p) in inputs.iter().enumerate() {
                let start = Instant::now();
                let s = solve_auto(p, &opts).expect("Auto");
                let time = start.elapsed();
                check(p, &s);
                let result = (s.bin_count, s.exact);
                if pass == 0 {
                    results.push(result);
                } else {
                    assert_eq!(result, results[i]);
                    times[pass - 1] += time;
                    total[pass - 1] += time;
                }
            }
        }
        times.sort_unstable();
        let bins = results.iter().map(|r| r.0).sum::<usize>();
        let proofs = results.iter().filter(|r| r.1).count();
        eprintln!(
            "{label}: {bins} bins, {proofs}/{} certified, median {:?}",
            inputs.len(),
            times[2]
        );
    }
    total.sort_unstable();
    eprintln!("all 270: median {:?}", total[2]);
}

#[test]
#[ignore = "compare in release mode with a single Rayon worker"]
fn volume_comparison() {
    let only = std::env::var("PACKING_MEASURE").ok();
    if let Some(label) = &only {
        assert!(["old Auto", "Auto", "volume only", "conditional only"].contains(&label.as_str()));
    }
    assert_eq!(std::env::var("RAYON_NUM_THREADS").as_deref(), Ok("1"));
    let opts =
        ThreeDOptions { seed: Some(13), branch_and_bound_node_limit: 2000, ..Default::default() };
    for (label, inputs, branches) in batches() {
        let solvers: [(&str, SolverFn); 7] = [
            ("ExtremePoints", extreme_points::solve_extreme_points),
            ("old Auto", original),
            ("Auto", solve_auto),
            ("volume only", volume_only),
            ("conditional only", conditional_only),
            ("floor DFS", exact::floor_control),
            ("conditional DFS", exact::solve_branch_and_bound),
        ];
        let methods = if branches { 7 } else { 5 };
        let mut counts = [(0usize, 0usize, 0usize); 7];
        let mut times = [[Duration::ZERO; 5]; 7];
        let mut stronger = 0;
        let mut wins = 0;
        for pass in 0..=5 {
            for (i, p) in inputs.iter().enumerate() {
                let mut bins = [0; 7];
                for offset in 0..methods {
                    let m = (pass + i + offset) % methods;
                    if only.as_ref().is_some_and(|name| name != solvers[m].0) {
                        continue;
                    }
                    let now = Instant::now();
                    let s = solvers[m].1(p, &opts).expect("comparison solver");
                    let elapsed = now.elapsed();
                    bins[m] = s.bin_count;
                    if pass == 0 {
                        check(p, &s);
                        counts[m].0 += s.bin_count;
                        counts[m].1 += usize::from(s.exact);
                        counts[m].2 += s.metrics.branch_and_bound_nodes;
                    } else {
                        times[m][pass - 1] += elapsed;
                    }
                }
                if only.is_some() {
                    continue;
                }
                assert!(bins[2] <= bins[1] && bins[2] <= bins[3] && bins[6] <= bins[5]);
                assert_eq!(bins[2], bins[4]);
                if pass == 0 {
                    wins += usize::from(bins[2] < bins[1]);
                    if branches {
                        stronger +=
                            usize::from(bounds::geometric_lower_bound(p) > bounds::floor_bound(p));
                    }
                }
            }
        }
        if only.is_some() {
            continue;
        }
        eprintln!("{label} n={} stronger={stronger} wins={wins}", inputs.len());
        for ((solver, (bins, proofs, nodes)), mut runs) in
            solvers.into_iter().zip(counts).zip(times).take(methods)
        {
            runs.sort_unstable();
            eprintln!(
                "{} bins={bins} proofs={proofs} nodes={nodes} median={:?}",
                solver.0, runs[2]
            );
        }
    }
}
