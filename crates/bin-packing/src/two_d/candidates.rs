//! Source-indexed rectangular layouts for downstream scoring.

use serde::{Deserialize, Serialize};

use super::{TwoDAlgorithm, TwoDOptions, TwoDProblem, TwoDSolution, solve_2d};
use crate::{BinPackingError, Result};

/// Solver output with source identity independent of display labels.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct IndexedSolution2D {
    /// Layouts and accounting in ordinary material order.
    pub solution: TwoDSolution,
    /// Source sheet type per layout.
    pub stock_indices: Vec<usize>,
    /// Source demand row per placement, grouped by layout.
    pub demand_indices: Vec<Vec<usize>>,
    /// Zero-based copy within the demand row, in canonical placement order.
    /// Copies within one row are interchangeable. Use separate rows for
    /// geometrically identical parts that have different requirements.
    pub copy_indices: Vec<Vec<usize>>,
    /// Demand row for each unplaced entry in the solution.
    pub unplaced_indices: Vec<usize>,
}

/// Solve once with unambiguous source indices, including repeated display names.
/// The solver works with temporary row identifiers, then restores original
/// names and the ordinary stable sheet ordering without repricing the stock.
///
/// # Errors
/// Propagates ordinary input and solve errors. Duplicate stock labels are
/// permitted because the returned source indices distinguish them.
pub fn solve_2d_indexed(problem: &TwoDProblem, options: TwoDOptions) -> Result<IndexedSolution2D> {
    problem.validate_source(true)?;
    problem.ensure_feasible_demands()?;
    restore_indices(problem, solve_2d(index_names(problem), options)?)
}

pub(super) fn index_names(problem: &TwoDProblem) -> TwoDProblem {
    let mut indexed = problem.clone();
    for (index, stock) in indexed.sheets.iter_mut().enumerate() {
        stock.name = index.to_string();
    }
    for (index, demand) in indexed.demands.iter_mut().enumerate() {
        demand.name = index.to_string();
    }
    indexed
}

pub(super) fn source(name: &str, len: usize) -> Result<usize> {
    name.parse::<usize>().ok().filter(|&i| i < len).ok_or_else(|| {
        BinPackingError::InvalidSolution { reason: "solver lost a source row".into() }
    })
}

pub(super) fn restore_indices(
    problem: &TwoDProblem,
    mut solution: TwoDSolution,
) -> Result<IndexedSolution2D> {
    let mut rows = Vec::with_capacity(solution.layouts.len());
    for mut layout in solution.layouts.drain(..) {
        let stock = source(&layout.sheet_name, problem.sheets.len())?;
        layout.sheet_name.clone_from(&problem.sheets[stock].name);
        let mut indices = Vec::with_capacity(layout.placements.len());
        for part in &mut layout.placements {
            let demand = source(&part.name, problem.demands.len())?;
            part.name.clone_from(&problem.demands[demand].name);
            indices.push(demand);
        }
        rows.push((layout, stock, indices));
    }
    rows.sort_by(|(a, _, _), (b, _, _)| {
        b.used_area.cmp(&a.used_area).then_with(|| a.sheet_name.cmp(&b.sheet_name))
    });
    let mut stock_indices = Vec::with_capacity(rows.len());
    let mut demand_indices = Vec::with_capacity(rows.len());
    let mut copy_indices = Vec::with_capacity(rows.len());
    let mut next = vec![0; problem.demands.len()];
    for (layout, stock, indices) in rows {
        solution.layouts.push(layout);
        stock_indices.push(stock);
        copy_indices.push(
            indices
                .iter()
                .map(|&d| {
                    let copy = next[d];
                    next[d] += 1;
                    copy
                })
                .collect(),
        );
        demand_indices.push(indices);
    }
    let mut unplaced_indices = Vec::with_capacity(solution.unplaced.len());
    for part in &mut solution.unplaced {
        let index = source(&part.name, problem.demands.len())?;
        part.name.clone_from(&problem.demands[index].name);
        next[index] += part.quantity;
        unplaced_indices.push(index);
    }
    if next.iter().zip(&problem.demands).any(|(&n, d)| n != d.quantity) {
        return Err(BinPackingError::InvalidSolution { reason: "source quantity mismatch".into() });
    }
    Ok(IndexedSolution2D {
        solution,
        stock_indices,
        demand_indices,
        copy_indices,
        unplaced_indices,
    })
}

/// Limits for a shortlist of complete, distinct layouts.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct CandidateOptions2D {
    /// Maximum number of top-level solves, including the baseline, from 1 to 12.
    pub max_solves: usize,
    /// Sheet ceiling. Defaults to the requested solver's use on a complete baseline.
    pub max_sheet_count: Option<usize>,
    /// Material price ceiling. Defaults to the complete baseline's material price.
    pub max_material_cost: Option<f64>,
    /// Total waste including gaps. Defaults to the complete baseline's waste.
    pub max_waste_area: Option<u64>,
}

impl Default for CandidateOptions2D {
    fn default() -> Self {
        Self { max_solves: 8, max_sheet_count: None, max_material_cost: None, max_waste_area: None }
    }
}

/// Collect distinct, fully placed alternatives in deterministic trial order.
/// Through 512 pieces, the requested solver goes first. Larger orders try
/// repeated bands where applicable, then horizontal and vertical shelves.
/// A guillotine requirement replaces incompatible
/// algorithms with Auto. With an incomplete baseline only explicit
/// ceilings apply. A missing seed means zero. Rank the returned layouts with
/// a caller-defined key. An empty result is not proof of infeasibility.
///
/// # Errors
/// Rejects invalid budgets or solver inputs. At most 1,048,576 pieces, 64 demand
/// rows, 32 stocks, 32 beam entries, 16 starts and 16 rotation types are
/// supported. A single solve may internally try multiple constructions.
pub fn solve_2d_candidates(
    problem: &TwoDProblem,
    options: TwoDOptions,
    limits: &CandidateOptions2D,
) -> Result<Vec<IndexedSolution2D>> {
    let mut result = Vec::new();
    visit(problem, options, limits, false, None, |layout| {
        result.push(layout);
        std::ops::ControlFlow::Continue(())
    })?;
    Ok(result)
}

/// Visit complete, distinct candidates including the surviving states of
/// the guillotine beam. Through-cut searches also reserve edge clearance
/// for a full blade pass and sample widths 4, 16
/// and 32 inside the solve limit. Break to stop before the next solve. Returns the
/// number of top-level trials attempted, including unsuccessful ones.
///
/// # Errors
/// Applies the same input and budget checks as [solve_2d_candidates].
pub fn visit_2d_candidates(
    problem: &TwoDProblem,
    options: TwoDOptions,
    limits: &CandidateOptions2D,
    visitor: impl FnMut(IndexedSolution2D) -> std::ops::ControlFlow<()>,
) -> Result<usize> {
    visit(problem, options, limits, true, None, visitor)
}

/// Rankable shortlist with a uniform-gap baseline and an optional second
/// trial using the actual clearances. Both count against the same budget.
/// Each layout reports the kerf used in its construction.
///
/// # Errors
/// As for [solve_2d_candidates], or a mismatched edge table.
pub fn solve_2d_clearance_candidates(
    problem: &TwoDProblem,
    options: TwoDOptions,
    limits: &CandidateOptions2D,
    gaps: &[super::spacing::Clearance2D],
) -> Result<Vec<IndexedSolution2D>> {
    if gaps.len() != problem.demands.len() {
        return Err(BinPackingError::InvalidConstraint {
            field: "clearances".into(),
            reason: "expected one per demand".into(),
        });
    }
    let largest =
        gaps.iter().map(|g| g.left.max(g.top).max(g.bottom).max(g.right)).max().unwrap_or(0);
    let mut baseline = problem.clone();
    for stock in &mut baseline.sheets {
        if largest > stock.kerf {
            stock.edge_kerf_relief = false;
            stock.kerf = largest;
        }
    }
    let narrow =
        baseline.sheets.iter().any(|s| u64::from(s.kerf) * 2 >= u64::from(s.width.min(s.height)));
    let mixed = narrow || gaps.iter().any(|&g| g != super::spacing::Clearance2D::uniform(largest));
    let mut result = Vec::new();
    visit(
        if narrow { problem } else { &baseline },
        options,
        limits,
        false,
        mixed.then_some((problem, gaps, narrow)),
        |layout| {
            result.push(layout);
            std::ops::ControlFlow::Continue(())
        },
    )?;
    Ok(result)
}

fn restore_finalists(
    problem: &TwoDProblem,
    finalists: impl IntoIterator<Item = TwoDSolution>,
) -> Result<Vec<IndexedSolution2D>> {
    finalists.into_iter().map(|s| restore_indices(problem, s)).collect()
}

// Inset the two high edges by a kerf so a narrow remaining strip cannot
// strand the last panel. Re-evaluate on the unmodified stock before ranking.
fn inset_trial(problem: &TwoDProblem, options: &TwoDOptions) -> Result<Option<IndexedSolution2D>> {
    let mut inset = problem.clone();
    for stock in &mut inset.sheets {
        if !stock.edge_kerf_relief {
            stock.width -= stock.kerf;
            stock.height -= stock.kerf;
        }
    }
    if inset.validate_source(true).is_err() || inset.ensure_feasible_demands().is_err() {
        return Ok(None);
    }
    let c = solve_2d_indexed(&inset, options.clone())?;
    if !c.solution.unplaced.is_empty() {
        return Ok(None);
    }
    let layouts = c
        .solution
        .layouts
        .into_iter()
        .zip(c.demand_indices)
        .zip(c.stock_indices)
        .map(|((l, rows), stock_index)| super::geometry::IndexedLayout2D {
            stock_index,
            placements: rows.into_iter().zip(l.placements).collect(),
        })
        .collect();
    let mut s =
        super::geometry::evaluate_layouts(&index_names(problem), layouts, options.min_usable_side)?;
    s.algorithm = "inset_guillotine".into();
    restore_indices(problem, s).map(Some)
}

enum Trial<'a> {
    Bulk(bool),
    Solve(TwoDAlgorithm, usize),
    Spaced(&'a TwoDProblem, &'a [super::spacing::Clearance2D]),
    Inset,
}

fn visit(
    problem: &TwoDProblem,
    mut options: TwoDOptions,
    limits: &CandidateOptions2D,
    include_beam: bool,
    spaced: Option<(&TwoDProblem, &[super::spacing::Clearance2D], bool)>,
    mut visitor: impl FnMut(IndexedSolution2D) -> std::ops::ControlFlow<()>,
) -> Result<usize> {
    if !(1..=12).contains(&limits.max_solves)
        || limits.max_material_cost.is_some_and(|c| !c.is_finite() || c < 0.0)
    {
        return Err(BinPackingError::InvalidConstraint {
            field: "candidates".into(),
            reason: "expected 1 to 12 solves and a finite nonnegative material budget".into(),
        });
    }
    problem.validate_source(true)?;
    let quantity = problem.demands.iter().map(|d| d.quantity).sum::<usize>();
    crate::check_expansion(quantity)?;
    let bulk = quantity > super::spacing::SWEEP_LIMIT;
    if problem.demands.len() > 64
        || problem.sheets.len() > 32
        || !(1..=32).contains(&options.beam_width)
        || !(1..=16).contains(&options.multistart_runs)
        || options.auto_rotation_search_max_types > 16
    {
        return Err(BinPackingError::Unsupported("candidate search limits exceeded".into()));
    }
    options.seed = Some(options.seed.unwrap_or(0));
    let mut max_sheets = limits.max_sheet_count;
    let mut max_cost = limits.max_material_cost;
    let mut max_waste = limits.max_waste_area;
    problem.ensure_feasible_demands()?;
    let mut seen = std::collections::BTreeSet::new();
    let mut attempted = 0;
    use TwoDAlgorithm::*;
    let general = [
        MaxRects,
        MaxRectsBestShortSideFit,
        MaxRectsBestLongSideFit,
        MaxRectsContactPoint,
        MaxRectsBottomLeft,
        Skyline,
        SkylineMinWaste,
        BestFitDecreasingHeight,
        MultiStart,
        RotationSearch,
    ];
    let slicing = [
        Guillotine,
        GuillotineBestShortSideFit,
        GuillotineBestLongSideFit,
        GuillotineShorterLeftoverAxis,
        GuillotineLongerLeftoverAxis,
        GuillotineMinAreaSplit,
        GuillotineMaxAreaSplit,
    ];
    // A non-slicing first trial would consume a solve but set no material ceilings.
    options.enforce_guillotine();
    let baseline = options.algorithm;
    let trials = general
        .into_iter()
        .filter(|_| !options.guillotine_required)
        .chain(slicing)
        .filter(|&a| a != baseline);
    let uniform = !spaced.is_some_and(|(_, _, narrow)| narrow);
    let width = options.beam_width;
    let inset = include_beam
        && options.guillotine_required
        && problem.sheets.iter().any(|s| s.kerf > 0 && !s.edge_kerf_relief);
    let alternate_widths = [4, 16, 32]
        .into_iter()
        .filter(|&w| include_beam && options.guillotine_required && w != width)
        .map(|w| Trial::Solve(Guillotine, w));
    let small = uniform
        .then_some(Trial::Solve(baseline, width))
        .into_iter()
        .chain(spaced.map(|(stock, gaps, _)| Trial::Spaced(stock, gaps)))
        .chain(inset.then_some(Trial::Inset))
        .chain(alternate_widths)
        .chain(trials.filter(|_| uniform).map(|a| Trial::Solve(a, width)));
    let large = uniform
        .then_some(Trial::Bulk(false))
        .into_iter()
        .chain(spaced.map(|(stock, gaps, _)| Trial::Spaced(stock, gaps)))
        .chain(uniform.then_some(Trial::Bulk(true)));
    for (pass, algorithm) in
        large.filter(|_| bulk).chain(small.filter(|_| !bulk)).take(limits.max_solves).enumerate()
    {
        attempted += 1;
        let variants = match algorithm {
            Trial::Bulk(vertical) => {
                let regular = if !vertical {
                    super::regular::candidate(&index_names(problem), &options)?
                } else {
                    None
                };
                let layout = if let Some((solution, _)) = regular {
                    Some(restore_indices(problem, solution)?)
                } else {
                    super::spacing::shelves(
                        problem,
                        &vec![Default::default(); problem.demands.len()],
                        options.min_usable_side,
                        vertical,
                    )?
                };
                layout.into_iter().collect()
            }
            Trial::Solve(algorithm, beam_width) => {
                let trial = TwoDOptions { algorithm, beam_width, ..options.clone() };
                if algorithm == Auto && limits.max_solves > 1 {
                    // The same bounded pattern search can find a second
                    // cover at the minimum stock count. Keep it available
                    // for downstream constraints and machine scoring.
                    let (best, alternative) =
                        super::solve_auto_finalists(index_names(problem), trial)?;
                    restore_finalists(problem, std::iter::once(best).chain(alternative))?
                } else if include_beam && algorithm == Guillotine {
                    let beam = super::guillotine::finalists(&index_names(problem), &trial)?;
                    restore_finalists(problem, beam)?
                } else {
                    vec![solve_2d_indexed(problem, trial)?]
                }
            }
            Trial::Inset => inset_trial(problem, &options)?.into_iter().collect(),
            Trial::Spaced(stock, gaps) => {
                super::spacing::solve_2d_spaced(stock, gaps, options.min_usable_side)?
                    .into_iter()
                    .collect()
            }
        };
        for (index, candidate) in variants.into_iter().enumerate() {
            let s = &candidate.solution;
            if !s.unplaced.is_empty() || (options.guillotine_required && !s.guillotine) {
                continue;
            }
            if pass == 0 && index == 0 {
                max_sheets.get_or_insert(s.sheet_count);
                max_cost.get_or_insert(s.total_cost);
                max_waste.get_or_insert(s.total_waste_area);
            }
            if max_sheets.is_some_and(|n| s.sheet_count > n)
                || max_waste.is_some_and(|area| s.total_waste_area > area)
                || max_cost.is_some_and(|price| s.total_cost > price)
            {
                continue;
            }
            let mut key: Vec<_> = s
                .layouts
                .iter()
                .zip(&candidate.demand_indices)
                .zip(&candidate.stock_indices)
                .map(|((layout, demands), &stock)| {
                    let mut parts: Vec<_> = layout
                        .placements
                        .iter()
                        .zip(demands)
                        .map(|(p, &row)| (row, p.x, p.y, p.width, p.height, p.rotated))
                        .collect();
                    parts.sort_unstable();
                    (stock, parts)
                })
                .collect();
            key.sort_unstable();
            if seen.insert(key) && visitor(candidate).is_break() {
                return Ok(attempted);
            }
        }
    }
    Ok(attempted)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::two_d::{RectDemand2D, Sheet2D};

    fn order() -> TwoDProblem {
        let stock = Sheet2D {
            name: "stock".into(),
            width: 10,
            height: 5,
            quantity: Some(1),
            cost: 2.5,
            kerf: 0,
            edge_kerf_relief: false,
        };
        let part = RectDemand2D {
            name: "part".into(),
            width: 5,
            height: 5,
            quantity: 2,
            can_rotate: false,
        };
        TwoDProblem { sheets: vec![stock.clone(), stock], demands: vec![part.clone(), part] }
    }

    #[test]
    fn bulk_regular_bands_restore_indices_on_a_partial_last_sheet() {
        let mut p = order();
        p.sheets.truncate(1);
        p.sheets[0].width = 100;
        p.sheets[0].height = 100;
        p.sheets[0].quantity = Some(2);
        p.demands.truncate(1);
        p.demands[0].quantity = 513;
        let layouts =
            solve_2d_candidates(&p, Default::default(), &Default::default()).expect("bands");
        let first = &layouts[0];
        assert_eq!(first.solution.algorithm, "regular_bands");
        assert_eq!(first.stock_indices, [0, 0]);
        assert_eq!(first.demand_indices[1], vec![0; 113]);
        assert_eq!(first.copy_indices[1], (400..513).collect::<Vec<_>>());
    }

    #[test]
    fn bulk_shortlists_keep_limits_inventory_and_clearance() {
        use super::super::spacing::{Clearance2D, separated};
        let mut p = order();
        p.sheets.truncate(1);
        p.sheets[0].width = 200;
        p.sheets[0].height = 200;
        p.sheets[0].kerf = 1;
        p.demands[0].quantity = 300;
        p.demands[1].quantity = 213;
        p.demands[1].can_rotate = true;
        p.demands[1].width = 3;
        let gaps = [Clearance2D { left: 1, right: 3, top: 2, bottom: 1 }, Clearance2D::uniform(1)];
        let solve = |p: &TwoDProblem, limits| {
            solve_2d_clearance_candidates(p, Default::default(), &limits, &gaps).expect("bulk")
        };
        let layouts = solve(
            &p,
            CandidateOptions2D {
                max_sheet_count: Some(1),
                max_material_cost: Some(2.5),
                max_waste_area: Some(40_000),
                ..Default::default()
            },
        );
        assert!(!layouts.is_empty());
        for c in layouts {
            let parts = &c.solution.layouts[0].placements;
            let rows = &c.demand_indices[0];
            assert_eq!(parts.len(), 513);
            assert_eq!(c.stock_indices, [0]);
            for (i, a) in parts.iter().enumerate() {
                assert!(a.x + a.width <= 200 && a.y + a.height <= 200);
                for (j, b) in parts[..i].iter().enumerate() {
                    assert!(separated(a, gaps[rows[i]], b, gaps[rows[j]], 1));
                }
            }
        }
        assert!(
            solve(&p, CandidateOptions2D { max_material_cost: Some(2.), ..Default::default() })
                .is_empty()
        );
        let attempted = visit_2d_candidates(&p, Default::default(), &Default::default(), |_| {
            std::ops::ControlFlow::Break(())
        })
        .expect("early stop");
        assert_eq!(attempted, 1);
        p.sheets[0].width = 30;
        assert!(solve(&p, Default::default()).is_empty());
    }

    #[test]
    #[ignore = "release scale check"]
    fn rectangular_order_scale() {
        for n in [100_000, 1_000_000] {
            let mut p = order();
            p.sheets.truncate(1);
            p.sheets[0].width = 500;
            p.sheets[0].height = 500;
            p.sheets[0].quantity = Some(n / 10_000);
            p.demands[0].quantity = n / 2;
            p.demands[1].quantity = n / 2;
            let start = std::time::Instant::now();
            let layouts = solve_2d_candidates(&p, Default::default(), &Default::default())
                .expect("bulk rectangles");
            eprintln!("{n} rectangular parts in {:?}", start.elapsed());
            assert!(!layouts.is_empty());
            for candidate in layouts {
                assert_eq!(candidate.solution.sheet_count, n / 10_000);
                let mut counts = [0; 2];
                for (&row, &copy) in candidate
                    .demand_indices
                    .iter()
                    .flatten()
                    .zip(candidate.copy_indices.iter().flatten())
                {
                    assert_eq!(copy, counts[row]);
                    counts[row] += 1;
                }
                assert_eq!(counts, [n / 2, n / 2]);
            }
        }
    }

    #[test]
    fn sheet_names_cannot_decide_a_fractional_material_cap() {
        let mut p = order();
        p.demands.truncate(1);
        p.demands[0].quantity = 6;
        p.sheets.truncate(1);
        assert!(p.material_cost(&[1]).is_err());
        p.sheets = vec![p.sheets[0].clone(); 3];
        assert!(p.material_cost(&[3]).is_err());
        for names in [["A", "B", "C"], ["C", "B", "A"]] {
            for ((sheet, name), cost) in p.sheets.iter_mut().zip(names).zip([0.1, 0.2, 0.3]) {
                sheet.name = name.into();
                sheet.cost = cost;
            }
            let mut limits = CandidateOptions2D {
                max_material_cost: Some(0.6),
                max_solves: 1,
                ..Default::default()
            };
            let solve = |l: &CandidateOptions2D| {
                solve_2d_candidates(&p, Default::default(), l).expect("priced stock")
            };
            let plans = solve(&limits);
            assert_eq!(plans.len(), 1);
            assert_eq!(plans[0].solution.total_cost, 0.6);
            limits.max_material_cost = Some(0.6_f64.next_down());
            assert!(solve(&limits).is_empty());
        }
    }

    #[test]
    fn size_and_effort_limits_apply_before_any_candidate_trial() {
        let base = order();
        let mut rows = base.clone();
        rows.demands = vec![base.demands[0].clone(); 65];
        let mut stocks = base.clone();
        stocks.sheets = vec![base.sheets[0].clone(); 33];
        let mut copies = base.clone();
        copies.demands[0].quantity = 1 << 20;
        for p in [rows, stocks, copies] {
            let gaps = vec![super::super::spacing::Clearance2D::default(); p.demands.len()];
            assert!(matches!(
                solve_2d_candidates(&p, Default::default(), &Default::default()),
                Err(BinPackingError::Unsupported(_))
            ));
            assert!(matches!(
                super::super::spacing::solve_2d_spaced(&p, &gaps, 0),
                Err(BinPackingError::InvalidConstraint { .. })
            ));
        }
        for opts in [
            TwoDOptions { beam_width: 33, ..Default::default() },
            TwoDOptions { multistart_runs: 17, ..Default::default() },
            TwoDOptions { auto_rotation_search_max_types: 17, ..Default::default() },
        ] {
            assert!(matches!(
                solve_2d_candidates(&base, opts, &Default::default()),
                Err(BinPackingError::Unsupported(_))
            ));
        }
        assert!(
            solve_2d_clearance_candidates(&base, Default::default(), &Default::default(), &[])
                .is_err()
        );
    }

    #[test]
    fn required_guillotine_has_a_slicing_baseline_even_with_one_trial() {
        use TwoDAlgorithm::*;
        let mut p = order();
        p.sheets[1].name = "second".into();
        for algorithm in [
            MaxRects,
            MaxRectsBestShortSideFit,
            MaxRectsBestLongSideFit,
            MaxRectsBottomLeft,
            MaxRectsContactPoint,
            Skyline,
            SkylineMinWaste,
            MultiStart,
            RotationSearch,
            FirstFitDecreasingHeight,
        ] {
            let options =
                TwoDOptions { algorithm, guillotine_required: true, ..Default::default() };
            let layouts = solve_2d_candidates(
                &p,
                options.clone(),
                &CandidateOptions2D { max_solves: 1, ..Default::default() },
            )
            .expect("valid order");
            assert_eq!(layouts.len(), 1, "{algorithm:?}");
            assert!(layouts[0].solution.guillotine);
            let direct = solve_2d(p.clone(), options).expect("direct solve");
            assert!(direct.guillotine, "{algorithm:?}");
            if algorithm == FirstFitDecreasingHeight {
                assert_eq!(direct.algorithm, "first_fit_decreasing_height");
                assert_eq!(layouts[0].solution.algorithm, direct.algorithm);
            }
        }
    }

    #[test]
    fn duplicate_names_and_partial_inventory_retain_copy_identity() {
        let mut p = order();
        let c = solve_2d_indexed(&p, Default::default()).expect("indexed");
        let mut stocks = c.stock_indices.clone();
        stocks.sort_unstable();
        assert_eq!(stocks, [0, 1]);
        let mut ids = c
            .demand_indices
            .iter()
            .flatten()
            .zip(c.copy_indices.iter().flatten())
            .map(|(&d, &i)| (d, i))
            .collect::<Vec<_>>();
        ids.sort_unstable();
        assert_eq!(ids, [(0, 0), (0, 1), (1, 0), (1, 1)]);
        assert!(
            c.solution
                .layouts
                .iter()
                .all(|l| l.sheet_name == "stock" && l.placements.iter().all(|p| p.name == "part"))
        );
        p.sheets.truncate(1);
        let short = solve_2d_indexed(&p, Default::default()).expect("partial");
        assert_eq!(short.unplaced_indices.len(), 2);
        assert!(
            solve_2d_candidates(&p, Default::default(), &Default::default())
                .expect("limited")
                .is_empty()
        );
    }

    #[test]
    fn shortlist_respects_limits_and_retains_material_baseline() {
        let p = order();
        let run = |limits| solve_2d_candidates(&p, Default::default(), &limits);
        let first = run(Default::default()).expect("candidates");
        assert_eq!(first, run(Default::default()).expect("repeat"));
        assert_eq!(
            first[0],
            solve_2d_indexed(&p, TwoDOptions { seed: Some(0), ..Default::default() })
                .expect("baseline")
        );
        for limits in [
            CandidateOptions2D { max_sheet_count: Some(1), ..Default::default() },
            CandidateOptions2D { max_material_cost: Some(4.), ..Default::default() },
        ] {
            assert!(run(limits).expect("limits").is_empty());
        }
        let mut larger = p.clone();
        larger.sheets[0].width += 1;
        let limits = CandidateOptions2D { max_waste_area: Some(0), ..Default::default() };
        assert!(
            solve_2d_candidates(&larger, Default::default(), &limits)
                .expect("waste cap")
                .is_empty()
        );
        assert!(run(CandidateOptions2D { max_solves: 0, ..Default::default() }).is_err());
        assert!(
            run(CandidateOptions2D { max_material_cost: Some(f64::NAN), ..Default::default() })
                .is_err()
        );
    }

    #[test]
    fn progressive_beam_stops_at_callback_and_respects_caps() {
        let mut p = order();
        p.sheets.truncate(1);
        p.sheets[0].height = 16;
        p.demands[0].quantity = 1;
        p.demands[1].quantity = 1;
        p.demands[1].can_rotate = true;
        p.sheets[0].width = 16;
        p.demands[1].width = 3;
        let options = TwoDOptions {
            algorithm: TwoDAlgorithm::Guillotine,
            guillotine_required: true,
            ..Default::default()
        };
        let mut layouts = Vec::new();
        let stop = visit_2d_candidates(&p, options.clone(), &Default::default(), |layout| {
            layouts.push(layout);
            std::ops::ControlFlow::Break(())
        })
        .expect("cancel");
        assert_eq!((stop, layouts.len()), (1, 1));
        let limits = CandidateOptions2D { max_solves: 1, ..Default::default() };
        let mut count = 0;
        visit_2d_candidates(&p, options.clone(), &limits, |layout| {
            assert!(layout.solution.guillotine && layout.solution.unplaced.is_empty());
            count += 1;
            std::ops::ControlFlow::Continue(())
        })
        .expect("beam");
        assert!(count > 1);
        let capped = CandidateOptions2D { max_waste_area: Some(0), ..limits };
        visit_2d_candidates(&p, options, &capped, |_| panic!("over budget")).expect("caps");
    }

    #[test]
    fn reserved_edge_still_charges_real_stock_and_does_not_exclude_full_width_parts() {
        let mut p = order();
        p.sheets.truncate(1);
        p.sheets[0].width = 19;
        p.sheets[0].height = 16;
        p.sheets[0].kerf = 2;
        let c = inset_trial(&p, &TwoDOptions { guillotine_required: true, ..Default::default() })
            .expect("solver")
            .expect("inset");
        assert_eq!((c.solution.layouts[0].width, c.solution.total_waste_area), (19, 204));
        p.demands[0].width = 19;
        assert!(inset_trial(&p, &Default::default()).expect("skip").is_none());
    }

    #[test]
    fn progressive_through_cuts_run_inset_and_alternate_widths() {
        let mut p = order();
        p.demands.truncate(1);
        p.demands[0].width = 4;
        p.demands[0].height = 3;
        p.sheets[0].kerf = 1;
        p.sheets[1].edge_kerf_relief = true;
        let mut options =
            TwoDOptions { beam_width: 4, guillotine_required: true, ..Default::default() };
        assert!(inset_trial(&p, &options).expect("inset").is_some());
        let limits = CandidateOptions2D { max_solves: 12, ..Default::default() };
        for required in [true, false] {
            options.guillotine_required = required;
            let mut visited = 0;
            let attempts = visit_2d_candidates(&p, options.clone(), &limits, |candidate| {
                assert!(!required || candidate.solution.guillotine);
                assert!(candidate.solution.unplaced.is_empty());
                visited += 1;
                std::ops::ControlFlow::Continue(())
            })
            .expect("search");
            assert!(attempts >= 6 && visited > 0);
        }
        p.sheets.truncate(1);
        p.demands[0].width = 5;
        assert!(inset_trial(&p, &options).expect("too few sheets").is_none());
        p.demands[0].width = 10;
        assert!(inset_trial(&p, &options).expect("too wide").is_none());
        p.sheets[0].height = 3;
        assert!(inset_trial(&p, &options).expect("too narrow after inset").is_none());
    }

    #[test]
    fn restoring_indices_rejects_lost_rows_and_missing_copies() {
        let p = order();
        let mut result = solve_2d(index_names(&p), TwoDOptions::default()).expect("fixture");
        let mut unknown = result.clone();
        unknown.layouts[0].sheet_name = "2".into();
        assert!(
            matches!(restore_finalists(&p, [result.clone(), unknown]),Err(BinPackingError::InvalidSolution {reason}) if reason == "solver lost a source row")
        );
        result.layouts[0].placements.pop();
        assert!(
            matches!(restore_indices(&p, result),Err(BinPackingError::InvalidSolution {reason}) if reason == "source quantity mismatch")
        );
    }

    #[test]
    fn clearance_search_propagates_invalid_trial_budgets() {
        let p = order();
        let limits = CandidateOptions2D { max_solves: 0, ..Default::default() };
        assert!(matches!(
            solve_2d_clearance_candidates(&p, Default::default(), &limits, &vec![Default::default(); p.demands.len()]),
            Err(BinPackingError::InvalidConstraint { field, .. }) if field == "candidates"
        ));
    }

    #[test]
    fn clearance_candidates_do_not_turn_clearance_into_edge_relief_overhang() {
        use super::super::spacing::Clearance2D;
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".into(),
                width: 20,
                height: 10,
                cost: 1.0,
                quantity: None,
                kerf: 0,
                edge_kerf_relief: true,
            }],
            demands: vec![RectDemand2D {
                name: "part".into(),
                width: 10,
                height: 10,
                quantity: 2,
                can_rotate: false,
            }],
        };
        let candidates = solve_2d_clearance_candidates(
            &problem,
            TwoDOptions::default(),
            &CandidateOptions2D::default(),
            &[Clearance2D::uniform(4)],
        )
        .expect("clearance candidates");
        assert!(!candidates.is_empty());
        for c in candidates {
            assert_eq!(c.solution.sheet_count, 2);
            for layout in &c.solution.layouts {
                for p in &layout.placements {
                    assert!(p.x + p.width <= 20 && p.y + p.height <= 10);
                }
            }
        }
    }

    #[test]
    fn clearance_candidates_keep_wider_kerf_and_filter_non_guillotine_spaced_layouts() {
        use super::super::spacing::Clearance2D;
        let kerfed = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".into(),
                width: 20,
                height: 10,
                cost: 1.0,
                quantity: None,
                kerf: 2,
                edge_kerf_relief: false,
            }],
            demands: vec![RectDemand2D {
                name: "part".into(),
                width: 8,
                height: 10,
                quantity: 2,
                can_rotate: false,
            }],
        };
        let kept = solve_2d_clearance_candidates(
            &kerfed,
            TwoDOptions::default(),
            &CandidateOptions2D { max_solves: 1, ..Default::default() },
            &[Clearance2D::uniform(1)],
        )
        .expect("wider stock kerf");
        assert_eq!(kept.len(), 1);
        assert_eq!(kept[0].solution.sheet_count, 1);

        let pinwheel = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".into(),
                width: 10,
                height: 10,
                cost: 1.0,
                quantity: None,
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: [(6, 4), (4, 6), (4, 6), (6, 4)]
                .into_iter()
                .enumerate()
                .map(|(i, (width, height))| RectDemand2D {
                    name: format!("p{i}"),
                    width,
                    height,
                    quantity: 1,
                    can_rotate: false,
                })
                .collect(),
        };
        let gaps = [
            Clearance2D { top: 1, ..Default::default() },
            Clearance2D::default(),
            Clearance2D::default(),
            Clearance2D::default(),
        ];
        let spaced = super::super::spacing::solve_2d_spaced(&pinwheel, &gaps, 0)
            .expect("spaced")
            .expect("pinwheel fits");
        assert!(spaced.solution.unplaced.is_empty());
        assert_eq!(spaced.solution.sheet_count, 1);
        assert!(!spaced.solution.guillotine);

        let filtered = solve_2d_clearance_candidates(
            &pinwheel,
            TwoDOptions { guillotine_required: true, ..Default::default() },
            &CandidateOptions2D { max_solves: 2, ..Default::default() },
            &gaps,
        )
        .expect("guillotine-filtered clearance candidates");
        assert!(!filtered.is_empty());
        assert!(filtered.iter().all(|c| c.solution.guillotine && c.solution.sheet_count == 2));
    }
}
