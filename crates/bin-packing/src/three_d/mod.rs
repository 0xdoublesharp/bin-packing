//! Three-dimensional rectangular bin packing solvers.
//!
//! Provides Extreme Points (six scoring variants), Guillotine 3D beam search (seven
//! variants), horizontal layer-building (five inner-2D backends), Bischoff & Marriott
//! vertical wall-building, column / stack building, Deepest-Bottom-Left and DBLF,
//! volume-sorted FFD/BFD heuristics, Multi-start, GRASP, and Local Search
//! meta-strategies, plus a restricted Martello-Pisinger-Vigo branch-and-bound exact
//! backend.

mod auto;
mod blocks;
mod bounds;
mod column;
mod common;
mod conditional;
pub mod constrained;
mod dblf;
mod exact;
mod extreme_points;
mod grasp;
mod guillotine;
mod hybrid;
mod layer;
pub mod loading;
mod local_search;
mod model;
mod multi_start;
pub mod optimization;
pub(crate) mod patterns;
mod sections;
mod slabs;
mod sorted;
mod spaces;
mod wall;

pub use model::{
    Bin3D, BinLayout3D, BinRequirement3D, BoxDemand3D, MAX_BIN_COUNT_3D, MAX_DIMENSION_3D,
    Placement3D, Rotation3D, RotationMask3D, SolverMetrics3D, ThreeDAlgorithm, ThreeDOptions,
    ThreeDProblem, ThreeDSolution,
};

use crate::Result;

/// Solve a 3D rectangular bin packing problem using the requested algorithm.
///
/// Validates the problem and dispatches to the algorithm selected in `options`. Use
/// [`ThreeDAlgorithm::Auto`] to let the solver try several strategies and return the
/// best result.
///
/// The solver expands up to 1,048,576 requested copies. Larger inputs
/// return [`BinPackingError::Unsupported`](crate::BinPackingError::Unsupported).
///
/// # Errors
///
/// Returns [`BinPackingError::InvalidInput`](crate::BinPackingError::InvalidInput) for
/// malformed problems and
/// [`BinPackingError::Infeasible3D`](crate::BinPackingError::Infeasible3D) when at
/// least one demand cannot fit any declared bin in any allowed rotation.
pub fn solve_3d(problem: ThreeDProblem, options: ThreeDOptions) -> Result<ThreeDSolution> {
    problem.validate()?;
    problem.ensure_feasible_demands()?;
    crate::check_expansion(problem.demands.iter().map(|d| d.quantity).sum())?;
    let mut solution = solve_3d_core(&problem, &options)?;

    if problem.bins.iter().any(|bin| bin.quantity.is_some()) {
        let (required_counts, note) = estimate_required_bin_counts(&problem, &options, &solution);
        set_bin_requirements(&mut solution, &problem.bins, &required_counts);
        solution.metrics.notes.push(note);
    }

    Ok(solution)
}

/// Solve using the selected algorithm, then try seeded joint target-bin repair.
///
/// This opt-in heuristic destroys a target bin and repacks its contents jointly
/// with up to three destination bins. Equal-quality exploratory rearrangements
/// are allowed; the returned incumbent never ranks worse than the ordinary solve.
/// Existing bin instances and allowed rotations are preserved. Guillotine-required
/// problems skip repair because arbitrary extreme-point layouts cannot certify
/// guillotine cuts.
///
/// Repair tries at most `min(multistart_runs, 32) * min(improvement_rounds, 32)`
/// neighborhoods, with at least one start when rounds are nonzero. Neighborhoods
/// containing more than 48 items are skipped. Each neighborhood attempts at most
/// two greedy repacks, with at most four bins and six orientations per item.
/// These caps bound the extra work independently of user option magnitudes.
///
/// # Errors
///
/// Returns the same validation, feasibility, and algorithm errors as [`solve_3d`].
pub fn solve_3d_repaired(problem: ThreeDProblem, options: ThreeDOptions) -> Result<ThreeDSolution> {
    let initial = solve_3d(problem.clone(), options.clone())?;
    if problem.bins.len() == 1 && initial.unplaced.is_empty() && initial.exact {
        return Ok(initial);
    }
    let mut required_counts: Vec<_> =
        initial.bin_requirements.iter().map(|requirement| requirement.required_quantity).collect();
    let mut repaired = local_search::repair_target_bins(initial, &problem, &options);
    if !required_counts.is_empty() {
        if problem.bins.len() == 1 && repaired.unplaced.is_empty() {
            required_counts[0] = required_counts[0].min(repaired.bin_count);
        }
        set_bin_requirements(&mut repaired, &problem.bins, &required_counts);
    }
    Ok(repaired)
}

fn solve_3d_core(problem: &ThreeDProblem, options: &ThreeDOptions) -> Result<ThreeDSolution> {
    match options.algorithm {
        ThreeDAlgorithm::ExtremePoints => extreme_points::solve_extreme_points(problem, options),
        ThreeDAlgorithm::ExtremePointsResidualSpace => {
            extreme_points::solve_extreme_points_residual_space(problem, options)
        }
        ThreeDAlgorithm::ExtremePointsFreeVolume => {
            extreme_points::solve_extreme_points_free_volume(problem, options)
        }
        ThreeDAlgorithm::ExtremePointsBottomLeftBack => {
            extreme_points::solve_extreme_points_bottom_left_back(problem, options)
        }
        ThreeDAlgorithm::ExtremePointsContactPoint => {
            extreme_points::solve_extreme_points_contact_point(problem, options)
        }
        ThreeDAlgorithm::ExtremePointsEuclidean => {
            extreme_points::solve_extreme_points_euclidean(problem, options)
        }
        ThreeDAlgorithm::Guillotine3D => guillotine::solve_guillotine_3d(problem, options),
        ThreeDAlgorithm::Guillotine3DBestShortSideFit => {
            guillotine::solve_guillotine_3d_best_short_side_fit(problem, options)
        }
        ThreeDAlgorithm::Guillotine3DBestLongSideFit => {
            guillotine::solve_guillotine_3d_best_long_side_fit(problem, options)
        }
        ThreeDAlgorithm::Guillotine3DShorterLeftoverAxis => {
            guillotine::solve_guillotine_3d_shorter_leftover_axis(problem, options)
        }
        ThreeDAlgorithm::Guillotine3DLongerLeftoverAxis => {
            guillotine::solve_guillotine_3d_longer_leftover_axis(problem, options)
        }
        ThreeDAlgorithm::Guillotine3DMinVolumeSplit => {
            guillotine::solve_guillotine_3d_min_volume_split(problem, options)
        }
        ThreeDAlgorithm::Guillotine3DMaxVolumeSplit => {
            guillotine::solve_guillotine_3d_max_volume_split(problem, options)
        }
        ThreeDAlgorithm::LayerBuilding => layer::solve_layer_building(problem, options),
        ThreeDAlgorithm::LayerBuildingMaxRects => {
            layer::solve_layer_building_max_rects(problem, options)
        }
        ThreeDAlgorithm::LayerBuildingSkyline => {
            layer::solve_layer_building_skyline(problem, options)
        }
        ThreeDAlgorithm::LayerBuildingGuillotine => {
            layer::solve_layer_building_guillotine(problem, options)
        }
        ThreeDAlgorithm::LayerBuildingShelf => layer::solve_layer_building_shelf(problem, options),
        ThreeDAlgorithm::DeepestBottomLeft => dblf::solve_deepest_bottom_left(problem, options),
        ThreeDAlgorithm::DeepestBottomLeftFill => {
            dblf::solve_deepest_bottom_left_fill(problem, options)
        }
        ThreeDAlgorithm::BranchAndBound => exact::solve_branch_and_bound(problem, options),
        ThreeDAlgorithm::WallBuilding => wall::solve_wall_building(problem, options),
        ThreeDAlgorithm::ColumnBuilding => column::solve_column_building(problem, options),
        ThreeDAlgorithm::MultiStart => multi_start::solve_multi_start(problem, options),
        ThreeDAlgorithm::Grasp => grasp::solve_grasp(problem, options),
        ThreeDAlgorithm::LocalSearch => local_search::solve_local_search(problem, options),
        ThreeDAlgorithm::FirstFitDecreasingVolume => {
            sorted::solve_first_fit_decreasing_volume(problem, options)
        }
        ThreeDAlgorithm::BestFitDecreasingVolume => {
            sorted::solve_best_fit_decreasing_volume(problem, options)
        }
        ThreeDAlgorithm::Auto => auto::solve_auto(problem, options),
    }
}

fn estimate_required_bin_counts(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
    solution: &ThreeDSolution,
) -> (Vec<usize>, String) {
    if problem.bins.len() == 1 && solution.unplaced.is_empty() && solution.exact {
        return (
            vec![solution.bin_count],
            "bin requirements certified from exact single-stock solution".to_string(),
        );
    }

    let mut relaxed_problem = problem.clone();
    for bin in &mut relaxed_problem.bins {
        bin.quantity = None;
    }

    let relaxed_options = ThreeDOptions { algorithm: ThreeDAlgorithm::Auto, ..options.clone() };
    match solve_3d_core(&relaxed_problem, &relaxed_options) {
        Ok(relaxed_solution) => (
            count_layouts_by_bin(&relaxed_problem.bins, &relaxed_solution.layouts),
            "bin requirements estimated from a relaxed-inventory auto solve".to_string(),
        ),
        Err(err) => (
            count_layouts_by_bin(&problem.bins, &solution.layouts),
            format!(
                "bin requirements fell back to used counts after relaxed-inventory auto solve was unsupported: {err}"
            ),
        ),
    }
}

fn set_bin_requirements(solution: &mut ThreeDSolution, bins: &[Bin3D], required_counts: &[usize]) {
    let used_counts = count_layouts_by_bin(bins, &solution.layouts);
    solution.bin_requirements = bins
        .iter()
        .enumerate()
        .map(|(index, bin)| {
            let used_quantity = *used_counts.get(index).unwrap_or(&0);
            let required_quantity = *required_counts.get(index).unwrap_or(&used_quantity);
            let additional_quantity_needed = bin
                .quantity
                .map(|available| required_quantity.saturating_sub(available))
                .unwrap_or(0);

            BinRequirement3D {
                bin_name: bin.name.clone(),
                bin_width: bin.width,
                bin_height: bin.height,
                bin_depth: bin.depth,
                cost: bin.cost,
                available_quantity: bin.quantity,
                used_quantity,
                required_quantity,
                additional_quantity_needed,
            }
        })
        .collect();
}

fn count_layouts_by_bin(bins: &[Bin3D], layouts: &[BinLayout3D]) -> Vec<usize> {
    let mut counts = vec![0_usize; bins.len()];
    for layout in layouts {
        if let Some(index) = bins.iter().position(|bin| {
            bin.name == layout.bin_name
                && bin.width == layout.width
                && bin.height == layout.height
                && bin.depth == layout.depth
                && bin.cost == layout.cost
        }) {
            counts[index] = counts[index].saturating_add(1);
        }
    }
    counts
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn capped_solve_falls_back_when_relaxed_requirement_estimate_is_unsupported() {
        let problem = ThreeDProblem {
            bins: vec![Bin3D {
                name: "max_cost".into(),
                width: 2,
                height: 2,
                depth: 2,
                cost: f64::MAX,
                quantity: Some(1),
            }],
            demands: vec![BoxDemand3D {
                name: "cube".into(),
                width: 2,
                height: 2,
                depth: 2,
                quantity: 2,
                allowed_rotations: RotationMask3D::XYZ,
            }],
        };
        let solution = solve_3d(problem, ThreeDOptions::default())
            .expect("capped solve should succeed even when relaxed auto overflows cost");
        assert_eq!(solution.bin_count, 1);
        assert_eq!(solution.unplaced.len(), 1);
        assert_eq!(solution.bin_requirements.len(), 1);
        assert_eq!(solution.bin_requirements[0].used_quantity, 1);
        assert_eq!(solution.bin_requirements[0].required_quantity, 1);
        assert!(
            solution.metrics.notes.iter().any(|note| note.contains("fell back to used counts"))
        );
    }

    #[test]
    fn exact_single_stock_solve_short_circuits_requirements_and_repair() {
        let problem = ThreeDProblem {
            bins: vec![Bin3D {
                name: "stock".into(),
                width: 4,
                height: 4,
                depth: 4,
                cost: 1.0,
                quantity: Some(4),
            }],
            demands: vec![BoxDemand3D {
                name: "cube".into(),
                width: 2,
                height: 2,
                depth: 2,
                quantity: 16,
                allowed_rotations: RotationMask3D::XYZ,
            }],
        };
        let solution = solve_3d_repaired(problem, ThreeDOptions::default()).expect("exact solve");
        assert!(solution.exact);
        assert_eq!(solution.bin_count, 2);
        assert!(solution.unplaced.is_empty());
        assert_eq!(solution.bin_requirements[0].required_quantity, 2);
        assert!(solution.metrics.notes.iter().any(|note| note.contains("certified from exact")));
        assert!(!solution.metrics.notes.iter().any(|note| note.contains("joint_repair:")));
    }

    #[test]
    fn repaired_single_stock_reconciles_required_quantity_with_used_quantity() {
        let problem = ThreeDProblem {
            bins: vec![Bin3D {
                name: "strip".into(),
                width: 10,
                height: 1,
                depth: 1,
                cost: 1.0,
                quantity: Some(4),
            }],
            demands: [6, 5, 3, 2]
                .into_iter()
                .map(|width| BoxDemand3D {
                    name: format!("b{width}"),
                    width,
                    height: 1,
                    depth: 1,
                    quantity: if width == 2 { 3 } else { 1 },
                    allowed_rotations: RotationMask3D::XYZ,
                })
                .collect(),
        };
        let options = ThreeDOptions {
            algorithm: ThreeDAlgorithm::FirstFitDecreasingVolume,
            multistart_runs: 4,
            improvement_rounds: 8,
            seed: Some(7),
            ..ThreeDOptions::default()
        };
        let repaired = solve_3d_repaired(problem, options).expect("repaired");
        assert!(repaired.unplaced.is_empty());
        assert_eq!(repaired.bin_count, 2);
        assert_eq!(repaired.bin_requirements[0].used_quantity, 2);
        assert!(repaired.bin_requirements[0].required_quantity <= 2);
    }
}
