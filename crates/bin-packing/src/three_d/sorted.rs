//! Volume-sorted FFD and BFD use the Extreme Points engine with different
//! policies for choosing between open bins.

use super::extreme_points::{BinPolicy, solve_volume_sorted};
use super::model::{ThreeDOptions, ThreeDProblem, ThreeDSolution};
use crate::Result;

/// Place each item in the first compatible open bin.
pub(super) fn solve_first_fit_decreasing_volume(
    problem: &ThreeDProblem,
    _options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    solve_volume_sorted(problem, BinPolicy::FirstFit, "first_fit_decreasing_volume")
}

/// Minimize remaining free volume across compatible open bins.
pub(super) fn solve_best_fit_decreasing_volume(
    problem: &ThreeDProblem,
    _options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    solve_volume_sorted(problem, BinPolicy::BestFit, "best_fit_decreasing_volume")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::three_d::model::{Bin3D, BoxDemand3D, RotationMask3D};

    fn problem_one_box() -> ThreeDProblem {
        ThreeDProblem {
            bins: vec![Bin3D {
                name: "b".into(),
                width: 10,
                height: 10,
                depth: 10,
                cost: 1.0,
                quantity: None,
            }],
            demands: vec![BoxDemand3D {
                name: "a".into(),
                width: 4,
                height: 4,
                depth: 4,
                quantity: 1,
                allowed_rotations: RotationMask3D::ALL,
            }],
        }
    }

    #[test]
    fn ffd_places_single_box_in_trivial_bin() {
        let solution =
            solve_first_fit_decreasing_volume(&problem_one_box(), &ThreeDOptions::default())
                .expect("solve ffd");
        assert!(solution.unplaced.is_empty());
        assert_eq!(solution.bin_count, 1);
        assert_eq!(solution.layouts[0].placements.len(), 1);
    }

    #[test]
    fn bfd_compares_remaining_capacity_across_different_bin_sizes() {
        let problem = ThreeDProblem {
            bins: [12, 6]
                .map(|width| Bin3D {
                    name: width.to_string(),
                    width,
                    height: 1,
                    depth: 1,
                    cost: 1.0,
                    quantity: None,
                })
                .to_vec(),
            demands: [9, 4, 2]
                .map(|width| BoxDemand3D {
                    name: width.to_string(),
                    width,
                    height: 1,
                    depth: 1,
                    quantity: 1,
                    allowed_rotations: RotationMask3D::XYZ,
                })
                .to_vec(),
        };
        let solution =
            solve_best_fit_decreasing_volume(&problem, &ThreeDOptions::default()).expect("bfd");
        let small = solution.layouts.iter().find(|bin| bin.width == 6).expect("small bin");
        assert_eq!(small.waste_volume, 0);
        assert_eq!(small.placements.len(), 2);
    }

    #[test]
    fn bfd_places_single_box_in_trivial_bin() {
        let solution =
            solve_best_fit_decreasing_volume(&problem_one_box(), &ThreeDOptions::default())
                .expect("solve bfd");
        assert!(solution.unplaced.is_empty());
        assert_eq!(solution.bin_count, 1);
        assert_eq!(solution.layouts[0].placements.len(), 1);
    }

    #[test]
    fn ffd_opens_multiple_bins_when_capacity_is_exceeded() {
        // Two 5x5x5 boxes cannot share a 5x5x5 bin — FFD must open two.
        let problem = ThreeDProblem {
            bins: vec![Bin3D {
                name: "b".into(),
                width: 5,
                height: 5,
                depth: 5,
                cost: 1.0,
                quantity: None,
            }],
            demands: vec![BoxDemand3D {
                name: "a".into(),
                width: 5,
                height: 5,
                depth: 5,
                quantity: 2,
                allowed_rotations: RotationMask3D::XYZ,
            }],
        };
        let solution = solve_first_fit_decreasing_volume(&problem, &ThreeDOptions::default())
            .expect("solve ffd");
        assert!(solution.unplaced.is_empty());
        assert_eq!(solution.bin_count, 2);
    }

    #[test]
    fn algorithm_names_match_wire_format() {
        let problem = problem_one_box();
        let ffd =
            solve_first_fit_decreasing_volume(&problem, &ThreeDOptions::default()).expect("ffd");
        let bfd =
            solve_best_fit_decreasing_volume(&problem, &ThreeDOptions::default()).expect("bfd");
        assert_eq!(ffd.algorithm, "first_fit_decreasing_volume");
        assert_eq!(bfd.algorithm, "best_fit_decreasing_volume");
        assert!(!ffd.guillotine);
        assert!(!bfd.guillotine);
    }

    #[test]
    fn bfd_is_at_least_as_good_as_ffd_on_hand_constructed_input() {
        // Hand-constructed workload: the FFD and BFD policies may differ
        // on which open bin absorbs each subsequent item. For a small
        // instance we can't guarantee a strict bin-count or waste gap,
        // so we fall back to the `is_better_than` comparator with a
        // tie allowance per the plan's contract.
        let problem = ThreeDProblem {
            bins: vec![Bin3D {
                name: "b".into(),
                width: 10,
                height: 10,
                depth: 10,
                cost: 1.0,
                quantity: None,
            }],
            demands: vec![
                BoxDemand3D {
                    name: "big".into(),
                    width: 10,
                    height: 10,
                    depth: 5,
                    quantity: 1,
                    allowed_rotations: RotationMask3D::XYZ,
                },
                BoxDemand3D {
                    name: "med".into(),
                    width: 10,
                    height: 5,
                    depth: 5,
                    quantity: 1,
                    allowed_rotations: RotationMask3D::XYZ,
                },
                BoxDemand3D {
                    name: "small".into(),
                    width: 10,
                    height: 5,
                    depth: 5,
                    quantity: 1,
                    allowed_rotations: RotationMask3D::XYZ,
                },
            ],
        };
        let ffd =
            solve_first_fit_decreasing_volume(&problem, &ThreeDOptions::default()).expect("ffd");
        let bfd =
            solve_best_fit_decreasing_volume(&problem, &ThreeDOptions::default()).expect("bfd");
        assert!(ffd.unplaced.is_empty());
        assert!(bfd.unplaced.is_empty());
        assert!(
            bfd.is_better_than(&ffd) || !ffd.is_better_than(&bfd),
            "BFD must be at least as good as FFD under the lex comparator"
        );
    }
}
