//! Independent validation in physical units, without occupancy masks.

use std::collections::HashSet;

use super::super::TwoDProblem;
use super::search::IndexedPlacement;

/// Check exact indexed demand multiplicity, orientation, physical containment
/// and pairwise separation independently of normalized search occupancy.
/// O(placements² + demands), with O(placements) identity storage.
pub(super) fn check_candidate(
    problem: &TwoDProblem,
    placements: &[IndexedPlacement],
    sheet_count: usize,
) -> bool {
    if problem.sheets.len() != 1
        || placements.len() != problem.demands.iter().map(|d| d.quantity).sum::<usize>()
    {
        return false;
    }
    let sheet = &problem.sheets[0];
    let mut identities = HashSet::new();
    for (index, placement) in placements.iter().enumerate() {
        let Some(demand) = problem.demands.get(placement.demand_index) else {
            return false;
        };
        if placement.instance_index >= demand.quantity
            || placement.sheet_index >= sheet_count
            || !identities.insert((placement.demand_index, placement.instance_index))
            || (placement.rotated && !demand.can_rotate)
        {
            return false;
        }
        let dimensions = if placement.rotated {
            (demand.height, demand.width)
        } else {
            (demand.width, demand.height)
        };
        if (placement.width, placement.height) != dimensions
            || u64::from(placement.x) + u64::from(placement.width) > u64::from(sheet.width)
            || u64::from(placement.y) + u64::from(placement.height) > u64::from(sheet.height)
        {
            return false;
        }
        for other in &placements[..index] {
            if placement.sheet_index == other.sheet_index
                && u64::from(placement.x) < u64::from(other.x) + u64::from(other.width)
                && u64::from(other.x) < u64::from(placement.x) + u64::from(placement.width)
                && u64::from(placement.y) < u64::from(other.y) + u64::from(other.height)
                && u64::from(other.y) < u64::from(placement.y) + u64::from(placement.height)
            {
                return false;
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::super::search::IndexedPlacement;
    use super::*;
    use crate::two_d::{RectDemand2D, Sheet2D, TwoDProblem};

    fn input() -> TwoDProblem {
        TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".into(),
                width: 4,
                height: 4,
                cost: 1.0,
                quantity: None,
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![
                RectDemand2D {
                    name: "same".into(),
                    width: 2,
                    height: 1,
                    quantity: 2,
                    can_rotate: false,
                },
                RectDemand2D {
                    name: "same".into(),
                    width: 1,
                    height: 2,
                    quantity: 1,
                    can_rotate: true,
                },
            ],
        }
    }
    fn valid() -> Vec<IndexedPlacement> {
        vec![
            IndexedPlacement {
                demand_index: 0,
                instance_index: 0,
                sheet_index: 0,
                x: 0,
                y: 0,
                width: 2,
                height: 1,
                rotated: false,
            },
            IndexedPlacement {
                demand_index: 0,
                instance_index: 1,
                sheet_index: 0,
                x: 2,
                y: 0,
                width: 2,
                height: 1,
                rotated: false,
            },
            IndexedPlacement {
                demand_index: 1,
                instance_index: 0,
                sheet_index: 0,
                x: 0,
                y: 1,
                width: 2,
                height: 1,
                rotated: true,
            },
        ]
    }
    #[test]
    fn refinement_only_materializes_valid_and_representable_candidates() {
        let mut p = input();
        let metrics =
            crate::two_d::SolverMetrics2D { iterations: 1, explored_states: 3, notes: vec![] };
        let mut placements = valid();
        placements[1].sheet_index = 1;
        assert!(
            super::super::materialize_candidate(&p, placements.clone(), 1, metrics.clone(), 0)
                .expect("out-of-bounds placement must be discarded")
                .is_none()
        );
        p.sheets[0].cost = f64::MAX;
        assert!(matches!(
            super::super::materialize_candidate(&p, placements, 2, metrics, 0),
            Err(crate::BinPackingError::Unsupported(reason)) if reason.contains("total sheet cost")
        ));
    }

    #[test]
    fn checks_complete_indexed_candidates_and_rejects_corruption() {
        assert!(check_candidate(&input(), &valid(), 1));
        for change in 0..10 {
            let mut placements = valid();
            match change {
                0 => placements[1].instance_index = 0,
                1 => placements[1].instance_index = 2,
                2 => placements[1].demand_index = 1,
                3 => placements[1].sheet_index = 1,
                4 => placements[1].width = 1,
                5 => placements[1].rotated = true,
                6 => placements[1].x = u32::MAX,
                7 => placements[1].y = 4,
                8 => placements[1].x = 1,
                _ => {
                    assert!(placements.pop().is_some());
                }
            }
            assert!(!check_candidate(&input(), &placements, 1), "corruption {change}");
        }
    }

    #[test]
    fn coincident_placements_on_different_sheets_and_out_of_range_sources() {
        let mut p = input();
        let mut placements = valid();
        placements[1].sheet_index = 1;
        placements[1].x = 0;
        assert!(check_candidate(&p, &placements, 2));
        placements[1].demand_index = usize::MAX;
        assert!(!check_candidate(&p, &placements, 2));
        p.sheets.push(p.sheets[0].clone());
        assert!(!check_candidate(&p, &valid(), 1));
    }

    #[test]
    fn height_alone_can_exceed_the_normalized_grid_limit() {
        let mut p = input();
        p.sheets[0].height = 33;
        let result = super::super::solve_2d_grid_refined(p, Default::default(), Default::default())
            .expect("baseline");
        assert_eq!(
            result.refinement.skip_reason,
            Some(super::super::RefinementSkipReason2D::GridTooLarge)
        );
    }
}
