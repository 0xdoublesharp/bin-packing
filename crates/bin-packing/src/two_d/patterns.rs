//! Share the box slicing catalogue by lifting a sheet to unit depth.
use crate::slicing::{self, Part};

use super::{Placement2D, SolverMetrics2D, TwoDOptions, TwoDProblem, TwoDSolution, lower_bound_2d};

/// Try repeated parts only when a complete layout could still save sheets.
/// The two ordinary ensembles remain incumbents. In particular the pattern
/// catalogue cannot certify a count for the unrestricted packing problem.
pub(super) fn challenger(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    incumbent: Option<&TwoDSolution>,
) -> Option<TwoDSolution> {
    let [sheet] = problem.sheets.as_slice() else { return None };
    let rows = &problem.demands;
    if sheet.edge_kerf_relief
        || !(2..=slicing::MAX_TYPES).contains(&rows.len())
        || !(16..=4096).contains(&rows.iter().map(|d| d.quantity).sum::<usize>())
    {
        return None;
    }
    let mut limit = sheet.quantity.unwrap_or(usize::MAX);
    if let Some(best) = incumbent.filter(|s| s.unplaced.is_empty()) {
        limit = limit.min(best.sheet_count.saturating_sub(1));
    }
    let lower = lower_bound_2d(problem).ok()?;
    if limit < lower {
        return None;
    }

    // Padding both stock and parts on the trailing edges leaves no gap
    // at the outside wall. Rotation preserves depth, so disjoint boxes
    // must separate along x or y. Only slicing trees certify through-cuts.
    let k = sheet.kerf;
    let size = [sheet.width.checked_add(k)?, sheet.height.checked_add(k)?, 1];
    let mut parts = Vec::with_capacity(rows.len());
    for d in rows {
        let (w, h) = (d.width.checked_add(k)?, d.height.checked_add(k)?);
        let mut orientations = vec![([w, h, 1], false)];
        if d.can_rotate && w != h {
            orientations.push(([h, w, 1], true));
        }
        parts.push(Part { quantity: d.quantity, orientations });
    }
    let packing = slicing::pack(
        &parts,
        size,
        lower as u64,
        limit,
        !options.guillotine_required,
        |i, [x, y, _], rotated| {
            let d = &rows[i];
            let (width, height) = if rotated { (d.height, d.width) } else { (d.width, d.height) };
            Placement2D { name: d.name.clone(), x, y, width, height, rotated }
        },
    )?;
    let metrics = SolverMetrics2D {
        iterations: packing.layouts.len(),
        explored_states: packing.explored,
        notes: packing
            .sampled
            .map(|n| format!("sampled {n} slicing patterns"))
            .into_iter()
            .collect(),
    };
    TwoDSolution::from_layouts(
        if packing.interlocked { "interlocking_patterns" } else { "slicing_patterns" },
        !packing.interlocked,
        &problem.sheets,
        packing.layouts,
        Vec::new(),
        metrics,
        options.min_usable_side,
    )
    .ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::two_d::{
        RectDemand2D, Sheet2D, bounded_search::validate_solution, solve_2d, solve_auto_guillotine,
    };

    #[test]
    fn pinwheel_uses_the_padded_sheet_and_requires_free_placement() {
        // Four padded 4 × 6 parts encircle a 2 × 2 hole. Any first
        // through-cut leaves capacity for at most three parts.
        for k in [0, 1] {
            let p = TwoDProblem {
                sheets: vec![Sheet2D {
                    name: "sheet".into(),
                    width: 10 - k,
                    height: 10 - k,
                    kerf: k,
                    quantity: Some(4),
                    cost: 1.0,
                    edge_kerf_relief: false,
                }],
                demands: [(4, 6), (6, 4)]
                    .into_iter()
                    .map(|(w, h)| RectDemand2D {
                        name: w.to_string(),
                        width: w - k,
                        height: h - k,
                        quantity: 8,
                        can_rotate: false,
                    })
                    .collect(),
            };
            p.validate().expect("valid stock");
            let mut options = TwoDOptions::default();
            let layout = challenger(&p, &options, None).expect("four pinwheels");
            assert_eq!(layout.algorithm, "interlocking_patterns");
            assert_eq!(layout.sheet_count, 4);
            assert!(!layout.guillotine);
            validate_solution(&p, &layout).expect("kerf and orientation");
            options.guillotine_required = true;
            assert!(challenger(&p, &options, None).is_none());
        }
    }

    #[test]
    fn incomplete_last_pinwheel_still_reaches_the_sheet_bound() {
        // Nineteen pieces cannot split evenly over five sheets. The pattern
        // catalogue can omit the undemanded arm of the last pinwheel.
        let p = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "stock".into(),
                width: 10,
                height: 10,
                kerf: 0,
                cost: 1.,
                edge_kerf_relief: false,
                quantity: Some(5),
            }],
            demands: [(4, 6, 10), (6, 4, 9)]
                .into_iter()
                .map(|(width, height, quantity)| RectDemand2D {
                    name: width.to_string(),
                    width,
                    height,
                    quantity,
                    can_rotate: false,
                })
                .collect(),
        };
        let result = solve_2d(p.clone(), TwoDOptions { seed: Some(17), ..Default::default() })
            .expect("auto");
        assert_eq!(result.sheet_count, 5);
        assert!(result.unplaced.is_empty());
        validate_solution(&p, &result).expect("all nineteen parts");
    }

    #[test]
    fn sampled_catalogue_materializes_every_named_row() {
        // Eight labels across sixteen unit slots exceed the full Pareto
        // catalogue. The sampled fallback may omit surplus copies only.
        let p = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "stock".into(),
                width: 4,
                height: 4,
                kerf: 0,
                cost: 1.,
                edge_kerf_relief: false,
                quantity: None,
            }],
            demands: (0..8)
                .map(|i| RectDemand2D {
                    name: i.to_string(),
                    width: 1,
                    height: 1,
                    quantity: 2,
                    can_rotate: false,
                })
                .collect(),
        };
        let result = challenger(&p, &TwoDOptions::default(), None).expect("sampled witness");
        assert!(result.metrics.notes.iter().any(|n| n.starts_with("sampled ")));
        assert!(result.unplaced.is_empty());
        validate_solution(&p, &result).expect("each source quantity must be preserved");
    }

    #[test]
    fn unit_depth_cuts_save_a_sheet_and_keep_the_blade_gap() {
        for k in [0, 1, 2] {
            let mut p = TwoDProblem {
                sheets: vec![Sheet2D {
                    name: "sheet".into(),
                    width: 30 - k,
                    height: 24 - k,
                    kerf: k,
                    quantity: None,
                    cost: 1.0,
                    edge_kerf_relief: false,
                }],
                demands: [(19, 9, 11), (11, 16, 9), (10, 13, 13)]
                    .into_iter()
                    .enumerate()
                    .map(|(i, (w, h, quantity))| RectDemand2D {
                        name: i.to_string(),
                        width: w - k,
                        height: h - k,
                        quantity,
                        can_rotate: true,
                    })
                    .collect(),
            };
            let o = TwoDOptions { guillotine_required: true, seed: Some(13), ..Default::default() };
            let old = solve_auto_guillotine(&p, &o).expect("original ensemble");
            assert_eq!(old.sheet_count, 10);
            let pattern = challenger(&p, &o, Some(&old)).expect("unit-depth pattern");
            assert_eq!(pattern.algorithm, "slicing_patterns");
            assert_eq!(pattern.sheet_count, 9);
            validate_solution(&p, &pattern).expect("pattern geometry");
            crate::two_d::geometry::assert_slicing(&pattern);
            for required in [true, false] {
                let new =
                    solve_2d(p.clone(), TwoDOptions { guillotine_required: required, ..o.clone() })
                        .expect("auto");
                // The additional slicing search can win an unrestricted
                // tie by consolidating the offcuts of the same nine sheets.
                if !required && k < 2 {
                    assert_eq!(new.algorithm, "adaptive_spaces_2d");
                    assert_eq!(new.max_usable_drop_area, pattern.max_usable_drop_area);
                    assert!(
                        new.total_sum_sq_usable_drop_areas > pattern.total_sum_sq_usable_drop_areas
                    );
                } else {
                    assert_eq!(new.algorithm, "slicing_patterns");
                }
                assert!(!pattern.is_better_than(&new));
                assert!(new.guillotine && new.unplaced.is_empty());
                assert_eq!(new.sheet_count, 9);
                validate_solution(&p, &new).expect("orientation, inventory, kerf and geometry");
                crate::two_d::geometry::assert_slicing(&new);
                assert!(challenger(&p, &o, Some(&new)).is_none());
            }
            p.sheets[0].quantity = Some(9);
            let tight = solve_2d(p.clone(), o.clone()).expect("last sheet");
            assert!(tight.unplaced.is_empty());
            validate_solution(&p, &tight).expect("stock cap");
            p.sheets[0].quantity = Some(8);
            assert!(challenger(&p, &o, None).is_none());
            p.sheets[0].quantity = None;
            p.sheets[0].edge_kerf_relief = true;
            assert!(challenger(&p, &o, None).is_none());
        }
    }

    #[test]
    fn rotatable_squares_tile_without_an_extra_orientation() {
        let p = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "s".into(),
                width: 4,
                height: 4,
                kerf: 0,
                edge_kerf_relief: false,
                quantity: Some(1),
                cost: 1.,
            }],
            demands: ["a", "b"]
                .into_iter()
                .map(|name| RectDemand2D {
                    name: name.into(),
                    width: 1,
                    height: 1,
                    can_rotate: true,
                    quantity: 8,
                })
                .collect(),
        };
        let result = challenger(&p, &TwoDOptions::default(), None).expect("single sheet");
        validate_solution(&p, &result).expect("square placement");
        assert_eq!(result.sheet_count, 1);
        assert!(result.layouts[0].placements.iter().all(|p| !p.rotated));
    }
}
