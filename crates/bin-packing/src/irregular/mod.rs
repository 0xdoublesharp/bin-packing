//! Native rigid irregular nesting with holes, curved contours and source transforms.
//!
//! # Choosing a search
//!
//! Use [`solve_irregular`] for sheets and rolls. One job accepts up to 10,000
//! demand rows and 1,000,000 copies, with up to 10,000 placements per sheet.
//! Each placement identifies its demand by row. Reflect the original local X
//! coordinate if requested, rotate about the origin, then add the translation.
//! Keep the original contours for drawing. Curves are approximated for search.
//!
//! Up to 64 copies, the solver tries contacts and a bounded beam search.
//! Above that it uses a spatial index, reusing complete patterns on identical
//! sheets while inventory and remaining demand allow. An open dimension
//! requires one stock type and limits the result to one sheet. For a roll,
//! supply the largest rectangle available and minimize the length along X
//! or Y. The search cannot extend past that rectangle.
//!
//! A larger [`IrregularOptions::max_states`] lets the solver try additional
//! orientations and slide complementary edges together. On defect-free
//! rectangular single-axis strips ([`IrregularObjective::OpenDimensionX`] or
//! [`IrregularObjective::OpenDimensionY`], not
//! [`IrregularObjective::OpenDimensionXY`]) with 65–128 copies, relocation can
//! shorten an existing layout when `max_states >= count * count` (with
//! remaining budget). It requires non-circular parts, at most 32 orientations
//! across rows, one component per part, and at most 64 prepared coordinates per
//! orientation. A bounded cache can further restrict which positions are tried.
//! Each improvement must pass the original geometry checks.
//!
//! # Quote a fixed-height roll
//!
//! ```
//! use bin_packing::irregular::*;
//! # fn main() -> std::result::Result<(), Box<dyn std::error::Error>> {
//! let job: IrregularProblem = serde_json::from_value(serde_json::json!({
//!     "bins": [{"name": "roll", "quantity": 1, "shape": {"components": [{
//!         "exterior": {"kind": "polygon", "vertices": [
//!             {"x":0,"y":0}, {"x":1000,"y":0}, {"x":1000,"y":40}, {"x":0,"y":40}
//!         ]}
//!     }]}}],
//!     "demands": [{"name": "gusset", "quantity": 80,
//!         "allowed_rotations": [{"start":0,"end":0}, {"start":180,"end":180}],
//!         "shape": {"components": [{"exterior": {"kind":"polygon","vertices":[
//!             {"x":0,"y":0}, {"x":10,"y":0}, {"x":0,"y":10}
//!         ]}}]}}]
//! }))?;
//! let options = IrregularOptions {
//!     objective: IrregularObjective::OpenDimensionX,
//!     max_states: 200_000,
//!     ..Default::default()
//! };
//! let result = solve_irregular(job.clone(), options)?;
//! validate_irregular(&job, &result)?;
//! assert!(result.feasible);
//! println!("Roll length: {}", result.layouts[0].used_width);
//! # Ok(())
//! # }
//! ```
//!
//! The example uses the `serde_json` crate. For a partial result, inspect
//! [`IrregularSolution::unplaced_quantities`] before quoting. A bounded search
//! can miss feasible layouts. Compare complete results using stock height times
//! used width for this objective. [`IrregularLayout::used_area`] measures the
//! parts themselves, so it cannot distinguish two complete arrangements.

mod engine;
mod geometry;
mod model;

pub use model::*;

use crate::Result;

/// Nest original material shapes under the selected geometry and search controls.
///
/// # Errors
/// Returns structured malformed-geometry, constraint or invalid-result errors.
pub fn solve_irregular(
    problem: IrregularProblem,
    options: IrregularOptions,
) -> Result<IrregularSolution> {
    engine::solve(problem, options, false)
}

/// Try a two-sided strip search before falling back to [`solve_irregular`].
///
/// For 2–64 copies this opt-in heuristic minimizes one open dimension on
/// rectangular stock. Larger orders go straight to [`solve_irregular`].
/// It first tries pairing complementary edges into rectangular rows.
/// It builds groups with complementary copy counts and slides their exposed
/// edges together. For small orders it also tries moving one part at a time,
/// allowing the others to slide along the open dimension. It checks each
/// candidate against the original geometry and keeps the best valid one.
/// The result can use more or less strip than the ordinary solver. To compare
/// material use, run both and score complete layouts under the same objective.
///
/// The strip path retains up to `beam_width` fronts per copy-count vector
/// and `max_states` fronts in total. It separately tries at most
/// `min(max_states, 24 * copies)` relocations for up to 20 copies.
/// The strip path only returns complete layouts. A miss, unsupported geometry,
/// or insufficient budget runs the ordinary solver with its own full limits.
/// [`IrregularSolution::algorithm`] identifies which method produced the layout.
///
/// # Errors
/// Returns the same input and validation errors as [`solve_irregular`].
pub fn solve_irregular_strip(
    problem: IrregularProblem,
    options: IrregularOptions,
) -> Result<IrregularSolution> {
    engine::solve(problem, options, true)
}

/// Validate every returned source transform and all reported totals independently.
///
/// # Errors
/// Returns malformed-input or invalid-solution errors.
pub fn validate_irregular(problem: &IrregularProblem, solution: &IrregularSolution) -> Result<()> {
    engine::validate(problem, solution)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn polygon(vertices: &[(f64, f64)]) -> Shape2D {
        Shape2D {
            components: vec![Polygon2D {
                exterior: Contour2D::Polygon {
                    vertices: vertices.iter().map(|&(x, y)| Point2D { x, y }).collect(),
                },
                holes: Vec::new(),
            }],
        }
    }

    pub(super) fn rectangle(width: f64, height: f64) -> Shape2D {
        polygon(&[(0.0, 0.0), (width, 0.0), (width, height), (0.0, height)])
    }

    pub(super) fn bin(shape: Shape2D) -> IrregularBin {
        IrregularBin {
            name: "stock".into(),
            shape,
            cost: 1.0,
            quantity: None,
            defects: Vec::new(),
            spacing: 0.0,
        }
    }

    fn demand(shape: Shape2D, quantity: usize) -> IrregularDemand {
        IrregularDemand {
            name: "part".into(),
            shape,
            quantity,
            allowed_rotations: vec![RotationRange2D { start: 0.0, end: 180.0 }],
            can_mirror: false,
            profit: 1.0,
        }
    }

    pub(super) fn fixed_demand(shape: Shape2D, quantity: usize) -> IrregularDemand {
        IrregularDemand {
            allowed_rotations: vec![RotationRange2D { start: 0.0, end: 0.0 }],
            ..demand(shape, quantity)
        }
    }

    fn circle(x: f64, y: f64, radius: f64) -> Shape2D {
        Shape2D {
            components: vec![Polygon2D {
                exterior: Contour2D::Circle { center: Point2D { x, y }, radius },
                holes: Vec::new(),
            }],
        }
    }

    fn curve(start: Point2D, segments: Vec<CurveSegment2D>) -> Shape2D {
        Shape2D {
            components: vec![Polygon2D {
                exterior: Contour2D::Curve { start, segments },
                holes: Vec::new(),
            }],
        }
    }

    fn assert_valid(problem: &IrregularProblem, options: IrregularOptions) -> IrregularSolution {
        let result = solve_irregular(problem.clone(), options).expect("irregular packing");
        validate_irregular(problem, &result).expect("independent geometry validation");
        result
    }

    #[test]
    fn large_orders_preserve_row_identity_and_recheck_changed_sheets() {
        let mut stock = bin(rectangle(49., 19.));
        stock.quantity = Some(2);
        let problem = IrregularProblem {
            bins: vec![stock],
            demands: vec![fixed_demand(rectangle(4., 4.), 2); 40],
        };
        let options = IrregularOptions { item_spacing: 1., ..Default::default() };
        let mut result = assert_valid(&problem, options);
        assert!(result.feasible);
        assert_eq!(result.layouts.len(), 2);
        assert!(result.layouts.iter().all(|sheet| sheet.placements.len() == 40));
        for field in 0..3 {
            let mut changed = result.clone();
            match field {
                0 => changed.algorithm = "native_irregular_contact".into(),
                1 => changed.search_truncated = false,
                _ => changed.explored_states = 1,
            }
            assert!(validate_irregular(&problem, &changed).is_err());
        }
        result.layouts[1].placements[1].x -= 0.5;
        assert!(validate_irregular(&problem, &result).is_err());
    }

    fn detailed_part(vertices: u32) -> Shape2D {
        let points = (0..vertices)
            .map(|i| {
                let a = std::f64::consts::TAU * f64::from(i) / f64::from(vertices);
                (a.cos(), a.sin())
            })
            .collect::<Vec<_>>();
        polygon(&points)
    }

    #[test]
    fn large_strip_fallbacks_keep_valid_stock_and_transforms() {
        let stock = bin(rectangle(1000., 4.));
        let mut defect = stock.clone();
        defect.defects.push(rectangle(1., 1.));
        let bevel = bin(polygon(&[(0., 0.), (1000., 0.), (999., 4.), (0., 4.)]));
        let mut pair = rectangle(1., 1.);
        pair.components.extend(polygon(&[(2., 0.), (3., 0.), (3., 1.), (2., 1.)]).components);
        let mut left = fixed_demand(
            polygon(&[(0., 0.), (0., 1.), (1., 1.), (1., 2.), (2., 2.), (2., 0.)]),
            65,
        );
        left.can_mirror = true;
        let unit = fixed_demand(rectangle(1., 1.), 65);
        let options = IrregularOptions {
            objective: IrregularObjective::OpenDimensionX,
            max_states: 200_000,
            ..Default::default()
        };
        for (sheet, row) in [
            (defect, unit.clone()),
            (bevel, unit.clone()),
            (stock.clone(), left),
            (stock.clone(), fixed_demand(circle(0., 0., 0.5), 65)),
            (stock.clone(), fixed_demand(pair, 65)),
            (stock.clone(), fixed_demand(detailed_part(64), 65)),
            (stock.clone(), fixed_demand(rectangle(1., 1.), 129)),
        ] {
            let job = IrregularProblem { bins: vec![sheet], demands: vec![row] };
            let result = assert_valid(&job, options.clone());
            assert!(result.feasible && result.layouts.len() == 1);
        }
        for n in [33, 129] {
            let job = IrregularProblem {
                bins: vec![stock.clone()],
                demands: vec![fixed_demand(rectangle(1., 1.), 2); n],
            };
            assert!(assert_valid(&job, options.clone()).feasible);
        }
        let job = IrregularProblem { bins: vec![stock], demands: vec![unit] };
        let both = IrregularOptions { objective: IrregularObjective::OpenDimensionXY, ..options };
        assert!(assert_valid(&job, both).feasible);
    }

    #[test]
    fn large_strip_stops_at_work_inventory_and_clearance_limits() {
        let stock = bin(rectangle(500., 4.));
        let mut row = fixed_demand(rectangle(1., 5.), 65);
        row.allowed_rotations.push(RotationRange2D { start: 90., end: 90. });
        let mut job = IrregularProblem { bins: vec![stock], demands: vec![row] };
        let options = IrregularOptions {
            objective: IrregularObjective::OpenDimensionX,
            max_states: 200_000,
            ..Default::default()
        };
        for budget in [0, 1, 66, 131, 200, 4096, 10_000, 200_000] {
            let result =
                assert_valid(&job, IrregularOptions { max_states: budget, ..options.clone() });
            assert!(result.feasible && result.explored_states <= budget);
        }
        job.demands[0].allowed_rotations.truncate(1);
        for margin in [0., 2.] {
            let result =
                assert_valid(&job, IrregularOptions { bin_spacing: margin, ..options.clone() });
            assert_eq!(result.unplaced_quantities, [65]);
        }
        job.bins[0].quantity = Some(0);
        assert!(assert_valid(&job, options.clone()).layouts.is_empty());
        job.bins[0].quantity = Some(1);
        job.bins[0].defects.push(rectangle(2., 2.));
        let result = assert_valid(&job, IrregularOptions { max_candidates_per_item: 1, ..options });
        assert!(result.layouts.is_empty());
    }

    #[test]
    fn large_strip_limits_geometry_work_without_dropping_demand() {
        let options = IrregularOptions {
            objective: IrregularObjective::OpenDimensionX,
            max_states: 200_000,
            ..Default::default()
        };
        let mut job = IrregularProblem {
            bins: vec![bin(rectangle(1., 1.))],
            demands: vec![fixed_demand(detailed_part(64), 5000)],
        };
        let result = assert_valid(&job, options.clone());
        assert_eq!(result.unplaced_quantities, [5000]);
        job.demands = vec![fixed_demand(detailed_part(64), 1); 128];
        assert_eq!(assert_valid(&job, options.clone()).unplaced_quantities, [1; 128]);
        job.bins[0] = bin(rectangle(10_001., 1.));
        job.demands = vec![fixed_demand(rectangle(1., 1.), 10_001)];
        let result = assert_valid(&job, options);
        assert_eq!(result.layouts[0].placements.len(), 10_000);
        assert_eq!(result.unplaced_quantities, [1]);
    }

    #[test]
    fn large_orders_use_pockets_and_respect_defects_and_inventory() {
        let mut frame = rectangle(10., 10.);
        frame.components[0]
            .holes
            .push(polygon(&[(2., 2.), (8., 2.), (8., 8.), (2., 8.)]).components.remove(0).exterior);
        let mut stock = bin(rectangle(100., 40.));
        stock.quantity = Some(1);
        stock.defects.push(rectangle(10., 10.));
        let problem = IrregularProblem {
            bins: vec![stock],
            demands: vec![fixed_demand(frame, 40), fixed_demand(rectangle(6., 6.), 40)],
        };
        let result = assert_valid(&problem, Default::default());
        assert_eq!(result.layouts.len(), 1);
        assert_eq!(result.unplaced_quantities, [1, 1]);
        assert!(result.search_truncated && !result.feasible);
    }

    #[test]
    fn strip_search_resumes_beyond_blocked_contacts_in_both_axes() {
        let fork = polygon(&[
            (0., 0.),
            (9., 0.),
            (9., 9.),
            (6., 9.),
            (6., 3.),
            (3., 3.),
            (3., 9.),
            (0., 9.),
        ]);
        let mut row = fixed_demand(fork, 37);
        row.allowed_rotations.push(RotationRange2D { start: 180., end: 180. });
        for (objective, width, height) in [
            (IrregularObjective::OpenDimensionX, 1000., 35.),
            (IrregularObjective::OpenDimensionY, 35., 1000.),
            (IrregularObjective::OpenDimensionXY, 35., 1000.),
        ] {
            let problem = IrregularProblem {
                bins: vec![bin(rectangle(width, height))],
                demands: vec![row.clone(), row.clone()],
            };
            let options =
                IrregularOptions { objective, max_candidates_per_item: 16, ..Default::default() };
            let mut solution = solve_irregular_strip(problem.clone(), options).expect("strip");
            assert!(solution.feasible);
            assert_eq!(solution.layouts.len(), 1);
            assert!(solution.explored_states > 0);
            validate_irregular(&problem, &solution).expect("readback");
            solution.algorithm = "native_irregular_strip".into();
            assert!(validate_irregular(&problem, &solution).is_err());
        }
    }

    #[test]
    fn large_strip_profiles_interlock_off_origin_parts_in_both_directions() {
        let mut row = fixed_demand(polygon(&[(5., -2.), (13., -2.), (5., 6.)]), 80);
        row.allowed_rotations.push(RotationRange2D { start: 180., end: 180. });
        for (objective, w, h) in [
            (IrregularObjective::OpenDimensionX, 200., 32.),
            (IrregularObjective::OpenDimensionY, 32., 200.),
        ] {
            let problem =
                IrregularProblem { bins: vec![bin(rectangle(w, h))], demands: vec![row.clone()] };
            let options = IrregularOptions { objective, max_states: 200_000, ..Default::default() };
            let result = assert_valid(&problem, options.clone());
            assert!(result.feasible && result.explored_states <= options.max_states);
            let layout = &result.layouts[0];
            assert_eq!(layout.used_width * layout.used_height, 80. * 32.);
            let spaced = assert_valid(&problem, IrregularOptions { item_spacing: 0.5, ..options });
            assert!(spaced.feasible);
            assert!(spaced.layouts[0].used_width * spaced.layouts[0].used_height > 80. * 32.);
        }
    }

    #[test]
    fn large_orders_keep_finite_stock_cost_and_profit_priorities() {
        let mut low = bin(rectangle(8., 8.));
        low.quantity = Some(1);
        let mut high = low.clone();
        high.cost = 2.;
        let problem = IrregularProblem {
            bins: vec![high, low],
            demands: vec![fixed_demand(rectangle(1., 1.), 65)],
        };
        let options =
            IrregularOptions { objective: IrregularObjective::TotalCost, ..Default::default() };
        let result = assert_valid(&problem, options);
        assert_eq!(result.layouts[0].bin_index, 1);
        assert_eq!(result.total_cost, 3.);
        let mut zero = problem.demands[0].clone();
        zero.profit = 0.;
        let mut problem = problem;
        problem.demands.push(zero);
        let result = assert_valid(
            &problem,
            IrregularOptions { objective: IrregularObjective::Knapsack, ..Default::default() },
        );
        assert_eq!(result.unplaced_quantities, [0, 65]);
        assert_eq!(result.total_profit, 65.);
    }

    #[test]
    fn large_orders_validate_curves_and_nonrectangular_stock() {
        let problem = IrregularProblem {
            bins: vec![bin(circle(0., 0., 100.))],
            demands: vec![fixed_demand(circle(0., 0., 2.), 65)],
        };
        let mut result =
            assert_valid(&problem, IrregularOptions { item_spacing: 1., ..Default::default() });
        assert!(result.feasible);
        result.layouts[0].placements[1] = result.layouts[0].placements[0].clone();
        assert!(validate_irregular(&problem, &result).is_err());
    }

    #[test]
    fn perforated_geometry_above_the_old_hole_limit_is_accepted() {
        let mut plate = rectangle(100., 10.);
        for i in 0..40 {
            let x = 1. + 2. * f64::from(i);
            plate.components[0].holes.push(
                polygon(&[(x, 1.), (x + 1., 1.), (x + 1., 2.), (x, 2.)])
                    .components
                    .remove(0)
                    .exterior,
            );
        }
        let problem = IrregularProblem {
            bins: vec![bin(rectangle(100., 10.))],
            demands: vec![fixed_demand(plate, 1)],
        };
        let result = assert_valid(&problem, Default::default());
        assert_eq!(result.layouts[0].used_area, 960.);
    }

    #[test]
    #[ignore = "release scale check"]
    fn irregular_order_scale() {
        let bracket = polygon(&[(0., 0.), (9., 0.), (9., 4.), (4., 4.), (4., 9.), (0., 9.)]);
        for (quantity, width, height, sheets) in
            [(100_000, 500., 400., 50), (1_000_000, 1000., 1000., 100)]
        {
            let mut stock = bin(rectangle(width, height));
            stock.quantity = Some(sheets);
            let problem = IrregularProblem {
                bins: vec![stock],
                demands: vec![fixed_demand(bracket.clone(), quantity)],
            };
            let start = std::time::Instant::now();
            let mut result =
                assert_valid(&problem, IrregularOptions { item_spacing: 1., ..Default::default() });
            eprintln!("{quantity} parts in {:?} including readback", start.elapsed());
            assert!(result.feasible);
            assert_eq!(result.layouts.len(), sheets);
            assert!(result.layouts.iter().all(|s| s.placements.len() == quantity / sheets));
            result.layouts[sheets - 1].placements[1] = result.layouts[0].placements[0].clone();
            assert!(validate_irregular(&problem, &result).is_err());
        }
    }

    #[test]
    fn complementary_rows_reach_the_area_bound_on_both_axes() {
        for vertical in [false, true] {
            let axes = |x, y| if vertical { (y, x) } else { (x, y) };
            let (w, h) = axes(60., 12.);
            let mut demands = Vec::new();
            for height in [5., 7.] {
                for _ in 0..3 {
                    for vertices in [
                        [(0., 0.), (9., 0.), (6., height), (0., height)],
                        [(3., 0.), (5., 0.), (5., height), (0., height)],
                    ] {
                        let shape = polygon(&vertices.map(|(x, y)| axes(x - 4., y + 1.)));
                        let mut part = fixed_demand(shape, 1);
                        part.allowed_rotations = [0., 90., 180., 270.]
                            .map(|a| RotationRange2D { start: a, end: a })
                            .into();
                        demands.push(part);
                    }
                }
            }
            let p = IrregularProblem { bins: vec![bin(rectangle(w, h))], demands };
            let options = IrregularOptions {
                objective: if vertical {
                    IrregularObjective::OpenDimensionY
                } else {
                    IrregularObjective::OpenDimensionX
                },
                ..Default::default()
            };
            let s = solve_irregular_strip(p.clone(), options).expect("paired rows");
            validate_irregular(&p, &s).expect("original shapes");
            assert_eq!(s.algorithm, "native_irregular_strip");
            assert_eq!(s.layouts[0].placements.len(), 12);
            assert_eq!(axes(s.layouts[0].used_width, s.layouts[0].used_height), (33., 12.));
        }
    }

    #[test]
    fn strip_compacts_the_public_mixed_shapes_and_preserves_the_default() {
        // PackingSolver open_dimension_x_mixed_shapes, all coordinates from
        // the input. No reference output or placement order is supplied.
        let either = |shape, count| IrregularDemand {
            allowed_rotations: [0., 180.]
                .into_iter()
                .map(|a| RotationRange2D { start: a, end: a })
                .collect(),
            ..fixed_demand(shape, count)
        };
        let problem = IrregularProblem {
            bins: vec![bin(rectangle(100., 20.))],
            demands: vec![
                either(polygon(&[(0., 0.), (8., 0.), (8., 2.), (2., 2.), (2., 10.), (0., 10.)]), 4),
                either(polygon(&[(0., 0.), (9., 0.), (0., 7.)]), 4),
                either(polygon(&[(0., 0.), (10., 0.), (7., 5.), (3., 5.)]), 3),
                fixed_demand(rectangle(6., 4.), 3),
            ],
        };
        let options = IrregularOptions {
            objective: IrregularObjective::OpenDimensionX,
            ..Default::default()
        };
        let compact =
            solve_irregular_strip(problem.clone(), options.clone()).expect("strip layout");
        assert!(compact.feasible && compact.search_truncated);
        assert_eq!(compact.algorithm, "native_irregular_strip");
        assert_eq!(compact.layouts[0].placements.len(), 14);
        assert!(compact.layouts[0].used_width < 24.21);
        assert!(compact.explored_states > 0 && compact.explored_states <= options.max_states);
        assert_eq!(compact.construction_probes, 0);
        let wire = serde_json::to_vec(&compact).expect("encode");
        let decoded = serde_json::from_slice(&wire).expect("decode");
        validate_irregular(&problem, &decoded).expect("round trip");
        assert_eq!(compact, decoded);
        assert_eq!(
            compact,
            solve_irregular_strip(problem.clone(), options.clone()).expect("repeat")
        );
        let ordinary = assert_valid(&problem, options);
        assert_eq!(ordinary.algorithm, "native_irregular_contact");
        let mut forged = compact.clone();
        forged.search_truncated = false;
        assert!(validate_irregular(&problem, &forged).is_err());
        forged.search_truncated = true;
        forged.options.max_states = 10_000;
        for count in [1, 8193] {
            forged.explored_states = count;
            assert!(validate_irregular(&problem, &forged).is_err());
        }
        for field in 0..3 {
            let mut invalid = compact.clone();
            match field {
                0 => invalid.feasible = false,
                1 => invalid.construction_probes = 1,
                _ => invalid.options.objective = IrregularObjective::BinCount,
            }
            assert!(validate_irregular(&problem, &invalid).is_err());
        }
        let mut overlap = compact;
        let layout = &mut overlap.layouts[0];
        let repeated = layout.placements[0].clone();
        let duplicate = layout
            .placements
            .iter_mut()
            .skip(1)
            .find(|p| p.demand_index == repeated.demand_index)
            .expect("second copy");
        *duplicate = repeated;
        assert!(validate_irregular(&problem, &overlap).is_err());
    }

    #[test]
    fn strip_preserves_off_origin_sources_gaps_and_both_axes() {
        for objective in [IrregularObjective::OpenDimensionX, IrregularObjective::OpenDimensionY] {
            let vertical = objective == IrregularObjective::OpenDimensionY;
            let (w, h) = if vertical { (6., 40.) } else { (40., 6.) };
            let mut stock =
                bin(polygon(&[(-7., 10.), (w - 7., 10.), (w - 7., 10. + h), (-7., 10. + h)]));
            stock.spacing = 1.;
            let mut part = fixed_demand(polygon(&[(-2., 6.), (2., 6.), (2., 10.), (-2., 10.)]), 3);
            part.allowed_rotations = vec![RotationRange2D { start: 90., end: 90. }];
            let problem = IrregularProblem { bins: vec![stock], demands: vec![part] };
            let options = IrregularOptions {
                objective,
                item_spacing: 0.5,
                bin_spacing: 0.25,
                ..Default::default()
            };
            let result = solve_irregular_strip(problem.clone(), options).expect("off-origin strip");
            assert_eq!(result.algorithm, "native_irregular_strip");
            validate_irregular(&problem, &result).expect("readback");
            let layout = &result.layouts[0];
            assert_eq!(if vertical { layout.used_height } else { layout.used_width }, 14.);
            assert!(layout.placements.iter().all(|p| p.rotation_degrees == 90. && !p.mirrored));
        }
    }

    #[test]
    fn strip_relocates_tapered_ribs_without_losing_decimal_clearances() {
        // A half-turn moves the original corner to the far side of the
        // piece. Subtracting that offset must preserve the 9.525 mm margin.
        for objective in [IrregularObjective::OpenDimensionX, IrregularObjective::OpenDimensionY] {
            let vertical = objective == IrregularObjective::OpenDimensionY;
            let shape = |points: &[(f64, f64)]| {
                if vertical {
                    polygon(&points.iter().map(|&(x, y)| (y, x)).collect::<Vec<_>>())
                } else {
                    polygon(points)
                }
            };
            let mut stock = bin(shape(&[(0., 0.), (2440., 0.), (2440., 311.), (0., 311.)]));
            stock.spacing = 9.525;
            let mut brace = fixed_demand(shape(&[(0., 0.), (120., 0.), (120., 32.), (0., 32.)]), 2);
            brace.allowed_rotations.push(RotationRange2D { start: 180., end: 180. });
            let problem = IrregularProblem {
                bins: vec![stock],
                demands: vec![
                    fixed_demand(
                        shape(&[(0., 0.), (226., 0.), (226., 47.), (32., 166.), (0., 166.)]),
                        3,
                    ),
                    fixed_demand(shape(&[(0., 0.), (173., 0.), (141., 119.), (47., 119.)]), 3),
                    fixed_demand(shape(&[(0., 0.), (53., 0.), (53., 166.), (0., 47.)]), 3),
                    brace,
                ],
            };
            let options = IrregularOptions { objective, item_spacing: 6.35, ..Default::default() };
            let solution = solve_irregular_strip(problem.clone(), options).expect("tapered ribs");
            assert_eq!(solution.algorithm, "native_irregular_strip");
            let layout = &solution.layouts[0];
            assert_eq!(layout.placements.len(), 11);
            assert!((if vertical { layout.used_height } else { layout.used_width }) < 760.);
            validate_irregular(&problem, &solution).expect("source clearance");
            let wire = serde_json::to_vec(&solution).expect("encode ribs");
            let decoded = serde_json::from_slice(&wire).expect("decode ribs");
            validate_irregular(&problem, &decoded).expect("clearance after readback");
        }
    }

    #[test]
    fn strip_keeps_clearance_on_stepped_brackets() {
        let mut stock = bin(rectangle(2440., 265.));
        stock.spacing = 2.;
        let problem = IrregularProblem {
            bins: vec![stock],
            demands: vec![
                fixed_demand(
                    polygon(&[
                        (0., 0.),
                        (149., 0.),
                        (149., 44.),
                        (26., 44.),
                        (26., 147.),
                        (0., 147.),
                    ]),
                    4,
                ),
                fixed_demand(
                    polygon(&[
                        (0., 0.),
                        (105., 0.),
                        (105., 26.),
                        (48., 26.),
                        (48., 70.),
                        (22., 70.),
                        (22., 147.),
                        (0., 147.),
                    ]),
                    3,
                ),
                fixed_demand(rectangle(74., 44.), 3),
            ],
        };
        let options = IrregularOptions {
            objective: IrregularObjective::OpenDimensionX,
            item_spacing: 1.,
            ..Default::default()
        };
        let result = solve_irregular_strip(problem.clone(), options.clone()).expect("brackets");
        assert_eq!(result.algorithm, "native_irregular_strip");
        assert_eq!(result.options, options);
        assert!(result.layouts[0].used_width < 436.001);
        validate_irregular(&problem, &result).expect("strict clearance");
    }

    #[test]
    fn strip_fallback_preserves_the_ordinary_budget_and_solution() {
        let base = IrregularProblem {
            bins: vec![bin(rectangle(4., 4.))],
            demands: vec![fixed_demand(rectangle(2., 2.), 2)],
        };
        let open = IrregularOptions {
            objective: IrregularObjective::OpenDimensionX,
            ..Default::default()
        };
        let compare = |problem: IrregularProblem, options: IrregularOptions| {
            let ordinary = solve_irregular(problem.clone(), options.clone()).expect("ordinary");
            assert_eq!(solve_irregular_strip(problem, options).expect("fallback"), ordinary);
        };
        compare(base.clone(), IrregularOptions::default());
        for max_states in [0, 1] {
            compare(base.clone(), IrregularOptions { max_states, ..open.clone() });
        }
        let mut blocked = base.clone();
        blocked.bins[0].defects.push(rectangle(1., 1.));
        compare(blocked, open.clone());
        let mut none = base.clone();
        none.bins[0].quantity = Some(0);
        compare(none, open.clone());
        let mut curves = base.clone();
        curves.demands[0].shape = circle(0., 0., 1.);
        compare(curves, open.clone());
        let mut tight = base.clone();
        tight.bins[0].shape = rectangle(3., 3.);
        compare(tight, open.clone());
        compare(base.clone(), IrregularOptions { bin_spacing: 0.5, ..open.clone() });
        // The two trapezoids tile a 5 x 4 rectangle. Both fit alone, but
        // a successful pairing must not authorize an overlong shelf.
        let mut overlong = base.clone();
        overlong.demands = vec![
            fixed_demand(polygon(&[(0., 0.), (4., 0.), (1., 4.), (0., 4.)]), 1),
            fixed_demand(polygon(&[(3., 0.), (4., 0.), (4., 4.), (0., 4.)]), 1),
        ];
        compare(overlong, open.clone());
        // log2 can round to the lower integer here, leaving a profile one
        // tick too wide. Ordinary contact search can still fit both parts.
        let mut rounded = base.clone();
        rounded.bins[0].shape = rectangle(2049., 1.);
        rounded.demands = vec![fixed_demand(rectangle(1024_f64.next_up(), 1.), 2)];
        compare(rounded, open.clone());
        let mut single = base.clone();
        single.demands[0].quantity = 1;
        compare(single, open.clone());
        let mut triangle = base.clone();
        triangle.bins[0].shape = polygon(&[(0., 0.), (5., 0.), (0., 5.)]);
        compare(triangle, open.clone());
        for (w, h) in [(2., 7.), (7., 2.), (3., 7.), (7., 3.)] {
            let mut blocked = base.clone();
            blocked.bins[0].shape = rectangle(w, h);
            compare(blocked, IrregularOptions { bin_spacing: 1., ..open.clone() });
        }
        let invalid = IrregularOptions { beam_width: 0, ..open };
        assert!(matches!(
            solve_irregular_strip(base, invalid),
            Err(crate::BinPackingError::InvalidConstraint { .. })
        ));
    }

    #[test]
    fn paired_triangles_fit_with_unused_stock_above_the_shelf() {
        let triangle = polygon(&[(0., 0.), (3., 0.), (0., 4.)]);
        let options = IrregularOptions {
            objective: IrregularObjective::OpenDimensionX,
            rotation_step_degrees: 2.,
            max_orientations: 128,
            ..Default::default()
        };
        // The larger rotation set exceeds the insertion cache and profile
        // limits. The complementary pair remains available in either case.
        let mut discrete = fixed_demand(triangle.clone(), 2);
        discrete.allowed_rotations.push(RotationRange2D { start: 180., end: 180. });
        for part in [discrete, demand(triangle, 2)] {
            let problem =
                IrregularProblem { bins: vec![bin(rectangle(10., 6.))], demands: vec![part] };
            let result = solve_irregular_strip(problem.clone(), options.clone()).expect("strip");
            validate_irregular(&problem, &result).expect("original triangles");
            assert_eq!(result.algorithm, "native_irregular_strip");
            let layout = &result.layouts[0];
            assert_eq!((layout.used_width, layout.used_height, layout.used_area), (3., 4., 12.));
        }
    }

    #[test]
    fn strip_profiles_handle_rotated_fits_and_repeated_rows_at_budget_edges() {
        for (count, angle) in [(2, 5.), (3, 5.), (20, 90.), (21, 90.), (22, 90.)] {
            let p = IrregularProblem {
                bins: vec![bin(rectangle(160., 3.))],
                demands: vec![demand(rectangle(2., 6.), count)],
            };
            let options = IrregularOptions {
                objective: IrregularObjective::OpenDimensionX,
                rotation_step_degrees: angle,
                max_states: 64,
                ..Default::default()
            };
            let result = solve_irregular_strip(p.clone(), options).expect("rotated strip");
            validate_irregular(&p, &result).expect("source replay");
            assert!(result.feasible);
            assert!(result.layouts[0].used_width + 1e-9 >= count as f64 * 4.);
        }
    }

    #[test]
    fn circles_ignore_redundant_angles_but_still_avoid_defects_and_zero_profit_items() {
        let mut stock = bin(rectangle(10., 10.));
        stock.defects.push(circle(1.5, 1.5, 1.));
        let mut disk = demand(circle(0., 0., 1.), 2);
        disk.allowed_rotations.push(RotationRange2D { start: 30., end: 90. });
        disk.can_mirror = true;
        let mut free = fixed_demand(rectangle(1., 1.), 1);
        free.profit = 0.;
        let p = IrregularProblem { bins: vec![stock], demands: vec![disk, free] };
        let result = assert_valid(
            &p,
            IrregularOptions {
                objective: IrregularObjective::Knapsack,
                max_states: 0,
                max_orientations: 1,
                ..Default::default()
            },
        );
        assert_eq!(result.unplaced_quantities, [0, 1]);
        for item in &result.layouts[0].placements {
            assert_eq!(item.demand_index, 0);
            assert!(!item.mirrored);
            assert!((item.x - 1.5).hypot(item.y - 1.5) >= 2.);
        }
    }

    #[test]
    fn geometry_option_limits_reject_nonfinite_and_out_of_range_values() {
        let problem = IrregularProblem {
            bins: vec![bin(rectangle(3.0, 3.0))],
            demands: vec![fixed_demand(rectangle(1.0, 1.0), 1)],
        };
        let reason = "angular step must be 0.1..=180 degrees and curve tolerance 1e-8..=10000";
        for options in [
            IrregularOptions { rotation_step_degrees: f64::NAN, ..IrregularOptions::default() },
            IrregularOptions {
                rotation_step_degrees: f64::INFINITY,
                ..IrregularOptions::default()
            },
            IrregularOptions { rotation_step_degrees: 0.09, ..IrregularOptions::default() },
            IrregularOptions { rotation_step_degrees: 181.0, ..IrregularOptions::default() },
            IrregularOptions { curve_tolerance: f64::INFINITY, ..IrregularOptions::default() },
            IrregularOptions { curve_tolerance: 1e-9, ..IrregularOptions::default() },
            IrregularOptions { curve_tolerance: 10_001.0, ..IrregularOptions::default() },
        ] {
            assert!(matches!(solve_irregular(problem.clone(), options),
                Err(crate::BinPackingError::InvalidConstraint { field, reason: actual })
                    if field == "geometry" && actual == reason));
        }
        for rotation_step_degrees in [0.1, 180.0] {
            let options = IrregularOptions { rotation_step_degrees, ..IrregularOptions::default() };
            assert!(solve_irregular(problem.clone(), options).is_ok());
        }
        for curve_tolerance in [1e-8, 10_000.0] {
            let options = IrregularOptions { curve_tolerance, ..IrregularOptions::default() };
            assert!(solve_irregular(problem.clone(), options).is_ok());
        }
    }

    #[test]
    fn interlocking_l_shapes_use_actual_polygon_material() {
        let problem = IrregularProblem {
            bins: vec![bin(rectangle(2.0, 3.0))],
            demands: vec![demand(
                polygon(&[(0.0, 0.0), (2.0, 0.0), (2.0, 1.0), (1.0, 1.0), (1.0, 2.0), (0.0, 2.0)]),
                2,
            )],
        };
        let result = solve_irregular(problem.clone(), IrregularOptions::default())
            .expect("native irregular packing");
        assert!(result.feasible);
        assert_eq!(
            result.layouts.len(),
            1,
            "bounding rectangles cannot realize this one-bin layout"
        );
        assert_eq!(result.layouts[0].placements.len(), 2);
        validate_irregular(&problem, &result).expect("independent material readback");
    }

    #[test]
    fn unrelated_item_can_fill_another_items_hole() {
        let mut frame = rectangle(4.0, 4.0);
        frame.components[0].holes.push(Contour2D::Polygon {
            vertices: vec![
                Point2D { x: 1.0, y: 1.0 },
                Point2D { x: 1.0, y: 3.0 },
                Point2D { x: 3.0, y: 3.0 },
                Point2D { x: 3.0, y: 1.0 },
            ],
        });
        let problem = IrregularProblem {
            bins: vec![IrregularBin { quantity: Some(1), ..bin(rectangle(4.0, 4.0)) }],
            demands: vec![fixed_demand(frame, 1), fixed_demand(rectangle(2.0, 2.0), 1)],
        };
        let result = assert_valid(&problem, IrregularOptions::default());
        assert!(result.feasible);
        assert_eq!(result.layouts.len(), 1);
        assert_eq!(result.layouts[0].used_area, 16.0);
        let inner = &result.layouts[0].placements[1];
        assert_eq!((inner.x, inner.y), (1.0, 1.0));
    }

    #[test]
    fn spacing_and_defects_change_material_feasibility() {
        let mut stock = bin(rectangle(5.0, 2.0));
        stock.quantity = Some(1);
        let problem = IrregularProblem {
            bins: vec![stock],
            demands: vec![fixed_demand(rectangle(2.0, 2.0), 2)],
        };
        let spaced = IrregularOptions { item_spacing: 1.0, ..IrregularOptions::default() };
        let result = assert_valid(&problem, spaced.clone());
        assert!(result.feasible);
        let too_far = assert_valid(&problem, IrregularOptions { item_spacing: 1.01, ..spaced });
        assert!(!too_far.feasible);
        assert_eq!(too_far.unplaced_quantities, vec![1]);

        let defect = polygon(&[(2.0, 0.0), (3.0, 0.0), (3.0, 2.0), (2.0, 2.0)]);
        let mut with_defect = problem;
        with_defect.bins[0].defects.push(defect);
        let touching = assert_valid(&with_defect, IrregularOptions::default());
        assert!(touching.feasible, "material can touch a defect boundary at zero clearance");
        let clear = assert_valid(
            &with_defect,
            IrregularOptions { defect_spacing: 0.1, ..IrregularOptions::default() },
        );
        assert_eq!(clear.unplaced_quantities, vec![2]);
    }

    #[test]
    fn polygonal_bin_holes_and_boundary_spacing_are_enforced() {
        let mut stock = rectangle(5.0, 5.0);
        stock.components[0].holes.push(Contour2D::Polygon {
            vertices: vec![
                Point2D { x: 2.0, y: 2.0 },
                Point2D { x: 3.0, y: 2.0 },
                Point2D { x: 3.0, y: 3.0 },
                Point2D { x: 2.0, y: 3.0 },
            ],
        });
        let problem = IrregularProblem {
            bins: vec![bin(stock)],
            demands: vec![fixed_demand(rectangle(1.0, 1.0), 1)],
        };
        let result = assert_valid(
            &problem,
            IrregularOptions { bin_spacing: 0.5, ..IrregularOptions::default() },
        );
        assert!(result.feasible);
        assert!(result.layouts[0].placements[0].x >= 0.5);
        assert!(result.layouts[0].placements[0].y >= 0.5);
        let mut corrupt = result;
        corrupt.layouts[0].placements[0].x = 2.0;
        corrupt.layouts[0].placements[0].y = 2.0;
        assert!(validate_irregular(&problem, &corrupt).is_err());
    }

    #[test]
    fn coincident_anchors_do_not_consume_distinct_candidate_slots() {
        let problem = IrregularProblem {
            bins: vec![IrregularBin { quantity: Some(1), ..bin(rectangle(2.0, 1.0)) }],
            demands: vec![fixed_demand(rectangle(1.0, 1.0), 2)],
        };
        let options = IrregularOptions {
            max_candidates_per_item: 2,
            max_states: 0,
            ..IrregularOptions::default()
        };
        let result = assert_valid(&problem, options);
        assert!(result.feasible);
        assert_eq!(result.construction_probes, 4);
        assert_eq!(result.layouts[0].placements[1].x, 1.0);
    }

    #[test]
    fn greedy_equal_capacity_stock_prefers_lower_cost() {
        let problem = IrregularProblem {
            bins: vec![
                IrregularBin { cost: 2.0, ..bin(rectangle(1.0, 1.0)) },
                bin(rectangle(1.0, 1.0)),
            ],
            demands: vec![fixed_demand(rectangle(1.0, 1.0), 1)],
        };
        let result = assert_valid(
            &problem,
            IrregularOptions { max_states: 0, ..IrregularOptions::default() },
        );
        assert_eq!(result.layouts[0].bin_index, 1);
        assert_eq!(result.construction_probes, 2, "one distinct fit per stock");
    }

    #[test]
    fn first_circle_anchor_uses_the_polygon_container_clearance() {
        let problem = IrregularProblem {
            bins: vec![bin(rectangle(3.0, 3.0))],
            demands: vec![fixed_demand(circle(0.0, 0.0, 1.0), 1)],
        };
        let result = assert_valid(
            &problem,
            IrregularOptions {
                max_candidates_per_item: 1,
                max_states: 0,
                ..IrregularOptions::default()
            },
        );
        assert!(result.feasible);
        let placement = &result.layouts[0].placements[0];
        assert!(placement.x > 1.0 && placement.y > 1.0);
    }

    #[test]
    fn diagonal_rectangle_clearance_is_translation_invariant() {
        let problem = IrregularProblem {
            bins: vec![bin(rectangle(999_999., 999_999.))],
            demands: vec![fixed_demand(rectangle(1., 1.), 2)],
        };
        let mut candidate = assert_valid(&problem, IrregularOptions::default());
        // Corner offsets of 3 and 4 tenths give a gap of exactly 5 tenths.
        for end in [10., 2., 900_000.] {
            let layout = &mut candidate.layouts[0];
            layout.placements[0].x = end - 1.;
            layout.placements[0].y = end - 1.;
            layout.placements[1].x = end + 0.3;
            layout.placements[1].y = end + 0.4;
            layout.used_width = end + 0.3 + 1.;
            layout.used_height = end + 0.4 + 1.;
            for _ in 0..2 {
                candidate.options.item_spacing = 0.5;
                validate_irregular(&problem, &candidate).expect("exact diagonal clearance");
                candidate.options.item_spacing = 0.5_f64.next_up();
                assert!(validate_irregular(&problem, &candidate).is_err(), "shortfall at {end}");
                candidate.layouts[0].placements.swap(0, 1);
            }
        }
    }

    #[test]
    fn decimal_rectangles_accept_the_requested_gap_but_no_more() {
        let problem = IrregularProblem {
            bins: vec![IrregularBin { quantity: Some(1), ..bin(rectangle(0.9, 0.4)) }],
            demands: vec![fixed_demand(rectangle(0.4, 0.4), 2)],
        };
        let mut result = assert_valid(
            &problem,
            IrregularOptions { item_spacing: 0.1, ..IrregularOptions::default() },
        );
        assert!(result.feasible);
        assert_eq!(result.layouts[0].placements[1].x, 0.5);
        result.options.item_spacing = 0.1_f64.next_up();
        assert!(validate_irregular(&problem, &result).is_err());
        assert!(!assert_valid(&problem, result.options).feasible);

        let problem = IrregularProblem {
            bins: vec![bin(rectangle(0.6, 0.6))],
            demands: vec![fixed_demand(rectangle(0.4, 0.4), 1)],
        };
        let mut result = assert_valid(
            &problem,
            IrregularOptions { bin_spacing: 0.1, ..IrregularOptions::default() },
        );
        assert!(result.feasible);
        result.options.bin_spacing = 0.1_f64.next_up();
        assert!(validate_irregular(&problem, &result).is_err());
        assert!(!assert_valid(&problem, result.options).feasible);
    }

    #[test]
    fn decimal_circle_clearances_fit_at_the_limit() {
        for (outer, radius, item_spacing, offset) in
            [(0.45, 0.2, 0.1, 0.25), (2.15, 1.0, 0.3, 1.15)]
        {
            let problem = IrregularProblem {
                bins: vec![IrregularBin { quantity: Some(1), ..bin(circle(0.0, 0.0, outer)) }],
                demands: vec![fixed_demand(circle(0.0, 0.0, radius), 2)],
            };
            let mut result = assert_valid(
                &problem,
                IrregularOptions { item_spacing, ..IrregularOptions::default() },
            );
            assert!(result.feasible);
            let pair = &result.layouts[0].placements;
            assert!(pair[0].x == 0.0 || pair[0].y == 0.0);
            assert_eq!(pair[0].x.abs() + pair[0].y.abs(), offset);
            assert_eq!((pair[0].x, pair[0].y), (-pair[1].x, -pair[1].y));
            result.options.item_spacing += 1e-6;
            assert!(validate_irregular(&problem, &result).is_err());
        }
        let problem = IrregularProblem {
            bins: vec![bin(circle(0.0, 0.0, 0.5))],
            demands: vec![fixed_demand(circle(0.0, 0.0, 0.4), 1)],
        };
        let mut result = assert_valid(
            &problem,
            IrregularOptions { bin_spacing: 0.1, ..IrregularOptions::default() },
        );
        assert!(result.feasible);
        result.options.bin_spacing += 1e-6;
        assert!(validate_irregular(&problem, &result).is_err());
    }

    #[test]
    fn even_sub_ulp_spacing_prohibits_circle_tangency() {
        let problem = IrregularProblem {
            bins: vec![bin(circle(0.0, 0.0, 2.0))],
            demands: vec![fixed_demand(circle(0.0, 0.0, 1.0), 2)],
        };
        let mut result = assert_valid(&problem, IrregularOptions::default());
        assert!(result.feasible);
        assert_eq!(result.layouts.len(), 1);
        result.options.item_spacing = f64::EPSILON / 4.0;
        assert!(validate_irregular(&problem, &result).is_err());
        result.options.item_spacing = 0.0;
        result.options.bin_spacing = f64::EPSILON / 4.0;
        assert!(validate_irregular(&problem, &result).is_err());

        let equal = IrregularProblem {
            bins: vec![bin(circle(0.0, 0.0, 1.0))],
            demands: vec![fixed_demand(circle(0.0, 0.0, 1.0), 1)],
        };
        let mut shifted = assert_valid(&equal, IrregularOptions::default());
        shifted.layouts[0].placements[0].x = f64::EPSILON / 4.0;
        assert!(validate_irregular(&equal, &shifted).is_err());
    }

    #[test]
    fn circles_use_exact_containment_and_tangency_when_both_shapes_are_circles() {
        let same = IrregularProblem {
            bins: vec![bin(circle(5.0, 5.0, 5.0))],
            demands: vec![fixed_demand(circle(0.0, 0.0, 5.0), 1)],
        };
        let result = assert_valid(&same, IrregularOptions::default());
        assert!(result.feasible, "equal exact circles fit without approximation loss");
        assert!((result.layouts[0].used_area - 25.0 * std::f64::consts::PI).abs() < 1e-10);
        let smaller = IrregularProblem {
            bins: vec![IrregularBin { quantity: Some(1), ..bin(circle(5.0, 5.0, 5.0)) }],
            demands: vec![fixed_demand(circle(0.0, 0.0, 2.0), 2)],
        };
        let result = assert_valid(&smaller, IrregularOptions::default());
        assert!(result.feasible);
        let first = &result.layouts[0].placements[0];
        let second = &result.layouts[0].placements[1];
        assert!((first.x - second.x).hypot(first.y - second.y) >= 4.0);
    }

    #[test]
    fn circle_contacts_respect_stock_margins_and_polygon_defects() {
        let mut p = IrregularProblem {
            bins: vec![bin(circle(0., 0., 3.))],
            demands: vec![fixed_demand(circle(0., 0., 2.), 1)],
        };
        let options = IrregularOptions { bin_spacing: 1., ..Default::default() };
        let exact = assert_valid(&p, options.clone());
        assert!(exact.feasible);
        assert_eq!(exact.layouts[0].used_width, 5.);
        p.bins[0].spacing = 1.01;
        let tight = assert_valid(&p, options);
        assert_eq!(tight.unplaced_quantities, [1]);
        assert!(tight.layouts.is_empty());

        p.bins[0] = bin(rectangle(12., 6.));
        p.bins[0].defects.push(rectangle(6., 6.));
        let cut = assert_valid(&p, IrregularOptions { defect_spacing: 1., ..Default::default() });
        assert!(cut.feasible);
        assert!(cut.layouts[0].placements[0].x >= 9.);
    }

    #[test]
    fn circular_arcs_keep_analytic_area_and_a_conservative_envelope() {
        let semicircle = Shape2D {
            components: vec![Polygon2D {
                exterior: Contour2D::Curve {
                    start: Point2D { x: 0.0, y: 0.0 },
                    segments: vec![
                        CurveSegment2D::Line { end: Point2D { x: 4.0, y: 0.0 } },
                        CurveSegment2D::Arc {
                            end: Point2D { x: 0.0, y: 0.0 },
                            center: Point2D { x: 2.0, y: 0.0 },
                            clockwise: false,
                        },
                    ],
                },
                holes: Vec::new(),
            }],
        };
        let problem = IrregularProblem {
            bins: vec![bin(rectangle(5.0, 3.0))],
            demands: vec![fixed_demand(semicircle.clone(), 1)],
        };
        let result = assert_valid(&problem, IrregularOptions::default());
        assert!(result.feasible);
        assert!((result.layouts[0].used_area - 2.0 * std::f64::consts::PI).abs() < 1e-10);
        assert!(result.layouts[0].used_width > 4.0);
        assert!(result.layouts[0].used_height > 2.0);
        let curved_bin = IrregularProblem {
            bins: vec![bin(semicircle.clone())],
            demands: vec![fixed_demand(rectangle(1.0, 0.5), 1)],
        };
        let curved_result = assert_valid(
            &curved_bin,
            IrregularOptions {
                objective: IrregularObjective::OpenDimensionX,
                ..IrregularOptions::default()
            },
        );
        assert!(curved_result.feasible);
        let placement = &curved_result.layouts[0].placements[0];
        assert_eq!(curved_result.layouts[0].used_width, placement.x + 1.0);
        assert_eq!(curved_result.layouts[0].used_height, placement.y + 0.5);
        let exact_box = IrregularProblem {
            bins: vec![bin(rectangle(4.0, 2.0))],
            demands: vec![fixed_demand(semicircle, 1)],
        };
        let result = assert_valid(&exact_box, IrregularOptions::default());
        assert!(!result.feasible, "inscribed arc chords must not permit an unsafe exact fit");
    }

    #[test]
    fn mirroring_and_continuous_interval_samples_use_legal_original_transforms() {
        let stock =
            polygon(&[(0.0, 0.0), (2.0, 0.0), (2.0, 2.0), (1.0, 2.0), (1.0, 1.0), (0.0, 1.0)]);
        let part =
            polygon(&[(0.0, 0.0), (2.0, 0.0), (2.0, 1.0), (1.0, 1.0), (1.0, 2.0), (0.0, 2.0)]);
        let mut problem =
            IrregularProblem { bins: vec![bin(stock)], demands: vec![fixed_demand(part, 1)] };
        assert!(!assert_valid(&problem, IrregularOptions::default()).feasible);
        problem.demands[0].can_mirror = true;
        let result = assert_valid(&problem, IrregularOptions::default());
        assert!(result.feasible);
        assert!(result.layouts[0].placements[0].mirrored);
        assert_eq!(result.layouts[0].used_area, 3.0, "reflected L keeps its material area");
        let mut illegal_reflection = result.clone();
        illegal_reflection.layouts[0].placements[0].mirrored = false;
        assert!(
            validate_irregular(&problem, &illegal_reflection).is_err(),
            "unreflected L cannot occupy the reflected stock"
        );
        let mut reflection_not_allowed = problem.clone();
        reflection_not_allowed.demands[0].can_mirror = false;
        assert!(
            matches!(
                validate_irregular(&reflection_not_allowed, &result),
                Err(crate::BinPackingError::InvalidSolution { reason })
                    if reason == "illegal source translation, rotation or reflection"
            ),
            "revoked reflection permission must reject unchanged valid geometry"
        );

        let interval = IrregularProblem {
            bins: vec![bin(rectangle(3.0, 1.0))],
            demands: vec![IrregularDemand {
                allowed_rotations: vec![RotationRange2D { start: 89.0, end: 91.0 }],
                ..fixed_demand(rectangle(1.0, 3.0), 1)
            }],
        };
        let result = assert_valid(
            &interval,
            IrregularOptions { rotation_step_degrees: 20.0, ..IrregularOptions::default() },
        );
        assert!(result.feasible);
        assert_eq!(result.layouts[0].placements[0].rotation_degrees, 90.0);
        assert!(result.search_truncated);
        for (label, angle) in [("below interval", 88.999), ("above interval", 91.001)] {
            let mut illegal = result.clone();
            illegal.layouts[0].placements[0].rotation_degrees = angle;
            assert!(validate_irregular(&interval, &illegal).is_err(), "{label}");
        }
        for (label, start, end) in
            [("below source interval", 90.001, 91.0), ("above source interval", 89.0, 89.999)]
        {
            let mut restricted = interval.clone();
            restricted.demands[0].allowed_rotations = vec![RotationRange2D { start, end }];
            assert!(
                matches!(
                    validate_irregular(&restricted, &result),
                    Err(crate::BinPackingError::InvalidSolution { reason })
                        if reason == "illegal source translation, rotation or reflection"
                ),
                "{label}: unchanged valid geometry must respect source rotation permission"
            );
        }
    }

    #[test]
    fn count_cost_knapsack_and_open_objectives_influence_construction() {
        assert_eq!(
            serde_json::to_string(&IrregularObjective::OpenDimensionXY)
                .expect("objective wire format"),
            "\"open_dimension_xy\""
        );
        let mut cheap = bin(rectangle(4.0, 4.0));
        cheap.cost = 1.0;
        let mut wide = bin(rectangle(8.0, 4.0));
        wide.cost = 10.0;
        let problem = IrregularProblem {
            bins: vec![cheap, wide],
            demands: vec![fixed_demand(rectangle(4.0, 4.0), 2)],
        };
        let count = assert_valid(&problem, IrregularOptions::default());
        assert_eq!(count.layouts.len(), 1);
        assert_eq!(count.total_cost, 10.0);
        let cost = assert_valid(
            &problem,
            IrregularOptions {
                objective: IrregularObjective::TotalCost,
                ..IrregularOptions::default()
            },
        );
        assert_eq!(cost.layouts.len(), 2);
        assert_eq!(cost.total_cost, 2.0);

        let knapsack = IrregularProblem {
            bins: vec![IrregularBin { quantity: Some(1), ..bin(rectangle(2.0, 2.0)) }],
            demands: vec![
                IrregularDemand { profit: 10.0, ..fixed_demand(rectangle(2.0, 2.0), 1) },
                IrregularDemand { profit: 2.0, ..fixed_demand(rectangle(1.0, 1.0), 4) },
            ],
        };
        let count = assert_valid(&knapsack, IrregularOptions::default());
        let profit = assert_valid(
            &knapsack,
            IrregularOptions {
                objective: IrregularObjective::Knapsack,
                ..IrregularOptions::default()
            },
        );
        assert!(profit.total_profit > count.total_profit);
        assert_eq!(profit.total_profit, 10.0);
        assert_eq!(profit.unplaced_quantities, vec![0, 4]);

        for (objective, width, height, extent) in [
            (IrregularObjective::OpenDimensionX, 10.0, 2.0, (4.0, 2.0)),
            (IrregularObjective::OpenDimensionY, 2.0, 10.0, (2.0, 4.0)),
            (IrregularObjective::OpenDimensionY, 10.0, 10.0, (4.0, 2.0)),
            (IrregularObjective::OpenDimensionXY, 10.0, 2.0, (4.0, 2.0)),
        ] {
            let problem = IrregularProblem {
                bins: vec![bin(rectangle(width, height))],
                demands: vec![fixed_demand(rectangle(2.0, 2.0), 2)],
            };
            let result = assert_valid(
                &problem,
                IrregularOptions { objective, ..IrregularOptions::default() },
            );
            assert!(result.feasible);
            assert_eq!(result.layouts.len(), 1);
            assert_eq!((result.layouts[0].used_width, result.layouts[0].used_height), extent);
        }
    }

    #[test]
    fn exact_fit_exhausts_the_probe_budget_between_orientations() {
        let mut part = fixed_demand(rectangle(2., 1.), 1);
        part.allowed_rotations.push(RotationRange2D { start: 90., end: 90. });
        let problem = IrregularProblem { bins: vec![bin(rectangle(2., 1.))], demands: vec![part] };
        let result =
            assert_valid(&problem, IrregularOptions { max_states: 1, ..Default::default() });
        assert!(result.feasible && result.search_truncated);
        assert_eq!(result.explored_states, 1);
        assert_eq!(result.layouts[0].placements[0].rotation_degrees, 0.);
    }

    #[test]
    fn skipping_the_last_copy_keeps_a_more_profitable_partial_layout() {
        // The small part has higher profit density, but blocks the more
        // valuable full sheet. Neither layout can fit the last demand.
        let problem = IrregularProblem {
            bins: vec![IrregularBin { quantity: Some(1), ..bin(rectangle(2., 2.)) }],
            demands: vec![
                IrregularDemand { profit: 2., ..fixed_demand(rectangle(1., 1.), 1) },
                IrregularDemand { profit: 6., ..fixed_demand(rectangle(2., 2.), 1) },
                fixed_demand(rectangle(3., 3.), 1),
            ],
        };
        let options =
            IrregularOptions { objective: IrregularObjective::Knapsack, ..Default::default() };
        let greedy = assert_valid(&problem, IrregularOptions { max_states: 0, ..options.clone() });
        assert_eq!(greedy.total_profit, 2.);
        let packed = assert_valid(&problem, options);
        assert_eq!(packed.total_profit, 6.);
        assert_eq!(packed.unplaced_quantities, [1, 0, 1]);
    }

    #[test]
    fn compound_components_remain_rigid_and_duplicate_labels_keep_provenance() {
        let mut compound = rectangle(1.0, 2.0);
        compound
            .components
            .extend(polygon(&[(2.0, 0.0), (3.0, 0.0), (3.0, 2.0), (2.0, 2.0)]).components);
        let problem = IrregularProblem {
            bins: vec![IrregularBin { quantity: Some(1), ..bin(rectangle(3.0, 2.0)) }],
            demands: vec![fixed_demand(compound, 1), fixed_demand(rectangle(1.0, 2.0), 1)],
        };
        let result = assert_valid(&problem, IrregularOptions::default());
        assert!(result.feasible);
        assert_eq!(result.unplaced_quantities, vec![0, 0]);
        let inner = result.layouts[0]
            .placements
            .iter()
            .find(|p| p.demand_index == 1)
            .expect("second row provenance");
        assert_eq!((inner.x, inner.y), (1.0, 0.0));
        let encoded = serde_json::to_string(&result).expect("serialize irregular result");
        let decoded: IrregularSolution =
            serde_json::from_str(&encoded).expect("deserialize irregular result");
        validate_irregular(&problem, &decoded).expect("serialized independent readback");

        let mut overlapping = problem;
        let components = &mut overlapping.demands[0].shape.components;
        components[1] = components[0].clone();
        assert!(matches!(
            solve_irregular(overlapping, IrregularOptions::default()),
            Err(crate::BinPackingError::InvalidConstraint { field, .. }) if field == "shape.components"
        ));
    }

    #[test]
    fn fractional_origins_preserve_reconstructed_extents_after_json_readback() {
        let problem = IrregularProblem {
            bins: vec![bin(rectangle(200., 200.))],
            demands: vec![fixed_demand(rectangle(5., 57.), 1)],
        };
        let mut result = assert_valid(&problem, IrregularOptions::default());
        let layout = &mut result.layouts[0];
        // A transverse band from the stand orders. Rounding just the
        // reported height down by one ulp must still fail validation.
        layout.placements[0].y = 133.66666666666666;
        layout.used_height = layout.placements[0].y + 57.;
        validate_irregular(&problem, &result).expect("fractional contact");
        let wire = serde_json::to_vec(&result).expect("serialize");
        let mut decoded: IrregularSolution = serde_json::from_slice(&wire).expect("deserialize");
        validate_irregular(&problem, &decoded).expect("exact readback");
        decoded.layouts[0].used_height = decoded.layouts[0].used_height.next_down();
        assert!(validate_irregular(&problem, &decoded).is_err());
    }

    #[test]
    fn independent_validator_rejects_geometry_transform_inventory_and_total_corruption() {
        let problem = IrregularProblem {
            bins: vec![IrregularBin { quantity: Some(1), ..bin(rectangle(4.0, 2.0)) }],
            demands: vec![fixed_demand(rectangle(2.0, 2.0), 2)],
        };
        let result = assert_valid(&problem, IrregularOptions::default());
        let mut corruptions = Vec::new();
        let mut corrupt = result.clone();
        corrupt.layouts[0].placements[1].x = corrupt.layouts[0].placements[0].x;
        corruptions.push(corrupt);
        let mut corrupt = result.clone();
        corrupt.layouts[0].placements[0].mirrored = true;
        corruptions.push(corrupt);
        let mut corrupt = result.clone();
        corrupt.layouts[0].placements[0].rotation_degrees = 360.0;
        corruptions.push(corrupt);
        let mut corrupt = result.clone();
        corrupt.layouts[0].placements[0].demand_index = 1;
        corruptions.push(corrupt);
        let mut corrupt = result.clone();
        corrupt.layouts[0].placements[0].y = f64::NAN;
        corruptions.push(corrupt);
        let mut corrupt = result.clone();
        corrupt.layouts[0].placements[0].y = 1.0;
        corruptions.push(corrupt);
        let mut corrupt = result.clone();
        corrupt.layouts[0].used_area += 1.0;
        corruptions.push(corrupt);
        let mut corrupt = result.clone();
        corrupt.layouts[0].used_width += 1.0;
        corruptions.push(corrupt);
        let mut corrupt = result.clone();
        corrupt.total_cost += 1.0;
        corruptions.push(corrupt);
        let mut corrupt = result.clone();
        corrupt.total_profit += 1.0;
        corruptions.push(corrupt);
        let mut corrupt = result.clone();
        corrupt.unplaced_quantities[0] = 1;
        corruptions.push(corrupt);
        let mut corrupt = result.clone();
        corrupt.layouts.push(corrupt.layouts[0].clone());
        corruptions.push(corrupt);
        for corrupted in corruptions {
            assert!(matches!(
                validate_irregular(&problem, &corrupted),
                Err(crate::BinPackingError::InvalidSolution { .. })
            ));
        }
    }

    #[test]
    fn malformed_shapes_and_unbounded_controls_fail_at_the_public_boundary() {
        let good = IrregularProblem {
            bins: vec![bin(rectangle(4.0, 4.0))],
            demands: vec![fixed_demand(rectangle(1.0, 1.0), 1)],
        };
        let mut malformed = Vec::new();
        let mut problem = good.clone();
        problem.demands[0].shape = polygon(&[(0.0, 0.0), (2.0, 2.0), (0.0, 2.0), (2.0, 0.0)]);
        malformed.push(problem);
        let mut problem = good.clone();
        problem.demands[0].shape.components[0]
            .holes
            .push(Contour2D::Circle { center: Point2D { x: 3.0, y: 3.0 }, radius: 0.2 });
        malformed.push(problem);
        let mut problem = good.clone();
        problem.demands[0].shape = circle(0.0, 0.0, f64::INFINITY);
        malformed.push(problem);
        let mut problem = good.clone();
        problem.demands[0].profit = f64::NAN;
        malformed.push(problem);
        let mut problem = good.clone();
        problem.bins[0].cost = -1.0;
        malformed.push(problem);
        let mut problem = good.clone();
        problem.demands[0].shape = polygon(&[(0.0, 0.0), (f64::NAN, 0.0), (0.0, 1.0)]);
        malformed.push(problem);
        let mut problem = good.clone();
        problem.demands[0].shape = rectangle(1_000_001.0, 1.0);
        malformed.push(problem);
        let mut problem = good.clone();
        problem.demands[0].allowed_rotations.clear();
        malformed.push(problem);
        let mut problem = good.clone();
        problem.demands[0].shape = circle(0.0, 0.0, 1.0);
        problem.demands[0].allowed_rotations.push(RotationRange2D { start: 10.0, end: 9.0 });
        malformed.push(problem);
        let mut problem = good.clone();
        problem.demands[0].quantity = 1_000_001;
        malformed.push(problem);
        for problem in malformed {
            assert!(matches!(
                solve_irregular(problem, IrregularOptions::default()),
                Err(crate::BinPackingError::InvalidConstraint { .. })
            ));
        }
        for options in [
            IrregularOptions { max_states: 200_001, ..IrregularOptions::default() },
            IrregularOptions { beam_width: 0, ..IrregularOptions::default() },
            IrregularOptions { item_spacing: -1.0, ..IrregularOptions::default() },
            IrregularOptions { curve_tolerance: f64::NAN, ..IrregularOptions::default() },
        ] {
            assert!(solve_irregular(good.clone(), options).is_err());
        }
    }

    #[test]
    fn exhausted_search_retains_completed_baseline_and_explicit_shortfall() {
        let problem = IrregularProblem {
            bins: vec![IrregularBin { quantity: Some(1), ..bin(rectangle(4.0, 2.0)) }],
            demands: vec![fixed_demand(rectangle(2.0, 2.0), 3)],
        };
        for max_states in [0, 1, 16] {
            let result = assert_valid(
                &problem,
                IrregularOptions { max_states, ..IrregularOptions::default() },
            );
            assert_eq!(result.unplaced_quantities, vec![1]);
            assert_eq!(result.layouts[0].placements.len(), 2);
            assert!(result.explored_states <= max_states);
            assert!(result.construction_probes <= 32_768);
            assert!(result.search_truncated);
            assert_eq!(
                result,
                assert_valid(&problem, result.options.clone()),
                "deterministic bounded search"
            );
        }
        let unavailable = IrregularProblem {
            bins: vec![IrregularBin { quantity: Some(0), ..bin(rectangle(4.0, 2.0)) }],
            ..problem
        };
        let result = assert_valid(&unavailable, IrregularOptions::default());
        assert!(result.layouts.is_empty());
        assert_eq!(result.unplaced_quantities, vec![3]);
    }

    fn polygon_ring_contains(contour: &Contour2D, point: Point2D) -> bool {
        let Contour2D::Polygon { vertices } = contour else {
            return false;
        };
        let mut inside = false;
        for (first, second) in vertices.iter().zip(vertices.iter().cycle().skip(1)) {
            if (first.y > point.y) != (second.y > point.y)
                && point.x
                    < first.x + (point.y - first.y) * (second.x - first.x) / (second.y - first.y)
            {
                inside = !inside;
            }
        }
        inside
    }

    // A separate ray-crossing occupancy oracle deliberately does not call geo
    // or the production reconstruction/containment helpers.
    fn polygon_material_at(shape: &Shape2D, point: Point2D) -> bool {
        shape.components.iter().any(|component| {
            polygon_ring_contains(&component.exterior, point)
                && !component.holes.iter().any(|hole| polygon_ring_contains(hole, point))
        })
    }

    #[test]
    fn integer_contact_layouts_match_an_independent_cell_occupancy_oracle() {
        let mut holed = rectangle(3.0, 3.0);
        holed.components[0].holes.push(Contour2D::Polygon {
            vertices: vec![
                Point2D { x: 1.0, y: 1.0 },
                Point2D { x: 2.0, y: 1.0 },
                Point2D { x: 2.0, y: 2.0 },
                Point2D { x: 1.0, y: 2.0 },
            ],
        });
        let fixtures = [
            IrregularProblem {
                bins: vec![bin(rectangle(2.0, 3.0))],
                demands: vec![IrregularDemand {
                    allowed_rotations: [0.0, 90.0, 180.0, 270.0]
                        .into_iter()
                        .map(|angle| RotationRange2D { start: angle, end: angle })
                        .collect(),
                    ..fixed_demand(
                        polygon(&[
                            (0.0, 0.0),
                            (2.0, 0.0),
                            (2.0, 1.0),
                            (1.0, 1.0),
                            (1.0, 2.0),
                            (0.0, 2.0),
                        ]),
                        2,
                    )
                }],
            },
            IrregularProblem {
                bins: vec![bin(rectangle(3.0, 3.0))],
                demands: vec![fixed_demand(holed, 1), fixed_demand(rectangle(1.0, 1.0), 1)],
            },
        ];
        for problem in fixtures {
            let result = assert_valid(&problem, IrregularOptions::default());
            assert!(result.feasible);
            assert_eq!(result.layouts.len(), 1);
            let mut occupied = 0usize;
            for x in 0..12 {
                for y in 0..12 {
                    let world =
                        Point2D { x: f64::from(x) / 4.0 + 0.125, y: f64::from(y) / 4.0 + 0.125 };
                    let mut material_count = 0;
                    for placement in &result.layouts[0].placements {
                        assert_eq!(placement.x.fract(), 0.0);
                        assert_eq!(placement.y.fract(), 0.0);
                        let dx = world.x - placement.x;
                        let dy = world.y - placement.y;
                        let (x, y) = match placement.rotation_degrees as u32 {
                            0 => (dx, dy),
                            90 => (dy, -dx),
                            180 => (-dx, -dy),
                            270 => (-dy, dx),
                            _ => {
                                assert_eq!(placement.rotation_degrees, 0.0);
                                (dx, dy)
                            }
                        };
                        let local = Point2D { x: if placement.mirrored { -x } else { x }, y };
                        material_count += usize::from(polygon_material_at(
                            &problem.demands[placement.demand_index].shape,
                            local,
                        ));
                    }
                    assert!(material_count <= 1, "independent material occupancy overlap");
                    if material_count == 1 {
                        assert!(polygon_material_at(&problem.bins[0].shape, world));
                        occupied += 1;
                    }
                }
            }
            assert_eq!(occupied as f64 / 16.0, result.layouts[0].used_area);
        }
    }

    #[test]
    fn analytic_arc_validation_rejects_crossings_overlap_radius_and_tolerance_errors() {
        let mut problem = IrregularProblem {
            bins: vec![bin(rectangle(10.0, 10.0))],
            demands: vec![fixed_demand(rectangle(1.0, 1.0), 1)],
        };
        for segments in [
            vec![
                CurveSegment2D::Arc {
                    end: Point2D { x: 0.0, y: 1.0 },
                    center: Point2D { x: 0.0, y: 0.0 },
                    clockwise: false,
                },
                CurveSegment2D::Line { end: Point2D { x: 1.0, y: 0.0 } },
            ],
            vec![
                CurveSegment2D::Arc {
                    end: Point2D { x: -1.0, y: 0.0 },
                    center: Point2D { x: 0.0, y: 0.0 },
                    clockwise: false,
                },
                CurveSegment2D::Arc {
                    end: Point2D { x: 0.0, y: 1.0 },
                    center: Point2D { x: 0.0, y: 0.0 },
                    clockwise: true,
                },
                CurveSegment2D::Line { end: Point2D { x: 1.0, y: 0.0 } },
            ],
            vec![
                CurveSegment2D::Arc {
                    end: Point2D { x: -1.0, y: 0.0 },
                    center: Point2D { x: 0.0, y: 0.0 },
                    clockwise: false,
                },
                CurveSegment2D::Line { end: Point2D { x: 0.0, y: 2.0 } },
                CurveSegment2D::Line { end: Point2D { x: 1.0, y: 0.0 } },
            ],
        ]
        .into_iter()
        .enumerate()
        {
            let (index, mut segments) = segments;
            if index == 0
                && let CurveSegment2D::Arc { end, .. } = &mut segments[0]
            {
                end.y = 2.0;
            }
            problem.demands[0].shape.components[0].exterior =
                Contour2D::Curve { start: Point2D { x: 1.0, y: 0.0 }, segments };
            assert!(matches!(
                solve_irregular(problem.clone(), IrregularOptions::default()),
                Err(crate::BinPackingError::InvalidConstraint { .. })
            ));
        }
        problem.demands[0].shape = circle(0.0, 0.0, 10.0);
        assert!(
            solve_irregular(
                problem,
                IrregularOptions { curve_tolerance: 1e-8, ..IrregularOptions::default() }
            )
            .is_err()
        );
    }

    #[test]
    fn rounded_collapsed_transforms_return_a_valid_partial_result() {
        let problem = IrregularProblem {
            bins: vec![bin(polygon(&[
                (0.0, 1_000_000.0),
                (2.0, 1_000_000.0),
                (2.0, 999_999.0),
                (0.0, 999_999.0),
            ]))],
            demands: vec![fixed_demand(rectangle(1.0, 1e-12), 1)],
        };
        let result = assert_valid(&problem, IrregularOptions::default());
        assert_eq!(result.unplaced_quantities, vec![1]);
    }

    #[test]
    fn contact_vertex_sampling_always_marks_search_truncated() {
        for vertices in 64..=68 {
            let points: Vec<_> = (0..vertices)
                .map(|index| {
                    let (sin, cos) =
                        (std::f64::consts::TAU * f64::from(index) / f64::from(vertices)).sin_cos();
                    (0.9 * cos, 0.9 * sin)
                })
                .collect();
            let problem = IrregularProblem {
                bins: vec![IrregularBin { quantity: Some(1), ..bin(rectangle(2.0, 2.0)) }],
                demands: vec![fixed_demand(polygon(&points), 1)],
            };
            let result = assert_valid(
                &problem,
                IrregularOptions {
                    max_states: 200_000,
                    beam_width: 32,
                    max_candidates_per_item: 512,
                    ..IrregularOptions::default()
                },
            );
            assert!(result.feasible);
            assert_eq!(
                result.search_truncated,
                vertices > 64,
                "sampling status must match the actual unique vertex count {vertices}"
            );
        }
    }

    #[test]
    fn irregular_wire_inputs_reject_unknown_physical_fields() {
        let problem = IrregularProblem {
            bins: vec![bin(rectangle(2.0, 2.0))],
            demands: vec![fixed_demand(rectangle(1.0, 1.0), 1)],
        };
        let original = serde_json::to_value(problem).expect("problem wire format");
        let mut invalid = Vec::new();
        let mut value = original.clone();
        value["demands"][0]["item_clearance"] = serde_json::json!(1);
        invalid.push(value);
        let mut value = original.clone();
        value["bins"][0]["shape"]["components"][0]["exterior"]["ignored_holes"] =
            serde_json::json!([]);
        invalid.push(value);
        let mut value = original;
        value["demands"][0]["allowed_rotations"][0]["mirror"] = serde_json::json!(false);
        invalid.push(value);
        for value in invalid {
            assert!(serde_json::from_value::<IrregularProblem>(value).is_err());
        }
        let mut options =
            serde_json::to_value(IrregularOptions::default()).expect("options wire format");
        options["defect_clearance"] = serde_json::json!(1);
        assert!(serde_json::from_value::<IrregularOptions>(options).is_err());
    }

    #[test]
    fn two_arc_lens_area_matches_the_circle_intersection_formula_for_both_windings() {
        let height = 3.0_f64.sqrt() / 2.0;
        let lower = Point2D { x: 0.5, y: -height };
        let upper = Point2D { x: 0.5, y: height };
        for clockwise in [false, true] {
            let (start, end) = if clockwise { (upper, lower) } else { (lower, upper) };
            let lens = curve(
                start,
                vec![
                    CurveSegment2D::Arc { end, center: Point2D { x: 0.0, y: 0.0 }, clockwise },
                    CurveSegment2D::Arc {
                        end: start,
                        center: Point2D { x: 1.0, y: 0.0 },
                        clockwise,
                    },
                ],
            );
            let problem = IrregularProblem {
                bins: vec![bin(rectangle(3.0, 3.0))],
                demands: vec![fixed_demand(lens, 1)],
            };
            let result = assert_valid(&problem, IrregularOptions::default());
            assert!(result.feasible);
            // Intersection area of two unit disks whose centers are one unit apart.
            let analytic_area = 2.0 * std::f64::consts::PI / 3.0 - height;
            assert!((result.layouts[0].used_area - analytic_area).abs() < 1e-12);
        }
    }

    #[test]
    fn full_circle_and_two_semicircle_curves_preserve_area_in_either_direction() {
        let start = Point2D { x: 1.0, y: 0.0 };
        for clockwise in [false, true] {
            for split in [false, true] {
                let endpoints =
                    if split { vec![Point2D { x: -1.0, y: 0.0 }, start] } else { vec![start] };
                let round = curve(
                    start,
                    endpoints
                        .into_iter()
                        .map(|end| CurveSegment2D::Arc {
                            end,
                            center: Point2D { x: 0.0, y: 0.0 },
                            clockwise,
                        })
                        .collect(),
                );
                let problem = IrregularProblem {
                    bins: vec![bin(rectangle(3.0, 3.0))],
                    demands: vec![fixed_demand(round, 1)],
                };
                let result = assert_valid(&problem, IrregularOptions::default());
                assert!(result.feasible);
                assert!((result.layouts[0].used_area - std::f64::consts::PI).abs() < 1e-12);
            }
        }
    }

    #[test]
    fn disjoint_and_intersecting_support_circles_do_not_make_capsule_arcs_cross() {
        for half_length in [0.25, 0.5, 1.0, 1.5] {
            let capsule = curve(
                Point2D { x: -half_length, y: -1.0 },
                vec![
                    CurveSegment2D::Line { end: Point2D { x: half_length, y: -1.0 } },
                    CurveSegment2D::Arc {
                        end: Point2D { x: half_length, y: 1.0 },
                        center: Point2D { x: half_length, y: 0.0 },
                        clockwise: false,
                    },
                    CurveSegment2D::Line { end: Point2D { x: -half_length, y: 1.0 } },
                    CurveSegment2D::Arc {
                        end: Point2D { x: -half_length, y: -1.0 },
                        center: Point2D { x: -half_length, y: 0.0 },
                        clockwise: false,
                    },
                ],
            );
            let problem = IrregularProblem {
                bins: vec![bin(rectangle(6.0, 3.0))],
                demands: vec![fixed_demand(capsule, 1)],
            };
            let result = assert_valid(&problem, IrregularOptions::default());
            assert!(result.feasible);
            let rectangle_and_two_half_disks = 4.0 * half_length + std::f64::consts::PI;
            assert!((result.layouts[0].used_area - rectangle_and_two_half_disks).abs() < 1e-12);
        }
    }

    #[test]
    fn annular_sector_with_concentric_arcs_has_the_independent_sector_area() {
        let sector = curve(
            Point2D { x: 2.0, y: 0.0 },
            vec![
                CurveSegment2D::Arc {
                    end: Point2D { x: 0.0, y: 2.0 },
                    center: Point2D { x: 0.0, y: 0.0 },
                    clockwise: false,
                },
                CurveSegment2D::Line { end: Point2D { x: 0.0, y: 1.0 } },
                CurveSegment2D::Arc {
                    end: Point2D { x: 1.0, y: 0.0 },
                    center: Point2D { x: 0.0, y: 0.0 },
                    clockwise: true,
                },
                CurveSegment2D::Line { end: Point2D { x: 2.0, y: 0.0 } },
            ],
        );
        let problem = IrregularProblem {
            bins: vec![bin(rectangle(3.0, 3.0))],
            demands: vec![fixed_demand(sector, 1)],
        };
        let result = assert_valid(&problem, IrregularOptions::default());
        assert!(result.feasible);
        assert!((result.layouts[0].used_area - 3.0 * std::f64::consts::PI / 4.0).abs() < 1e-12);
    }

    #[test]
    fn exact_circle_validator_matches_independent_clearance_inequalities() {
        let problem = IrregularProblem {
            bins: vec![IrregularBin { quantity: Some(1), ..bin(circle(0.0, 0.0, 5.0)) }],
            demands: vec![fixed_demand(circle(0.0, 0.0, 1.0), 2)],
        };
        let baseline = assert_valid(&problem, IrregularOptions::default());
        assert!(baseline.feasible);
        assert_eq!(baseline.layouts.len(), 1);
        for (item_spacing, bin_spacing) in [(0.0, 0.0), (0.5, 0.0), (0.0, 0.5), (0.5, 0.5)] {
            for x in -4..=4 {
                for y in -4..=4 {
                    let x = f64::from(x);
                    let y = f64::from(y);
                    let mut candidate = baseline.clone();
                    candidate.options.item_spacing = item_spacing;
                    candidate.options.bin_spacing = bin_spacing;
                    candidate.layouts[0].placements[0].x = -2.0;
                    candidate.layouts[0].placements[0].y = 0.0;
                    candidate.layouts[0].placements[1].x = x;
                    candidate.layouts[0].placements[1].y = y;
                    candidate.layouts[0].used_width = (-2.0_f64).max(x) + 6.0;
                    candidate.layouts[0].used_height = 0.0_f64.max(y) + 6.0;
                    let fits_bin = x.hypot(y) + 1.0 + bin_spacing <= 5.0;
                    let clears_first_item = (x + 2.0).hypot(y) >= 2.0 + item_spacing;
                    assert_eq!(
                        validate_irregular(&problem, &candidate).is_ok(),
                        fits_bin && clears_first_item,
                        "circle ({x},{y}), item clearance {item_spacing}, bin clearance {bin_spacing}"
                    );
                }
            }
        }
    }

    #[test]
    fn polygon_holes_must_be_strictly_inside_their_exterior() {
        let mut cases = Vec::new();
        for hole_x in [0.0, 0.000001, 0.25] {
            cases.push((
                vec![
                    Point2D { x: hole_x, y: 2.0 },
                    Point2D { x: 1.0, y: 1.0 },
                    Point2D { x: 2.0, y: 2.0 },
                    Point2D { x: 1.0, y: 3.0 },
                ],
                hole_x > 0.0,
            ));
        }
        cases.push((
            vec![
                Point2D { x: 0.0, y: 1.0 },
                Point2D { x: 1.0, y: 1.0 },
                Point2D { x: 1.0, y: 3.0 },
                Point2D { x: 0.0, y: 3.0 },
            ],
            false,
        ));
        for (vertices, strictly_inside) in cases {
            let mut shape = rectangle(4.0, 4.0);
            shape.components[0].holes.push(Contour2D::Polygon { vertices });
            for hole_on_bin in [false, true] {
                let problem = if hole_on_bin {
                    IrregularProblem {
                        bins: vec![bin(shape.clone())],
                        demands: vec![fixed_demand(rectangle(0.5, 0.5), 1)],
                    }
                } else {
                    IrregularProblem {
                        bins: vec![bin(rectangle(5.0, 5.0))],
                        demands: vec![fixed_demand(shape.clone(), 1)],
                    }
                };
                let result = solve_irregular(problem.clone(), IrregularOptions::default());
                if !strictly_inside {
                    assert!(
                        matches!(result, Err(crate::BinPackingError::InvalidConstraint { .. })),
                        "a source hole touching its exterior must be rejected"
                    );
                } else {
                    let result = result.expect("strictly interior polygon hole");
                    assert!(result.feasible);
                    validate_irregular(&problem, &result).expect("strict hole readback");
                }
            }
        }
    }

    #[test]
    fn circular_holes_and_rigid_components_reject_uncertain_separation() {
        for gap in [0.03125, 0.125] {
            let mut annulus = circle(0.0, 0.0, 3.0);
            annulus.components[0]
                .holes
                .push(Contour2D::Circle { center: Point2D { x: 0.0, y: 0.0 }, radius: 3.0 - gap });
            let mut compound = circle(0.0, 0.0, 0.5);
            compound.components.extend(circle(1.0 + gap, 0.0, 0.5).components);
            for shape in [annulus, compound] {
                let problem = IrregularProblem {
                    bins: vec![bin(rectangle(8.0, 8.0))],
                    demands: vec![fixed_demand(shape, 1)],
                };
                let result = solve_irregular(problem.clone(), IrregularOptions::default());
                if gap < 0.04 {
                    assert!(matches!(
                        result,
                        Err(crate::BinPackingError::InvalidConstraint { field, .. })
                            if field == "curve_tolerance"
                    ));
                } else {
                    let result = result.expect("resolved curved topology");
                    assert!(result.feasible);
                    validate_irregular(&problem, &result).expect("curved topology readback");
                }
            }
        }
    }

    #[test]
    fn circular_bin_hole_readback_satisfies_exact_radial_bounds() {
        let mut annulus = circle(0.0, 0.0, 3.0);
        annulus.components[0]
            .holes
            .push(Contour2D::Circle { center: Point2D { x: 0.0, y: 0.0 }, radius: 1.0 });
        let problem = IrregularProblem {
            bins: vec![IrregularBin { quantity: Some(1), ..bin(annulus) }],
            demands: vec![fixed_demand(circle(0.0, 0.0, 0.5), 2)],
        };
        let result = assert_valid(&problem, IrregularOptions::default());
        assert!(result.feasible);
        for placement in &result.layouts[0].placements {
            let radial_distance = placement.x.hypot(placement.y);
            assert!(radial_distance - 0.5 >= 1.0, "source circle must clear the original hole");
            assert!(radial_distance + 0.5 <= 3.0, "source circle must remain in the original bin");
        }
    }

    #[test]
    fn malformed_contours_and_nonfinite_or_overflowing_values_have_structured_errors() {
        let good = IrregularProblem {
            bins: vec![bin(rectangle(8.0, 8.0))],
            demands: vec![fixed_demand(rectangle(1.0, 1.0), 1)],
        };
        for shape in [
            Shape2D { components: Vec::new() },
            polygon(&[(0.0, 0.0), (1.0, 0.0)]),
            polygon(&[(0.0, 0.0), (1.0, 0.0), (1.0, 0.0), (0.0, 1.0)]),
            polygon(&[(0.0, 0.0), (1.0, 0.0), (0.0, 0.0)]),
            curve(Point2D { x: 0.0, y: 0.0 }, Vec::new()),
            curve(
                Point2D { x: 0.0, y: 0.0 },
                vec![CurveSegment2D::Line { end: Point2D { x: 0.0, y: 0.0 } }],
            ),
            curve(
                Point2D { x: 0.0, y: 0.0 },
                vec![CurveSegment2D::Line { end: Point2D { x: 1.0, y: 0.0 } }],
            ),
            curve(
                Point2D { x: 0.0, y: 0.0 },
                vec![CurveSegment2D::Arc {
                    end: Point2D { x: 0.0, y: 0.0 },
                    center: Point2D { x: 0.0, y: 0.0 },
                    clockwise: false,
                }],
            ),
            circle(1_000_000.0, 0.0, 1.0),
        ] {
            let mut problem = good.clone();
            problem.demands[0].shape = shape;
            assert!(matches!(
                solve_irregular(problem, IrregularOptions::default()),
                Err(crate::BinPackingError::InvalidConstraint { .. })
            ));
        }
        for value in [f64::INFINITY, f64::MAX] {
            let mut problem = good.clone();
            problem.bins[0].cost = value;
            assert!(matches!(
                solve_irregular(problem, IrregularOptions::default()),
                Err(crate::BinPackingError::InvalidConstraint { .. })
            ));
            let mut problem = good.clone();
            problem.demands[0].profit = value;
            assert!(matches!(
                solve_irregular(problem, IrregularOptions::default()),
                Err(crate::BinPackingError::InvalidConstraint { .. })
            ));
        }
        for options in [
            IrregularOptions { max_candidates_per_item: 0, ..IrregularOptions::default() },
            IrregularOptions { max_orientations: 0, ..IrregularOptions::default() },
            IrregularOptions { rotation_step_degrees: 0.0, ..IrregularOptions::default() },
            IrregularOptions { bin_spacing: f64::INFINITY, ..IrregularOptions::default() },
            IrregularOptions { defect_spacing: f64::NAN, ..IrregularOptions::default() },
        ] {
            assert!(matches!(
                solve_irregular(good.clone(), options),
                Err(crate::BinPackingError::InvalidConstraint { .. })
            ));
        }
    }

    #[test]
    fn independent_readback_rejects_forged_budgets_inventory_and_feasibility_metadata() {
        let problem = IrregularProblem {
            bins: vec![IrregularBin { quantity: Some(2), ..bin(rectangle(1.0, 1.0)) }],
            demands: vec![fixed_demand(rectangle(1.0, 1.0), 2)],
        };
        let baseline = assert_valid(&problem, IrregularOptions::default());
        assert!(baseline.feasible);
        assert_eq!(baseline.layouts.len(), 2);
        let mutations: [fn(&mut IrregularSolution); 11] = [
            |result| result.algorithm.clear(),
            |result| result.unplaced_quantities.clear(),
            |result| result.explored_states = result.options.max_states.saturating_add(1),
            |result| result.construction_probes = 32_769,
            |result| result.layouts[0].bin_index = usize::MAX,
            |result| result.layouts[0].placements.clear(),
            |result| result.layouts.push(result.layouts[0].clone()),
            |result| {
                let placement = result.layouts[0].placements[0].clone();
                result.layouts[0].placements.resize(3, placement);
            },
            |result| result.feasible = false,
            |result| result.layouts[0].used_height = f64::NAN,
            |result| result.options.objective = IrregularObjective::OpenDimensionX,
        ];
        for (index, mutate) in mutations.into_iter().enumerate() {
            let mut corrupt = baseline.clone();
            mutate(&mut corrupt);
            assert!(
                matches!(
                    validate_irregular(&problem, &corrupt),
                    Err(crate::BinPackingError::InvalidSolution { .. })
                ),
                "forged result {index} must be rejected"
            );
        }

        let separate_sources = IrregularProblem {
            bins: vec![IrregularBin { quantity: Some(2), ..bin(rectangle(1.0, 1.0)) }],
            demands: vec![fixed_demand(rectangle(1.0, 1.0), 1); 2],
        };
        let valid = assert_valid(&separate_sources, IrregularOptions::default());
        assert_eq!(valid.layouts.len(), 2, "one unit of stock per source copy");
        assert_eq!(valid.unplaced_quantities, vec![0, 0], "both source copies accounted for");
        let mut duplicate = valid.clone();
        duplicate.layouts[1].placements[0].demand_index =
            duplicate.layouts[0].placements[0].demand_index;
        assert!(
            matches!(
                validate_irregular(&separate_sources, &duplicate),
                Err(crate::BinPackingError::InvalidSolution { reason })
                    if reason == "source demand was placed too many times"
            ),
            "a second identical shape cannot consume the first source twice"
        );

        let contact = IrregularProblem {
            bins: vec![IrregularBin { quantity: Some(1), ..bin(rectangle(2.0, 1.0)) }],
            demands: vec![fixed_demand(rectangle(1.0, 1.0), 2)],
        };
        let touching = assert_valid(&contact, IrregularOptions::default());
        let placements = &touching.layouts[0].placements;
        assert_eq!(placements.len(), 2, "both unit squares fit at contact");
        assert_eq!((placements[0].x - placements[1].x).abs(), 1.0, "unit squares touch");
        assert_eq!(touching.layouts[0].used_area, 2.0, "two unit squares cover the stock");
        let mut overlapping = touching.clone();
        overlapping.layouts[0].placements[1].x = overlapping.layouts[0].placements[0].x;
        assert!(
            validate_irregular(&contact, &overlapping).is_err(),
            "coincident unit squares overlap even though each is inside the stock"
        );
    }

    #[test]
    fn omitted_wire_controls_use_documented_cost_profit_inventory_and_rotation_defaults() {
        let encoded = serde_json::json!({
            "bins": [{ "name": "stock", "shape": rectangle(1.0, 1.0) }],
            "demands": [{ "name": "part", "shape": rectangle(1.0, 1.0), "quantity": 2 }]
        });
        let problem: IrregularProblem =
            serde_json::from_value(encoded).expect("minimal wire input");
        let options: IrregularOptions = serde_json::from_str("{}").expect("default wire options");
        assert_eq!(options, IrregularOptions::default());
        assert_eq!(problem.bins[0].quantity, None);
        assert_eq!(
            problem.demands[0].allowed_rotations,
            vec![RotationRange2D { start: 0.0, end: 0.0 }]
        );
        assert!(!problem.demands[0].can_mirror);
        let result = assert_valid(&problem, options);
        assert!(result.feasible);
        assert_eq!(result.layouts.len(), 2);
        assert_eq!(result.total_cost, 2.0);
        assert_eq!(result.total_profit, 2.0);
    }

    #[test]
    fn terra_batch2_total_quantity_and_open_objective_limits() {
        let mut problem = IrregularProblem {
            bins: vec![bin(rectangle(4.0, 4.0))],
            demands: vec![fixed_demand(rectangle(1.0, 1.0), 500_001); 2],
        };
        assert!(matches!(
            solve_irregular(problem.clone(), IrregularOptions::default()),
            Err(crate::BinPackingError::InvalidConstraint { field, .. })
                if field == "demands.quantity"
        ));
        problem.demands[1].quantity = 1;
        problem.bins.push(bin(rectangle(4.0, 4.0)));
        for objective in [
            IrregularObjective::OpenDimensionX,
            IrregularObjective::OpenDimensionY,
            IrregularObjective::OpenDimensionXY,
        ] {
            assert!(matches!(
                solve_irregular(problem.clone(), IrregularOptions { objective, ..IrregularOptions::default() }),
                Err(crate::BinPackingError::InvalidConstraint { field, .. }) if field == "objective"
            ));
        }
    }

    #[test]
    fn terra_batch2_defect_outside_stock_is_rejected() {
        let mut stock = bin(rectangle(4.0, 4.0));
        stock.defects.push(polygon(&[(3.0, 3.0), (5.0, 3.0), (5.0, 4.0), (3.0, 4.0)]));
        let problem = IrregularProblem {
            bins: vec![stock],
            demands: vec![fixed_demand(rectangle(1.0, 1.0), 1)],
        };
        assert!(matches!(
            solve_irregular(problem, IrregularOptions::default()),
            Err(crate::BinPackingError::InvalidConstraint { field, .. }) if field == "bins.defects"
        ));
    }

    #[test]
    fn terra_batch2_orientation_cap_counts_reflections() {
        let problem = IrregularProblem {
            bins: vec![bin(rectangle(4.0, 4.0))],
            demands: vec![IrregularDemand {
                can_mirror: true,
                allowed_rotations: vec![
                    RotationRange2D { start: 0.0, end: 0.0 },
                    RotationRange2D { start: 90.0, end: 90.0 },
                ],
                ..fixed_demand(rectangle(1.0, 2.0), 1)
            }],
        };
        let options = IrregularOptions { max_orientations: 3, ..IrregularOptions::default() };
        assert!(matches!(
            solve_irregular(problem.clone(), options),
            Err(crate::BinPackingError::InvalidConstraint { field, .. }) if field == "max_orientations"
        ));
        let result = assert_valid(
            &problem,
            IrregularOptions { max_orientations: 4, ..IrregularOptions::default() },
        );
        assert!(result.feasible);
        assert_eq!(result.layouts[0].placements.len(), 1);
    }

    #[test]
    fn terra_batch2_partial_inventory_preserves_source_counts_and_options() {
        let problem = IrregularProblem {
            bins: vec![IrregularBin { quantity: Some(1), cost: 3.0, ..bin(rectangle(1.0, 1.0)) }],
            demands: vec![
                IrregularDemand { profit: 2.0, ..fixed_demand(rectangle(1.0, 1.0), 1) },
                IrregularDemand { profit: 7.0, ..fixed_demand(rectangle(1.0, 1.0), 1) },
            ],
        };
        let options = IrregularOptions {
            objective: IrregularObjective::Knapsack,
            max_states: 0,
            ..IrregularOptions::default()
        };
        let result = assert_valid(&problem, options.clone());
        assert_eq!(result.options, options);
        assert!(!result.feasible);
        assert_eq!(result.layouts.len(), 1);
        let index = result.layouts[0].placements[0].demand_index;
        assert!(index < 2);
        assert_eq!(result.unplaced_quantities[index], 0);
        assert_eq!(result.unplaced_quantities[1 - index], 1);
        assert_eq!(result.total_cost, 3.0);
        assert_eq!(result.total_profit, problem.demands[index].profit);
        assert_eq!(result.explored_states, 0);
    }

    #[test]
    fn input_boundary_matrix_reports_the_specific_constraint() {
        let good = IrregularProblem {
            bins: vec![bin(rectangle(4.0, 4.0))],
            demands: vec![fixed_demand(rectangle(1.0, 1.0), 1)],
        };
        let valid = assert_valid(&good, IrregularOptions::default());
        assert!(valid.feasible);
        let mut cases: Vec<(IrregularProblem, &str, &str)> = Vec::new();
        let problem_reason =
            "requires 1..=64 stocks, 1..=10000 demands and 1..=1000000 copies per row";
        for mutate in [
            (|p: &mut IrregularProblem| p.bins.clear()) as fn(&mut IrregularProblem),
            |p| p.bins = vec![p.bins[0].clone(); 65],
            |p| p.demands.clear(),
            |p| p.demands = vec![p.demands[0].clone(); 10_001],
            |p| p.demands[0].quantity = 0,
            |p| p.demands[0].quantity = 1_000_001,
        ] {
            let mut problem = good.clone();
            mutate(&mut problem);
            cases.push((problem, "problem", problem_reason));
        }
        for mutate in [
            (|p: &mut IrregularProblem| p.bins[0].name = "  ".into()) as fn(&mut IrregularProblem),
            |p| p.bins[0].cost = -1.0,
            |p| p.bins[0].spacing = f64::NAN,
            |p| p.bins[0].spacing = 1_000_001.0,
            |p| p.bins[0].defects = vec![rectangle(1.0, 1.0); 257],
        ] {
            let mut problem = good.clone();
            mutate(&mut problem);
            cases.push((
                problem,
                "bins",
                "invalid label, cost, spacing, defect count or aggregate cost",
            ));
        }
        for mutate in [
            (|p: &mut IrregularProblem| p.demands[0].name.clear()) as fn(&mut IrregularProblem),
            |p| p.demands[0].profit = -1.0,
            |p| p.demands[0].allowed_rotations.clear(),
            |p| {
                p.demands[0].allowed_rotations = vec![RotationRange2D { start: 0.0, end: 0.0 }; 129]
            },
        ] {
            let mut problem = good.clone();
            mutate(&mut problem);
            cases.push((problem, "demands", "invalid label, profit or rotation range count"));
        }
        for range in [
            RotationRange2D { start: f64::NAN, end: 0.0 },
            RotationRange2D { start: 0.0, end: f64::INFINITY },
            RotationRange2D { start: -0.1, end: 0.0 },
            RotationRange2D { start: 361.0, end: 361.0 },
            RotationRange2D { start: 90.0, end: 89.0 },
            RotationRange2D { start: 0.0, end: 361.0 },
        ] {
            let mut problem = good.clone();
            problem.demands[0].allowed_rotations = vec![range];
            cases.push((
                problem,
                "allowed_rotations",
                "requires inclusive finite intervals in 0..=360 degrees",
            ));
        }
        for (problem, expected_field, expected_reason) in cases {
            assert!(
                matches!(
                    solve_irregular(problem, IrregularOptions::default()),
                    Err(crate::BinPackingError::InvalidConstraint { field, reason })
                        if field == expected_field && reason == expected_reason
                ),
                "expected {expected_field}: {expected_reason}"
            );
        }
        for range in
            [RotationRange2D { start: 0.0, end: 0.0 }, RotationRange2D { start: 360.0, end: 360.0 }]
        {
            let mut problem = good.clone();
            problem.bins[0].cost = 0.0;
            problem.demands[0].profit = 0.0;
            problem.demands[0].allowed_rotations = vec![range];
            assert!(assert_valid(&problem, IrregularOptions::default()).feasible);
        }
    }

    #[test]
    fn readback_rejects_each_illegal_placement_coordinate() {
        let problem = IrregularProblem {
            bins: vec![bin(rectangle(4.0, 4.0))],
            demands: vec![fixed_demand(rectangle(1.0, 1.0), 1)],
        };
        let baseline = assert_valid(&problem, IrregularOptions::default());
        let mutations: [fn(&mut IrregularPlacement); 7] = [
            |p| p.x = f64::NAN,
            |p| p.y = f64::INFINITY,
            |p| p.x = 4_000_001.0,
            |p| p.y = -4_000_001.0,
            |p| p.rotation_degrees = f64::NAN,
            |p| p.rotation_degrees = 1.0,
            |p| p.mirrored = true,
        ];
        for mutate in mutations {
            let mut result = baseline.clone();
            mutate(&mut result.layouts[0].placements[0]);
            assert!(matches!(validate_irregular(&problem, &result),
                Err(crate::BinPackingError::InvalidSolution { reason })
                    if reason == "illegal source translation, rotation or reflection"));
        }
    }

    #[test]
    fn periodic_discrete_rotations_keep_a_legal_witness_with_one_orientation_slot() {
        for angles in [vec![360.0], vec![0.0, 360.0]] {
            let expected = angles[0];
            let problem = IrregularProblem {
                bins: vec![bin(rectangle(1.0, 1.0))],
                demands: vec![IrregularDemand {
                    allowed_rotations: angles
                        .into_iter()
                        .map(|angle| RotationRange2D { start: angle, end: angle })
                        .collect(),
                    ..fixed_demand(rectangle(1.0, 1.0), 1)
                }],
            };
            let result = assert_valid(
                &problem,
                IrregularOptions { max_orientations: 1, ..IrregularOptions::default() },
            );
            assert!(result.feasible);
            assert_eq!(result.layouts[0].placements[0].rotation_degrees, expected);
        }
    }

    #[test]
    fn curved_multi_component_shape_checks_full_span_and_preserves_components() {
        let mut shape = circle(-999_990.0, 0.0, 1.0);
        shape.components.extend(
            polygon(&[
                (999_990.0, 0.0),
                (999_990.000_1, 0.0),
                (999_990.000_1, 0.000_1),
                (999_990.0, 0.000_1),
            ])
            .components,
        );
        let problem = IrregularProblem {
            bins: vec![bin(rectangle(10.0, 10.0))],
            demands: vec![fixed_demand(shape, 1)],
        };
        assert!(matches!(
            solve_irregular(
                problem,
                IrregularOptions { curve_tolerance: 1e-3, ..Default::default() },
            ),
            Err(crate::BinPackingError::InvalidConstraint { field, .. })
                if field == "curve_tolerance"
        ));
        let sub_ulp = IrregularProblem {
            bins: vec![bin(rectangle(10.0, 10.0))],
            demands: vec![fixed_demand(circle(1000.0, 0.0, 1e-16), 1)],
        };
        assert!(matches!(
            solve_irregular(sub_ulp, IrregularOptions::default()),
            Err(crate::BinPackingError::InvalidConstraint { field, .. })
                if field == "circle.radius"
        ));
    }

    #[test]
    fn off_origin_and_rotated_strip_preserves_decimal_bin_spacing() {
        let square = polygon(&[(100.0, 100.0), (200.0, 100.0), (200.0, 200.0), (100.0, 200.0)]);
        for angle in [0.0, 180.0] {
            let mut row = fixed_demand(square.clone(), 65);
            row.allowed_rotations = vec![RotationRange2D { start: angle, end: angle }];
            let problem =
                IrregularProblem { bins: vec![bin(rectangle(5000.0, 300.0))], demands: vec![row] };
            let options = IrregularOptions {
                objective: IrregularObjective::OpenDimensionX,
                bin_spacing: 0.3,
                ..Default::default()
            };
            let result = assert_valid(&problem, options);
            assert!(result.feasible);
            assert_eq!(result.layouts.len(), 1);
            assert_eq!(result.layouts[0].placements.len(), 65);
            assert_eq!(result.unplaced_quantities, [0]);
        }
    }

    #[test]
    fn multi_row_strip_compaction_sorts_interleaved_seed_and_clamps_wall_y() {
        let stock = bin(polygon(&[(0.0, 0.1), (400.0, 0.1), (400.0, 9.7), (0.0, 9.7)]));
        let problem = IrregularProblem {
            bins: vec![stock],
            demands: vec![
                fixed_demand(rectangle(6.0, 6.0), 35),
                fixed_demand(rectangle(3.0, 3.0), 35),
            ],
        };
        let options = IrregularOptions {
            objective: IrregularObjective::OpenDimensionX,
            bin_spacing: 0.3,
            max_states: 20_000,
            ..Default::default()
        };
        let result = assert_valid(&problem, options);
        assert!(result.feasible);
        assert_eq!(result.layouts.len(), 1);
        assert_eq!(result.layouts[0].placements.len(), 70);
        assert_eq!(result.unplaced_quantities, [0, 0]);
    }

    #[test]
    fn distant_line_cutting_small_arc_is_rejected_as_self_intersecting() {
        let shape = curve(
            Point2D { x: -1e-4, y: 0.0 },
            vec![
                CurveSegment2D::Arc {
                    end: Point2D { x: 1e-4, y: 0.0 },
                    center: Point2D { x: 0.0, y: 0.0 },
                    clockwise: true,
                },
                CurveSegment2D::Line { end: Point2D { x: 1e5, y: 0.0 } },
                CurveSegment2D::Line { end: Point2D { x: 1e5, y: 5e-5 } },
                CurveSegment2D::Line { end: Point2D { x: -1e5, y: 5e-5 } },
                CurveSegment2D::Line { end: Point2D { x: -1e5, y: 0.0 } },
                CurveSegment2D::Line { end: Point2D { x: -1e-4, y: 0.0 } },
            ],
        );
        let problem = IrregularProblem {
            bins: vec![bin(rectangle(3e5, 10.0))],
            demands: vec![fixed_demand(shape, 1)],
        };
        assert!(matches!(
            solve_irregular(problem, IrregularOptions::default()),
            Err(crate::BinPackingError::InvalidConstraint { field, .. }) if field == "shape"
        ));
    }

    #[test]
    fn rotated_tangent_fillet_and_arc_s_curve_are_accepted() {
        for angle in [0.3_f64, 0.7, 1.1, 2.3] {
            let (sin, cos) = angle.sin_cos();
            let rot = |x: f64, y: f64| Point2D {
                x: 100.0 + x * cos - y * sin,
                y: 200.0 + x * sin + y * cos,
            };
            let shape = curve(
                rot(0.0, 0.0),
                vec![
                    CurveSegment2D::Line { end: rot(10.0, 0.0) },
                    CurveSegment2D::Arc {
                        end: rot(12.0, 2.0),
                        center: rot(10.0, 2.0),
                        clockwise: false,
                    },
                    CurveSegment2D::Arc {
                        end: rot(14.0, 4.0),
                        center: rot(14.0, 2.0),
                        clockwise: true,
                    },
                    CurveSegment2D::Line { end: rot(18.0, 4.0) },
                    CurveSegment2D::Line { end: rot(18.0, 8.0) },
                    CurveSegment2D::Line { end: rot(0.0, 8.0) },
                    CurveSegment2D::Line { end: rot(0.0, 0.0) },
                ],
            );
            let problem = IrregularProblem {
                bins: vec![bin(rectangle(40.0, 40.0))],
                demands: vec![fixed_demand(shape, 1)],
            };
            let result = assert_valid(&problem, IrregularOptions::default());
            assert!(result.feasible, "rotated tangent curve at angle {angle} should fit");
        }
    }

    #[test]
    fn knapsack_beam_search_leaves_zero_profit_items_unplaced() {
        let problem = IrregularProblem {
            bins: vec![bin(rectangle(4.0, 4.0))],
            demands: vec![
                IrregularDemand { profit: 10.0, ..fixed_demand(rectangle(1.0, 1.0), 1) },
                IrregularDemand { profit: 0.0, ..fixed_demand(rectangle(1.0, 1.0), 1) },
            ],
        };
        for max_states in [0, 64] {
            let options = IrregularOptions {
                objective: IrregularObjective::Knapsack,
                max_states,
                ..Default::default()
            };
            let result = assert_valid(&problem, options);
            assert_eq!(result.unplaced_quantities, [0, 1]);
            assert_eq!(result.total_profit, 10.0);
            assert_eq!(result.layouts.len(), 1);
            assert_eq!(result.layouts[0].placements.len(), 1);
            assert_eq!(result.layouts[0].placements[0].demand_index, 0);
        }
    }

    #[test]
    fn validator_does_not_reject_valid_solutions_on_max_orientations() {
        let problem = IrregularProblem {
            bins: vec![bin(rectangle(4.0, 4.0))],
            demands: vec![demand(rectangle(2.0, 1.0), 1)],
        };
        let mut result = assert_valid(
            &problem,
            IrregularOptions {
                rotation_step_degrees: 10.0,
                max_orientations: 32,
                ..Default::default()
            },
        );
        result.options.max_orientations = 1;
        validate_irregular(&problem, &result).expect("validator skips orientation materialization");
        assert!(matches!(
            solve_irregular(problem, result.options),
            Err(crate::BinPackingError::InvalidConstraint { field, .. })
                if field == "max_orientations"
        ));
    }

    #[test]
    fn nonrectangular_bin_large_order_centers_parts_that_only_fit_centered() {
        let problem = IrregularProblem {
            bins: vec![bin(circle(0.0, 0.0, 10.0))],
            demands: vec![fixed_demand(rectangle(12.0, 12.0), 65)],
        };
        let result = assert_valid(&problem, IrregularOptions::default());
        assert!(result.feasible);
        assert_eq!(result.layouts.len(), 65);
        assert_eq!(result.unplaced_quantities, [0]);
    }

    #[test]
    fn curved_bin_rejects_hole_dropped_by_buffer_quantization() {
        let mut stock_shape = circle(0.0, 0.0, 500_000.0);
        stock_shape.components[0].holes.push(Contour2D::Polygon {
            vertices: vec![
                Point2D { x: 0.0, y: 0.0 },
                Point2D { x: 0.001, y: 0.0 },
                Point2D { x: 0.001, y: 0.001 },
                Point2D { x: 0.0, y: 0.001 },
            ],
        });
        let problem = IrregularProblem {
            bins: vec![bin(stock_shape)],
            demands: vec![fixed_demand(rectangle(10.0, 10.0), 1)],
        };
        assert!(matches!(
            solve_irregular(
                problem,
                IrregularOptions { curve_tolerance: 0.2, ..IrregularOptions::default() }
            ),
            Err(crate::BinPackingError::InvalidConstraint { field, .. })
                if field == "curve_tolerance"
        ));
    }

    #[test]
    fn decimal_bin_origin_plus_margin_rounds_up_to_preserve_clearance() {
        // 0.1 + 0.7 rounds to 0.7999999999999999_f64 < 0.8 under decimal_grid.
        let problem = IrregularProblem {
            bins: vec![bin(polygon(&[(0.1, 0.1), (100.1, 0.1), (100.1, 10.1), (0.1, 10.1)]))],
            demands: vec![fixed_demand(rectangle(1.0, 1.0), 65)],
        };
        let result = assert_valid(
            &problem,
            IrregularOptions {
                objective: IrregularObjective::OpenDimensionX,
                bin_spacing: 0.7,
                ..IrregularOptions::default()
            },
        );
        assert!(result.feasible);
        assert_eq!(result.unplaced_quantities, [0]);
        assert_eq!(result.layouts[0].placements.len(), 65);
    }
}
