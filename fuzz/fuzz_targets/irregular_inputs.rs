#![no_main]

use arbitrary::{Arbitrary, Unstructured};
use bin_packing::BinPackingError;
use bin_packing::irregular::{
    Contour2D, CurveSegment2D, IrregularBin, IrregularDemand, IrregularObjective, IrregularOptions,
    IrregularProblem, Point2D, Polygon2D, RotationRange2D, Shape2D, solve_irregular,
    solve_irregular_strip, validate_irregular,
};
use libfuzzer_sys::fuzz_target;

const MAX_BINS: usize = 2;
const MAX_DEMANDS: usize = 4;
const MAX_QUANTITY: usize = 4;
const MAX_DEFECTS: usize = 2;

#[derive(Debug, Arbitrary)]
struct DefectSeed {
    kind: u8,
    x: u8,
    y: u8,
    size: u8,
}

#[derive(Debug, Arbitrary)]
struct BinSeed {
    kind: u8,
    width: u8,
    height: u8,
    offset_x: i8,
    offset_y: i8,
    has_hole: bool,
    cost_units: u8,
    quantity: Option<u8>,
    spacing_quarters: u8,
    defects: Vec<DefectSeed>,
}

#[derive(Debug, Arbitrary)]
struct DemandSeed {
    kind: u8,
    width: u8,
    height: u8,
    quantity: u8,
    rotation_mode: u8,
    angle_a: u16,
    angle_b: u16,
    can_mirror: bool,
    profit_units: u8,
}

#[derive(Debug, Arbitrary)]
struct IrregularSeed {
    bins: Vec<BinSeed>,
    demands: Vec<DemandSeed>,
    objective: u8,
    max_states: u8,
    beam_width: u8,
    max_candidates_per_item: u8,
    rotation_step: u8,
    max_orientations: u8,
    curve_tolerance: u8,
    item_spacing_quarters: u8,
    bin_spacing_quarters: u8,
    defect_spacing_quarters: u8,
}

fn pt(x: f64, y: f64) -> Point2D {
    Point2D { x, y }
}

fn polygon_contour(points: &[(f64, f64)]) -> Contour2D {
    Contour2D::Polygon { vertices: points.iter().map(|&(x, y)| pt(x, y)).collect() }
}

fn rect_contour(x: f64, y: f64, width: f64, height: f64) -> Contour2D {
    polygon_contour(&[(x, y), (x + width, y), (x + width, y + height), (x, y + height)])
}

fn capsule_contour(cx: f64, cy: f64, half_straight: f64, radius: f64) -> Contour2D {
    let start = pt(cx - half_straight, cy - radius);
    Contour2D::Curve {
        start,
        segments: vec![
            CurveSegment2D::Line { end: pt(cx + half_straight, cy - radius) },
            CurveSegment2D::Arc {
                end: pt(cx + half_straight, cy + radius),
                center: pt(cx + half_straight, cy),
                clockwise: false,
            },
            CurveSegment2D::Line { end: pt(cx - half_straight, cy + radius) },
            CurveSegment2D::Arc {
                end: start,
                center: pt(cx - half_straight, cy),
                clockwise: false,
            },
        ],
    }
}

fn single_component(exterior: Contour2D, holes: Vec<Contour2D>) -> Shape2D {
    Shape2D { components: vec![Polygon2D { exterior, holes }] }
}

fn map_objective(value: u8) -> IrregularObjective {
    match value % 7 {
        0 => IrregularObjective::BinCount,
        1 => IrregularObjective::TotalCost,
        2 => IrregularObjective::Knapsack,
        3 => IrregularObjective::Feasibility,
        4 => IrregularObjective::OpenDimensionX,
        5 => IrregularObjective::OpenDimensionY,
        _ => IrregularObjective::OpenDimensionXY,
    }
}

fn build_defect(ox: f64, oy: f64, width: f64, height: f64, seed: &DefectSeed) -> Shape2D {
    let size = f64::from((seed.size % 4) + 1);
    let max_dx = (width - size).max(0.0);
    let max_dy = (height - size).max(0.0);
    let dx = f64::from(seed.x % 16).min(max_dx);
    let dy = f64::from(seed.y % 16).min(max_dy);
    let exterior = if seed.kind & 1 == 0 {
        rect_contour(ox + dx, oy + dy, size, size)
    } else {
        let radius = (size * 0.5).max(0.5);
        Contour2D::Circle { center: pt(ox + dx + radius, oy + dy + radius), radius }
    };
    single_component(exterior, Vec::new())
}

fn build_bin(index: usize, seed: &BinSeed) -> IrregularBin {
    let width = f64::from((seed.width % 32) + 16);
    let height = f64::from((seed.height % 32) + 16);
    let ox = f64::from(seed.offset_x.clamp(-8, 8));
    let oy = f64::from(seed.offset_y.clamp(-8, 8));
    let (exterior, hole_box) = match seed.kind % 4 {
        0 => (rect_contour(ox, oy, width, height), Some((ox, oy, width, height))),
        1 => {
            let bevel = (width * 0.25).floor().max(1.0);
            let contour = polygon_contour(&[
                (ox, oy),
                (ox + width, oy),
                (ox + width - bevel, oy + height),
                (ox, oy + height),
            ]);
            (contour, None)
        }
        2 => {
            let radius = (width.min(height) * 0.5).floor().max(8.0);
            (Contour2D::Circle { center: pt(ox + radius, oy + radius), radius }, None)
        }
        _ => {
            let radius = (height * 0.5).floor().max(6.0);
            let half = ((width - 2.0 * radius).max(2.0) * 0.5).floor().max(1.0);
            let contour = capsule_contour(ox + half + radius, oy + radius, half, radius);
            (contour, None)
        }
    };
    let mut holes = Vec::new();
    if seed.has_hole
        && let Some((hx, hy, hw, hh)) = hole_box
        && hw >= 12.0
        && hh >= 12.0
    {
        holes.push(rect_contour(hx + hw * 0.5 - 1.0, hy + hh * 0.5 - 1.0, 2.0, 2.0));
    }
    let defects = seed
        .defects
        .iter()
        .take(MAX_DEFECTS)
        .map(|defect| build_defect(ox, oy, width, height, defect))
        .collect();
    let quantity = seed.quantity.map(|raw| usize::from(raw % 4));
    IrregularBin {
        name: format!("bin_{index}"),
        shape: single_component(exterior, holes),
        cost: f64::from(seed.cost_units % 8),
        quantity,
        defects,
        spacing: f64::from(seed.spacing_quarters % 5) * 0.25,
    }
}

fn build_rotations(seed: &DemandSeed) -> Vec<RotationRange2D> {
    match seed.rotation_mode % 5 {
        0 => vec![RotationRange2D { start: 0.0, end: 0.0 }],
        1 => vec![
            RotationRange2D { start: 0.0, end: 0.0 },
            RotationRange2D { start: 180.0, end: 180.0 },
        ],
        2 => [0.0, 90.0, 180.0, 270.0]
            .into_iter()
            .map(|angle| RotationRange2D { start: angle, end: angle })
            .collect(),
        3 => vec![RotationRange2D { start: 0.0, end: 180.0 }],
        _ => {
            let a = f64::from(seed.angle_a % 361);
            let b = f64::from(seed.angle_b % 361);
            vec![RotationRange2D { start: a.min(b), end: a.max(b) }]
        }
    }
}

fn build_demand(index: usize, seed: &DemandSeed) -> IrregularDemand {
    let width = f64::from((seed.width % 9) + 2);
    let height = f64::from((seed.height % 9) + 2);
    let shape = match seed.kind % 7 {
        0 => single_component(rect_contour(0.0, 0.0, width, height), Vec::new()),
        1 => single_component(polygon_contour(&[(0.0, 0.0), (width, 0.0), (0.0, height)]), vec![]),
        2 => {
            let leg_x = (width * 0.5).floor().max(1.0);
            let leg_y = (height * 0.5).floor().max(1.0);
            let w = width.max(leg_x + 1.0);
            let h = height.max(leg_y + 1.0);
            single_component(
                polygon_contour(&[
                    (0.0, 0.0),
                    (w, 0.0),
                    (w, leg_y),
                    (leg_x, leg_y),
                    (leg_x, h),
                    (0.0, h),
                ]),
                Vec::new(),
            )
        }
        3 => {
            let w = width.max(6.0);
            let h = height.max(6.0);
            let hole = rect_contour(1.0, 1.0, w - 2.0, h - 2.0);
            single_component(rect_contour(0.0, 0.0, w, h), vec![hole])
        }
        4 => {
            let radius = f64::from((seed.width % 5) + 1);
            single_component(Contour2D::Circle { center: pt(0.0, 0.0), radius }, Vec::new())
        }
        5 => {
            let half = f64::from((seed.width % 4) + 1);
            let radius = f64::from((seed.height % 3) + 1);
            single_component(capsule_contour(0.0, 0.0, half, radius), Vec::new())
        }
        _ => Shape2D {
            components: vec![
                Polygon2D { exterior: rect_contour(0.0, 0.0, 2.0, 2.0), holes: Vec::new() },
                Polygon2D { exterior: rect_contour(3.0, 0.0, 2.0, 2.0), holes: Vec::new() },
            ],
        },
    };
    IrregularDemand {
        name: format!("part_{index}"),
        shape,
        quantity: usize::from(seed.quantity % (MAX_QUANTITY as u8)).max(1),
        allowed_rotations: build_rotations(seed),
        can_mirror: seed.can_mirror,
        profit: f64::from(seed.profit_units % 8),
    }
}

fn build_problem(seed: &IrregularSeed, objective: IrregularObjective) -> IrregularProblem {
    let bin_limit = match objective {
        IrregularObjective::OpenDimensionX
        | IrregularObjective::OpenDimensionY
        | IrregularObjective::OpenDimensionXY => 1,
        _ => MAX_BINS,
    };
    let mut bins = seed
        .bins
        .iter()
        .take(bin_limit)
        .enumerate()
        .map(|(index, bin_seed)| build_bin(index, bin_seed))
        .collect::<Vec<_>>();
    if bins.is_empty() {
        bins.push(IrregularBin {
            name: "bin_0".into(),
            shape: single_component(rect_contour(0.0, 0.0, 24.0, 24.0), Vec::new()),
            cost: 1.0,
            quantity: None,
            defects: Vec::new(),
            spacing: 0.0,
        });
    }
    let mut demands = seed
        .demands
        .iter()
        .take(MAX_DEMANDS)
        .enumerate()
        .map(|(index, demand_seed)| build_demand(index, demand_seed))
        .collect::<Vec<_>>();
    if demands.is_empty() {
        demands.push(IrregularDemand {
            name: "part_0".into(),
            shape: single_component(rect_contour(0.0, 0.0, 4.0, 3.0), Vec::new()),
            quantity: 2,
            allowed_rotations: vec![RotationRange2D { start: 0.0, end: 0.0 }],
            can_mirror: false,
            profit: 1.0,
        });
    }
    IrregularProblem { bins, demands }
}

fn build_options(seed: &IrregularSeed, objective: IrregularObjective) -> IrregularOptions {
    let rotation_step_degrees = match seed.rotation_step % 4 {
        0 => 15.0,
        1 => 30.0,
        2 => 45.0,
        _ => 90.0,
    };
    let curve_tolerance = f64::from((seed.curve_tolerance % 10) + 1) * 0.05;
    IrregularOptions {
        objective,
        max_states: usize::from(seed.max_states % 65),
        beam_width: usize::from((seed.beam_width % 4) + 1),
        max_candidates_per_item: usize::from((seed.max_candidates_per_item % 21) + 4),
        rotation_step_degrees,
        max_orientations: usize::from((seed.max_orientations % 8) + 1),
        curve_tolerance,
        item_spacing: f64::from(seed.item_spacing_quarters % 5) * 0.25,
        bin_spacing: f64::from(seed.bin_spacing_quarters % 5) * 0.25,
        defect_spacing: f64::from(seed.defect_spacing_quarters % 5) * 0.25,
    }
}

fn is_expected_error(error: &BinPackingError) -> bool {
    matches!(
        error,
        BinPackingError::InvalidInput(_)
            | BinPackingError::InvalidConstraint { .. }
            | BinPackingError::Unsupported(_)
    )
}

fuzz_target!(|data: &[u8]| {
    let mut unstructured = Unstructured::new(data);
    let Ok(input) = IrregularSeed::arbitrary(&mut unstructured) else {
        return;
    };

    let objective = map_objective(input.objective);
    let problem = build_problem(&input, objective);
    let options = build_options(&input, objective);

    match solve_irregular(problem.clone(), options.clone()) {
        Ok(solution) => {
            validate_irregular(&problem, &solution)
                .expect("solve_irregular returned an invalid solution");
        }
        Err(error) => assert!(is_expected_error(&error), "unexpected irregular error: {error:?}"),
    }

    match solve_irregular_strip(problem.clone(), options) {
        Ok(solution) => {
            validate_irregular(&problem, &solution)
                .expect("solve_irregular_strip returned an invalid solution");
        }
        Err(error) => {
            assert!(is_expected_error(&error), "unexpected irregular strip error: {error:?}");
        }
    }
});
