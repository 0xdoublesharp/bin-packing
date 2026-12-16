//! Validated source geometry, conservative circular envelopes and rigid transforms.

use std::f64::consts::TAU;

use geo::algorithm::buffer::{BufferStyle, LineJoin};
use geo::coordinate_position::{CoordPos, CoordinatePosition};
use geo::dimensions::Dimensions;
use geo::line_intersection::{LineIntersection, line_intersection};
use geo::{
    Area, BoundingRect, Buffer, Coord, CoordsIter, Distance, Euclidean, Line, LineString,
    MapCoords, MultiLineString, MultiPolygon, Polygon, Rect, Relate, Validation,
};

use super::{Contour2D, CurveSegment2D, IrregularOptions, Point2D, Shape2D};
use crate::{BinPackingError, Result};

#[cfg(test)]
mod intersection_tests {
    use super::*;

    fn point(x: f64, y: f64) -> Point2D {
        Point2D { x, y }
    }

    fn assert_constraint<T>(result: Result<T>, expected_field: &str, expected_reason: &str) {
        assert!(matches!(result, Err(BinPackingError::InvalidConstraint { field, reason })
            if field == expected_field && reason == expected_reason));
    }

    #[test]
    fn coordinate_and_circle_bounds_are_checked_independently() {
        for p in [
            point(f64::NAN, 0.0),
            point(0.0, f64::INFINITY),
            point(1_000_001.0, 0.0),
            point(0.0, -1_000_001.0),
        ] {
            assert_constraint(
                checked_point(p),
                "shape",
                "coordinates must be finite and within +/-1000000",
            );
        }
        assert!(checked_point(point(-MAX_COORDINATE, MAX_COORDINATE)).is_ok());
        for radius in [f64::NAN, f64::INFINITY, 0.0, -1.0, 1_000_001.0] {
            assert_constraint(
                flatten(&Contour2D::Circle { center: point(0.0, 0.0), radius }, 0.01, &mut 0),
                "circle.radius",
                "must be finite and in (0,1000000]",
            );
        }
        assert_constraint(
            flatten(
                &Contour2D::Circle { center: point(MAX_COORDINATE, 0.0), radius: 1.0 },
                0.01,
                &mut 0,
            ),
            "shape",
            "coordinates must be finite and within +/-1000000",
        );
        assert!(
            flatten(&Contour2D::Circle { center: point(0.0, 0.0), radius: 1.0 }, 0.01, &mut 0)
                .is_ok()
        );
        assert_constraint(
            arc(
                point(MAX_COORDINATE, MAX_COORDINATE),
                point(MAX_COORDINATE, MAX_COORDINATE),
                point(0.0, 0.0),
                false,
            ),
            "arc",
            "endpoints must have the same positive finite radius",
        );
    }

    #[test]
    fn contour_and_shape_count_limits_report_their_own_constraints() {
        for vertices in [vec![], vec![point(0.0, 0.0); MAX_RING_POINTS + 1]] {
            assert_constraint(
                flatten(&Contour2D::Polygon { vertices }, 0.01, &mut 0),
                "shape",
                "polygon contours need 3..=2048 vertices",
            );
        }
        let segment = CurveSegment2D::Line { end: point(1.0, 0.0) };
        for segments in [vec![], vec![segment; MAX_RING_POINTS + 1]] {
            assert_constraint(
                flatten(&Contour2D::Curve { start: point(0.0, 0.0), segments }, 0.01, &mut 0),
                "curve",
                "needs 1..=2048 segments",
            );
        }
        let contour = Contour2D::Polygon {
            vertices: vec![point(0.0, 0.0), point(1.0, 0.0), point(0.0, 1.0)],
        };
        assert!(flatten(&contour, 0.01, &mut 0).is_ok());
        let mut total = MAX_SOURCE_POINTS;
        assert_constraint(
            flatten(&contour, 0.01, &mut total),
            "shape",
            "prepared geometry exceeds 8192 source vertices",
        );
        let component = super::super::Polygon2D { exterior: contour.clone(), holes: Vec::new() };
        let options = IrregularOptions::default();
        for components in [vec![], vec![component.clone(); 17]] {
            assert_constraint(
                prepare_shape(&Shape2D { components }, &options, Role::Item),
                "shape.components",
                "must contain 1..=16 rigid components",
            );
        }
        let mut excessive_holes = component.clone();
        excessive_holes.holes = vec![contour; 257];
        assert_constraint(
            prepare_shape(&Shape2D { components: vec![excessive_holes] }, &options, Role::Item),
            "shape.holes",
            "at most 256 holes per component are supported",
        );
        assert!(
            prepare_shape(&Shape2D { components: vec![component] }, &options, Role::Item).is_ok()
        );
    }

    #[test]
    fn curved_resolution_rejects_tolerance_below_coordinate_scale() {
        let shape = Shape2D {
            components: vec![super::super::Polygon2D {
                exterior: Contour2D::Circle { center: point(900_000.0, 0.0), radius: 1.0 },
                holes: Vec::new(),
            }],
        };
        let options = IrregularOptions { curve_tolerance: 0.0001, ..IrregularOptions::default() };
        assert_constraint(
            prepare_shape(&shape, &options, Role::Item),
            "curve_tolerance",
            "too small for the coordinate scale; rescale or increase tolerance",
        );
        assert!(prepare_shape(&shape, &IrregularOptions::default(), Role::Item).is_ok());
    }

    #[test]
    fn corner_rejection_agrees_with_topology_for_concave_and_shared_edges() {
        let outline = [(0., 0.), (5., 0.), (5., 1.), (2., 1.), (2., 4.), (0., 4.)];
        let shape = Shape2D {
            components: vec![super::super::Polygon2D {
                exterior: Contour2D::Polygon {
                    vertices: outline.map(|(x, y)| point(x, y)).to_vec(),
                },
                holes: vec![],
            }],
        };
        let left = prepare_shape(&shape, &IrregularOptions::default(), Role::Item).expect("elbow");
        for angle in [0., 90., 180., 270.] {
            for x in -5..=5 {
                for y in -5..=5 {
                    let right = transform(&left, angle, false, f64::from(x), f64::from(y));
                    let relation = left.geometry.relate(&right.geometry);
                    let expected = relation.get(CoordPos::Inside, CoordPos::Inside)
                        == Dimensions::TwoDimensional;
                    assert_eq!(overlaps(&left, &right, 0.), expected, "{angle} at {x},{y}");
                }
            }
        }
    }

    #[test]
    fn rounding_cannot_hide_missing_clearance() {
        let centered = |radius| Circle { center: point(0.0, 0.0), radius };
        for (limit, occupied, gap) in [
            (1.0, 1.0_f64.next_down(), f64::EPSILON),
            (100.0, 99.0, 1.0 + 31.0 * f64::EPSILON),
            (1.0, 1.0, f64::from_bits(1)),
        ] {
            assert!(!clears(limit, occupied, gap));
            assert!(!circles_clear(centered(occupied), centered(limit), gap, true));
        }
        let shifted = Circle { center: point(1.5e-16, 0.0), radius: 1.0_f64.next_down() };
        assert!(!circles_clear(shifted, centered(1.0), 0.0, true));
        let far = Circle { center: point(100.0, 0.0), radius: 49.0 };
        assert!(!circles_clear(centered(50.0), far, 1.0 + 31.0 * f64::EPSILON, false));
        assert!(circles_clear(centered(50.0), far, 1.0, false));
    }

    #[test]
    fn near_contact_requires_a_representable_decimal_margin() {
        assert!(clears(1., 0.1, 0.9));
        assert!(!clears(1., 0.1, 0.9_f64.next_up()));
        assert!(clears(2., 1., 1.));
        assert!(!clears(2., 1., 1_f64.next_up()));

        // The same translation leaves these discs tangent with a gap of
        // 100. On a 10^-36 grid each coordinate fits, but radius + gap
        // exceeds i128. Unrepresentable contacts must fail closed.
        let tangent = |y| {
            let a = Circle { center: point(-105., y), radius: 100. };
            let b = Circle { center: point(105., y), radius: 10. };
            circles_clear(a, b, 100., false)
        };
        assert!(tangent(1e-35));
        assert!(!tangent(1e-36));
        assert!(!tangent(1e-40));
        let unit = Circle { center: point(0., 0.), radius: 1. };
        assert!(!circles_clear(unit, unit, 1e-16, true));
    }

    #[test]
    fn decimal_diagonal_tangency_uses_both_center_components() {
        let displaced = Circle { center: point(0.3, 0.4), radius: 0.2 };
        let other = Circle { center: point(0.0, 0.0), radius: 0.2 };
        assert!(circles_clear(displaced, other, 0.1, false));
        assert!(!circles_clear(displaced, other, 0.1_f64.next_up(), false));
    }

    #[test]
    fn diagonal_circle_clearance_survives_large_decimal_grid_squares() {
        let a = Circle { center: point(0., 0.), radius: 2499.9 };
        for (inside, radius) in [(false, 2500.), (true, 7500.)] {
            let b = Circle { center: point(3000., 4000.), radius };
            assert!(circles_clear(a, b, 0.1_f64.next_down(), inside));
            assert!(circles_clear(a, b, 0.1, inside));
            assert!(!circles_clear(a, b, 0.1_f64.next_up(), inside));
        }
    }

    #[test]
    fn a_radial_change_cannot_stand_in_for_an_arc() {
        let origin = point(0., 0.);
        let start = point(1., 0.);
        // The radii agree within tolerance, but only identical endpoints
        // denote a complete turn.
        for clockwise in [false, true] {
            assert_constraint(
                arc(start, point(1_f64.next_up(), 0.), origin, clockwise),
                "arc",
                "a non-closed arc must have positive angular length",
            );
            assert!(arc(start, start, origin, clockwise).is_ok());
        }
    }

    #[test]
    fn crossing_edges_are_rejected_regardless_of_the_ring_start() {
        let mut vertices = vec![point(0., 0.), point(2., 0.), point(0., 2.), point(2., 2.)];
        for _ in 0..vertices.len() {
            let ring = Contour2D::Polygon { vertices: vertices.clone() };
            assert_constraint(
                flatten(&ring, 0.01, &mut 0),
                "shape",
                "contour segments cross beyond their shared endpoints",
            );
            vertices.rotate_left(1);
        }
    }

    #[test]
    fn contour_contacts_must_be_at_a_shared_neighboring_endpoint() {
        let origin = point(0., 0.);
        let pinched = Contour2D::Polygon {
            vertices: vec![
                origin,
                point(1., 0.),
                point(0., 1.),
                origin,
                point(-1., 0.),
                point(0., -1.),
            ],
        };
        // A nearly tangent return line crosses the ideal circle more than
        // 1e-9 units away from the slightly off-radius endpoint.
        let start = point(0., 1.);
        let rounded = Contour2D::Curve {
            start,
            segments: vec![
                CurveSegment2D::Arc { end: point(1. + 5e-10, 0.), center: origin, clockwise: true },
                CurveSegment2D::Line { end: point(0.99, 0.1) },
                CurveSegment2D::Line { end: start },
            ],
        };
        for contour in [pinched, rounded] {
            assert_constraint(
                flatten(&contour, 0.01, &mut 0),
                "shape",
                "contour segments self-intersect or overlap",
            );
        }
    }

    #[test]
    fn degenerate_rings_fail_before_offsetting() {
        let origin = point(0., 0.);
        let end = point(1., 0.);
        for contour in [
            Contour2D::Curve {
                start: origin,
                segments: vec![CurveSegment2D::Line { end }, CurveSegment2D::Line { end: origin }],
            },
            Contour2D::Polygon { vertices: vec![origin, end, point(0., 1e-15)] },
        ] {
            assert_constraint(
                flatten(&contour, 0.01, &mut 0),
                "shape",
                "contour area is degenerate",
            );
        }
    }

    #[test]
    fn a_stock_envelope_must_survive_the_inward_offset() {
        let disc = Shape2D {
            components: vec![super::super::Polygon2D {
                exterior: Contour2D::Circle { center: point(0., 0.), radius: 1. },
                holes: vec![],
            }],
        };
        let options = IrregularOptions { curve_tolerance: 0.5, ..Default::default() };
        assert_constraint(
            prepare_shape(&disc, &options, Role::Bin),
            "curve_tolerance",
            "conservative envelope is empty or invalid",
        );
        let expanded = prepare_shape(&disc, &options, Role::Item).expect("outward offset");
        assert!(expanded.bounds.width() > 2.);
    }

    #[test]
    fn offset_output_requires_valid_topology_finite_coordinates_and_bounds() {
        let empty = LineString::new(vec![]);
        let bow_tie = LineString::from(vec![(0., 0.), (2., 2.), (0., 2.), (2., 0.)]);
        let invalid = "conservative envelope is empty or invalid";
        assert_constraint(
            envelope_bounds(&MultiPolygon(vec![Polygon::new(bow_tie, vec![])])),
            "curve_tolerance",
            invalid,
        );
        // An empty exterior passes geo's topology check even when it
        // retains an interior ring. Check the coordinates independently.
        for bad in [(f64::INFINITY, 0.), (0., f64::NEG_INFINITY)] {
            let ring = LineString::from(vec![(0., 0.), (1., 0.), bad]);
            let polygon = Polygon::new(empty.clone(), vec![ring]);
            assert_constraint(
                envelope_bounds(&MultiPolygon(vec![polygon])),
                "curve_tolerance",
                invalid,
            );
        }
        assert_constraint(
            envelope_bounds(&MultiPolygon(vec![Polygon::new(empty, vec![])])),
            "shape",
            "missing envelope bounds",
        );
    }

    #[test]
    fn chord_budget_applies_to_the_whole_ring() {
        let start = point(1., 0.);
        let ring = Contour2D::Curve {
            start,
            segments: [point(-1., 0.), start]
                .map(|end| CurveSegment2D::Arc { end, center: point(0., 0.), clockwise: false })
                .into(),
        };
        let mut total = 0;
        assert_constraint(
            flatten(&ring, 2.5e-6, &mut total),
            "shape",
            "contour approximation exceeds 2048 vertices",
        );
        assert_eq!(total, 0);
        let (_, _, area, _) = flatten(&ring, 1e-5, &mut total).expect("coarser circle");
        assert_eq!(area, std::f64::consts::PI);
        assert!(total <= MAX_RING_POINTS);
    }

    #[test]
    fn a_sampled_hole_can_fit_even_when_its_true_area_exceeds_the_exterior() {
        // At coarse tolerance the circular hole becomes an inscribed octagon.
        let vertices = (0..8)
            .map(|i| {
                let (sin, cos) = (f64::from(i) * std::f64::consts::FRAC_PI_4).sin_cos();
                point(1.02 * cos, 1.02 * sin)
            })
            .collect();
        let shape = Shape2D {
            components: vec![super::super::Polygon2D {
                exterior: Contour2D::Polygon { vertices },
                holes: vec![Contour2D::Circle { center: point(0., 0.), radius: 1. }],
            }],
        };
        let options = IrregularOptions { curve_tolerance: 0.5, ..Default::default() };
        assert_constraint(
            prepare_shape(&shape, &options, Role::Item),
            "shape",
            "holes must leave positive material area",
        );
    }

    #[test]
    fn circle_area_is_independent_of_distance_from_origin() {
        let area = |x| {
            let contour = Contour2D::Circle { center: point(x, 0.0), radius: 0.1 };
            flatten(&contour, 0.01, &mut 0).expect("valid circle").2
        };
        assert_eq!(area(900_000.0), area(0.0));
    }

    #[test]
    fn near_concentric_support_circles_do_not_create_phantom_arc_contacts() {
        // Internal tangency occurs on the positive x axis, outside the
        // upper-left quarter. Subtracting the nearly equal squared radii
        // can round the computed chord height squared below zero.
        let r = 999.999;
        let dx = 1000. - r;
        let outer =
            arc(point(-1000., 0.), point(0., 1000.), point(0., 0.), true).expect("outer quadrant");
        let inner =
            arc(point(1000., 0.), point(dx, -r), point(dx, 0.), true).expect("inner quadrant");
        assert!(primitive_intersections(outer, inner).is_empty());
        assert!(primitive_intersections(inner, outer).is_empty());
    }

    #[test]
    fn circular_and_linear_intersections_handle_separation_and_tangency() {
        let full = |x, radius| {
            arc(point(x + radius, 0.0), point(x + radius, 0.0), point(x, 0.0), false)
                .expect("circle arc")
        };
        let unit = full(0.0, 1.0);
        assert!(primitive_intersections(unit, full(0.0, 2.0)).is_empty());
        assert!(primitive_intersections(unit, full(3.0, 1.0)).is_empty());
        assert!(primitive_intersections(full(0.0, 3.0), full(1.0, 1.0)).is_empty());
        let crossing = primitive_intersections(unit, full(1.0, 1.0));
        assert_eq!(crossing.len(), 2);
        assert!(crossing.iter().all(|p| (p.x - 0.5).abs() < 1e-12));
        let tangent = primitive_intersections(unit, full(2.0, 1.0));
        assert!(tangent.iter().all(|p| (p.x - 1.0).abs() < 1e-12 && p.y.abs() < 1e-12));
        assert!(!tangent.is_empty());
        let disjoint = Primitive::Line(point(2.0, 2.0), point(3.0, 2.0));
        let collapsed = Primitive::Line(point(1.0, 0.0), point(1.0, 0.0));
        assert!(primitive_intersections(disjoint, unit).is_empty());
        assert!(primitive_intersections(collapsed, unit).is_empty());
        let line = Primitive::Line(point(-2.0, 0.0), point(2.0, 0.0));
        assert_eq!(primitive_intersections(line, unit).len(), 2);
        assert_eq!(primitive_intersections(unit, line).len(), 2);
        let quarter =
            arc(point(1.0, 0.0), point(0.0, 1.0), point(0.0, 0.0), false).expect("quarter arc");
        assert_eq!(primitive_intersections(line, quarter), vec![point(1.0, 0.0)]);
    }
}

pub(super) const MAX_COORDINATE: f64 = 1_000_000.0;
const MAX_RING_POINTS: usize = 2_048;
const MAX_SOURCE_POINTS: usize = 8_192;

#[derive(Debug, Clone, Copy)]
pub(super) struct Circle {
    pub center: Point2D,
    pub radius: f64,
}

#[derive(Debug, Clone)]
pub(super) struct PreparedShape {
    pub geometry: MultiPolygon<f64>,
    pub boundary: MultiLineString<f64>,
    pub bounds: Rect<f64>,
    pub material_area: f64,
    pub circle: Option<Circle>,
    /// Minimum of the original source outline, before approximation offsets.
    pub original_min: Point2D,
}

#[derive(Clone, Copy)]
pub(super) enum Role {
    Bin,
    Item,
}

#[derive(Clone, Copy)]
enum Primitive {
    Line(Point2D, Point2D),
    Arc(CircularArc),
}

#[derive(Clone, Copy)]
struct CircularArc {
    start: Point2D,
    end: Point2D,
    center: Point2D,
    delta: f64,
}

impl Primitive {
    fn endpoints(self) -> (Point2D, Point2D) {
        match self {
            Self::Line(start, end) | Self::Arc(CircularArc { start, end, .. }) => (start, end),
        }
    }
}

impl CircularArc {
    fn contains_angle(self, angle: f64) -> bool {
        let Self { start, center, delta, .. } = self;
        let initial = (start.y - center.y).atan2(start.x - center.x);
        let distance = if delta < 0.0 {
            (initial - angle).rem_euclid(TAU)
        } else {
            (angle - initial).rem_euclid(TAU)
        };
        distance <= delta.abs() + 1e-12 || (TAU - distance).abs() <= 1e-12
    }
}

pub(super) fn constraint(field: &str, reason: impl Into<String>) -> BinPackingError {
    BinPackingError::InvalidConstraint { field: field.into(), reason: reason.into() }
}

fn checked_point(point: Point2D) -> Result<()> {
    if !point.x.is_finite()
        || !point.y.is_finite()
        || point.x.abs() > MAX_COORDINATE
        || point.y.abs() > MAX_COORDINATE
    {
        return Err(constraint("shape", "coordinates must be finite and within +/-1000000"));
    }
    Ok(())
}

fn distance(a: Point2D, b: Point2D) -> f64 {
    (a.x - b.x).hypot(a.y - b.y)
}

fn close(a: Point2D, b: Point2D) -> bool {
    distance(a, b) <= 1e-9
}

fn arc(start: Point2D, end: Point2D, center: Point2D, clockwise: bool) -> Result<Primitive> {
    checked_point(start)?;
    checked_point(end)?;
    checked_point(center)?;
    let radius = distance(start, center);
    if radius <= 0.0
        || radius > MAX_COORDINATE
        || (radius - distance(end, center)).abs() > 1e-9 * radius.max(1.0)
    {
        return Err(constraint("arc", "endpoints must have the same positive finite radius"));
    }
    let initial = (start.y - center.y).atan2(start.x - center.x);
    let final_angle = (end.y - center.y).atan2(end.x - center.x);
    let magnitude = if start == end {
        TAU
    } else if clockwise {
        (initial - final_angle).rem_euclid(TAU)
    } else {
        (final_angle - initial).rem_euclid(TAU)
    };
    if magnitude == 0.0 {
        return Err(constraint("arc", "a non-closed arc must have positive angular length"));
    }
    Ok(Primitive::Arc(CircularArc {
        start,
        end,
        center,
        delta: if clockwise { -magnitude } else { magnitude },
    }))
}

fn circle_points(
    center: Point2D,
    radius: f64,
    sweep: f64,
    initial: f64,
    tol: f64,
) -> Result<Vec<Point2D>> {
    // Each chord has at most tol/4 radial error. The subsequent 2*tol
    // envelope leaves room for the offset operation's 0.05-radian join chords.
    let step = 2.0 * (1.0 - (tol / (4.0 * radius)).min(0.5)).acos();
    let mut count = (sweep.abs() / step).ceil() as usize;
    count = count.max(1);
    if sweep.abs() >= TAU - 1e-12 {
        count = count.max(8).div_ceil(4).saturating_mul(4);
    }
    if count > MAX_RING_POINTS {
        return Err(constraint(
            "curve_tolerance",
            "circular contour needs more than 2048 chords; increase tolerance or rescale",
        ));
    }
    Ok((0..=count)
        .map(|index| {
            let angle = initial + sweep * index as f64 / count as f64;
            let (sin, cos) = angle.sin_cos();
            Point2D { x: center.x + radius * cos, y: center.y + radius * sin }
        })
        .collect())
}

fn line_arc_intersections(start: Point2D, end: Point2D, curved: CircularArc) -> Vec<Point2D> {
    let CircularArc { start: arc_start, center, .. } = curved;
    let dx = end.x - start.x;
    let dy = end.y - start.y;
    let x = start.x - center.x;
    let y = start.y - center.y;
    let radius = distance(arc_start, center);
    let a = dx * dx + dy * dy;
    let b = 2.0 * (x * dx + y * dy);
    let c = x * x + y * y - radius * radius;
    let discriminant = b * b - 4.0 * a * c;
    if discriminant < 0.0 || a == 0.0 {
        return Vec::new();
    }
    let root = discriminant.sqrt();
    [(-b - root) / (2.0 * a), (-b + root) / (2.0 * a)]
        .into_iter()
        .filter(|&t| (0.0..=1.0).contains(&t))
        .map(|t| Point2D { x: start.x + t * dx, y: start.y + t * dy })
        .filter(|p| curved.contains_angle((p.y - center.y).atan2(p.x - center.x)))
        .collect()
}

fn primitive_intersections(first: Primitive, second: Primitive) -> Vec<Point2D> {
    match (first, second) {
        (Primitive::Line(a, b), Primitive::Line(c, d)) => {
            match line_intersection(
                Line::new(Coord { x: a.x, y: a.y }, Coord { x: b.x, y: b.y }),
                Line::new(Coord { x: c.x, y: c.y }, Coord { x: d.x, y: d.y }),
            ) {
                None => Vec::new(),
                Some(LineIntersection::SinglePoint { intersection, .. }) => {
                    vec![Point2D { x: intersection.x, y: intersection.y }]
                }
                Some(LineIntersection::Collinear { intersection }) => vec![
                    Point2D { x: intersection.start.x, y: intersection.start.y },
                    Point2D { x: intersection.end.x, y: intersection.end.y },
                ],
            }
        }
        (Primitive::Line(a, b), Primitive::Arc(curved))
        | (Primitive::Arc(curved), Primitive::Line(a, b)) => line_arc_intersections(a, b, curved),
        (Primitive::Arc(first), Primitive::Arc(second)) => {
            let (c1, c2) = (first.center, second.center);
            let r1 = distance(first.start, c1);
            let r2 = distance(second.start, c2);
            let separation = distance(c1, c2);
            if separation == 0.0 {
                if (r1 - r2).abs() > 1e-9 {
                    return Vec::new();
                }
                let mut points = Vec::new();
                for CircularArc { start, end, center, delta } in [first, second] {
                    let initial = (start.y - center.y).atan2(start.x - center.x);
                    let angle = initial + delta / 2.0;
                    let mid =
                        Point2D { x: center.x + r1 * angle.cos(), y: center.y + r1 * angle.sin() };
                    for p in [start, end, mid] {
                        let angle = (p.y - center.y).atan2(p.x - center.x);
                        if first.contains_angle(angle) && second.contains_angle(angle) {
                            points.push(p);
                        }
                    }
                }
                return points;
            }
            if separation > r1 + r2 || separation < (r1 - r2).abs() {
                return Vec::new();
            }
            let along = (r1 * r1 - r2 * r2 + separation * separation) / (2.0 * separation);
            let h2 = r1 * r1 - along * along;
            if h2 < -1e-9 * r1.max(1.0) {
                return Vec::new();
            }
            let height = h2.max(0.0).sqrt();
            let ux = (c2.x - c1.x) / separation;
            let uy = (c2.y - c1.y) / separation;
            [-1.0, 1.0]
                .into_iter()
                .map(|sign| Point2D {
                    x: c1.x + along * ux - sign * height * uy,
                    y: c1.y + along * uy + sign * height * ux,
                })
                .filter(|p| {
                    first.contains_angle((p.y - c1.y).atan2(p.x - c1.x))
                        && second.contains_angle((p.y - c2.y).atan2(p.x - c2.x))
                })
                .collect()
        }
    }
}

// O(S²) analytic contour validation for S original line/arc segments. Adjacent
// segments may meet at their shared endpoints but may not cross elsewhere.
fn validate_primitives(primitives: &[Primitive]) -> Result<()> {
    for (index, &first) in primitives.iter().enumerate() {
        for (other_index, &second) in primitives.iter().enumerate().skip(index + 1) {
            let mut intersections = primitive_intersections(first, second);
            if intersections.is_empty() {
                continue;
            }
            let neighboring =
                other_index == index + 1 || (index == 0 && other_index + 1 == primitives.len());
            let (a, b) = first.endpoints();
            let (c, d) = second.endpoints();
            let mut shared: Vec<_> = [a, b].into_iter().filter(|p| [c, d].contains(p)).collect();
            shared.sort_by(|a, b| a.x.total_cmp(&b.x).then_with(|| a.y.total_cmp(&b.y)));
            shared.dedup();
            intersections.sort_by(|a, b| a.x.total_cmp(&b.x).then_with(|| a.y.total_cmp(&b.y)));
            intersections.dedup();
            if intersections.len() > shared.len() {
                return Err(constraint(
                    "shape",
                    "contour segments cross beyond their shared endpoints",
                ));
            }
            for point in intersections {
                let common_endpoint = [a, b].iter().any(|&first| {
                    close(point, first) && [c, d].iter().any(|&second| close(first, second))
                });
                if !neighboring || !common_endpoint {
                    return Err(constraint("shape", "contour segments self-intersect or overlap"));
                }
            }
        }
    }
    Ok(())
}

fn flatten(
    contour: &Contour2D,
    tolerance: f64,
    total_points: &mut usize,
) -> Result<(LineString<f64>, bool, f64, Point2D)> {
    let (primitives, curved) = match contour {
        Contour2D::Polygon { vertices } => {
            if vertices.len() < 3 || vertices.len() > MAX_RING_POINTS {
                return Err(constraint("shape", "polygon contours need 3..=2048 vertices"));
            }
            for &point in vertices {
                checked_point(point)?;
            }
            let points = if vertices.first() == vertices.last() {
                &vertices[..vertices.len() - 1]
            } else {
                vertices.as_slice()
            };
            if points.len() < 3 {
                return Err(constraint("shape", "polygon needs three distinct vertices"));
            }
            let mut primitives = Vec::new();
            for index in 0..points.len() {
                let start = points[index];
                let end = points[(index + 1) % points.len()];
                if start == end {
                    return Err(constraint("shape", "adjacent polygon vertices must differ"));
                }
                primitives.push(Primitive::Line(start, end));
            }
            (primitives, false)
        }
        Contour2D::Circle { center, radius } => {
            checked_point(*center)?;
            if !radius.is_finite() || *radius <= 0.0 || *radius > MAX_COORDINATE {
                return Err(constraint("circle.radius", "must be finite and in (0,1000000]"));
            }
            let start = Point2D { x: center.x + radius, y: center.y };
            checked_point(start)?;
            (vec![arc(start, start, *center, false)?], true)
        }
        Contour2D::Curve { start, segments } => {
            checked_point(*start)?;
            if segments.is_empty() || segments.len() > MAX_RING_POINTS {
                return Err(constraint("curve", "needs 1..=2048 segments"));
            }
            let mut current = *start;
            let mut primitives = Vec::new();
            for segment in segments {
                let primitive = match segment {
                    CurveSegment2D::Line { end } => {
                        checked_point(*end)?;
                        if current == *end {
                            return Err(constraint(
                                "curve",
                                "line segments must have positive length",
                            ));
                        }
                        Primitive::Line(current, *end)
                    }
                    CurveSegment2D::Arc { end, center, clockwise } => {
                        arc(current, *end, *center, *clockwise)?
                    }
                };
                current = primitive.endpoints().1;
                primitives.push(primitive);
            }
            if current != *start {
                return Err(constraint("curve", "last endpoint must close the contour"));
            }
            let curved = primitives.iter().any(|p| matches!(p, Primitive::Arc(_)));
            (primitives, curved)
        }
    };
    validate_primitives(&primitives)?;
    let mut points = Vec::new();
    let mut area = 0.0;
    let origin = primitives[0].endpoints().0;
    let mut original_min = origin;
    for primitive in primitives {
        let (start, end) = primitive.endpoints();
        original_min.x = original_min.x.min(start.x).min(end.x);
        original_min.y = original_min.y.min(start.y).min(end.y);
        match primitive {
            Primitive::Line(_, _) => {
                points.push(start);
                area += (start.x - origin.x) * (end.y - origin.y)
                    - (end.x - origin.x) * (start.y - origin.y);
            }
            Primitive::Arc(curved) => {
                let CircularArc { center, delta, .. } = curved;
                // Recovering a declared radius from (center.x + r) - center.x
                // loses precision when the source lies far from the origin.
                let radius = match contour {
                    Contour2D::Circle { radius, .. } => *radius,
                    _ => distance(start, center),
                };
                for (angle, dx, dy) in [
                    (0.0, 1.0, 0.0),
                    (std::f64::consts::FRAC_PI_2, 0.0, 1.0),
                    (std::f64::consts::PI, -1.0, 0.0),
                    (3.0 * std::f64::consts::FRAC_PI_2, 0.0, -1.0),
                ] {
                    if curved.contains_angle(angle) {
                        let extremum =
                            Point2D { x: center.x + dx * radius, y: center.y + dy * radius };
                        checked_point(extremum)?;
                        original_min.x = original_min.x.min(extremum.x);
                        original_min.y = original_min.y.min(extremum.y);
                    }
                }
                let initial = (start.y - center.y).atan2(start.x - center.x);
                let mut sampled = circle_points(center, radius, delta, initial, tolerance)?;
                sampled.pop();
                points.extend(sampled);
                area += (center.x - origin.x) * (end.y - start.y)
                    - (center.y - origin.y) * (end.x - start.x)
                    + radius * radius * delta;
            }
        }
        // Bound the intermediate buffer too, even for a chain of long arcs.
        if points.len() > MAX_RING_POINTS {
            return Err(constraint("shape", "contour approximation exceeds 2048 vertices"));
        }
    }
    if points.len() < 3 || !area.is_finite() || area.abs() <= 1e-14 {
        return Err(constraint("shape", "contour area is degenerate"));
    }
    for &point in &points {
        checked_point(point)?;
    }
    *total_points = total_points.saturating_add(points.len());
    if *total_points > MAX_SOURCE_POINTS {
        return Err(constraint("shape", "prepared geometry exceeds 8192 source vertices"));
    }
    points.push(points[0]);
    Ok((
        LineString::from(points.into_iter().map(|point| (point.x, point.y)).collect::<Vec<_>>()),
        curved,
        area.abs() / 2.0,
        original_min,
    ))
}

pub(super) fn boundary(geometry: &MultiPolygon<f64>) -> MultiLineString<f64> {
    MultiLineString(
        geometry
            .0
            .iter()
            .flat_map(|polygon| {
                std::iter::once(polygon.exterior().clone())
                    .chain(polygon.interiors().iter().cloned())
            })
            .collect(),
    )
}

/// Validate the geometry returned by the offset operation before using
/// its bounds to construct anchors.
fn envelope_bounds(geometry: &MultiPolygon<f64>) -> Result<Rect<f64>> {
    if geometry.0.is_empty()
        || !geometry.is_valid()
        || !geometry.coords_iter().all(|p| p.x.is_finite() && p.y.is_finite())
    {
        return Err(constraint("curve_tolerance", "conservative envelope is empty or invalid"));
    }
    geometry.bounding_rect().ok_or_else(|| constraint("shape", "missing envelope bounds"))
}

pub(super) fn prepare_shape(
    shape: &Shape2D,
    options: &IrregularOptions,
    role: Role,
) -> Result<PreparedShape> {
    if shape.components.is_empty() || shape.components.len() > 16 {
        return Err(constraint("shape.components", "must contain 1..=16 rigid components"));
    }
    let mut polygons = Vec::new();
    let mut curved = false;
    let mut material_area = 0.0;
    let mut points = 0usize;
    let mut original_min = Point2D { x: MAX_COORDINATE, y: MAX_COORDINATE };
    for component in &shape.components {
        if component.holes.len() > 256 {
            return Err(constraint("shape.holes", "at most 256 holes per component are supported"));
        }
        let (mut outer, has_curves, outer_area, source_min) =
            flatten(&component.exterior, options.curve_tolerance, &mut points)?;
        original_min.x = original_min.x.min(source_min.x);
        original_min.y = original_min.y.min(source_min.y);
        if Polygon::new(outer.clone(), Vec::new()).signed_area() < 0.0 {
            outer.0.reverse();
        }
        let mut holes = Vec::new();
        let mut area = outer_area;
        let mut component_curved = has_curves;
        for hole in &component.holes {
            let (mut ring, has_curves, hole_area, _) =
                flatten(hole, options.curve_tolerance, &mut points)?;
            if Polygon::new(ring.clone(), Vec::new()).signed_area() > 0.0 {
                ring.0.reverse();
            }
            area -= hole_area;
            component_curved |= has_curves;
            holes.push(ring);
        }
        let polygon = Polygon::new(outer, holes);
        polygon.check_validation().map_err(|error| constraint("shape", error.to_string()))?;
        if polygon
            .interiors()
            .iter()
            .any(|hole| Euclidean.distance(polygon.exterior(), hole) == 0.0)
        {
            return Err(constraint("shape", "holes must be strictly inside their exterior"));
        }
        if area <= 0.0 || !area.is_finite() {
            return Err(constraint("shape", "holes must leave positive material area"));
        }
        if component_curved {
            let bounds = polygon
                .bounding_rect()
                .ok_or_else(|| constraint("shape", "missing shape bounds"))?;
            let span = bounds.width().max(bounds.height());
            let magnitude = bounds
                .min()
                .x
                .abs()
                .max(bounds.min().y.abs())
                .max(bounds.max().x.abs())
                .max(bounds.max().y.abs());
            if options.curve_tolerance < (span * 1e-7).max(magnitude * 1e-9).max(1e-8) {
                return Err(constraint(
                    "curve_tolerance",
                    "too small for the coordinate scale; rescale or increase tolerance",
                ));
            }
            // When curves are near another ring, chord topology alone cannot
            // certify the source hole. Reject the uncertain input before offsetting.
            let rings: Vec<_> =
                std::iter::once(polygon.exterior()).chain(polygon.interiors()).collect();
            for (index, first) in rings.iter().enumerate() {
                for second in rings.iter().skip(index + 1) {
                    if Euclidean.distance(*first, *second) <= 4.0 * options.curve_tolerance {
                        return Err(constraint(
                            "curve_tolerance",
                            "curved ring separation is uncertain at this tolerance",
                        ));
                    }
                }
            }
        }
        curved |= component_curved;
        material_area += area;
        polygons.push(polygon);
    }
    let original = MultiPolygon(polygons);
    original
        .check_validation()
        .map_err(|error| constraint("shape.components", error.to_string()))?;
    if curved {
        for (index, first) in original.0.iter().enumerate() {
            for second in original.0.iter().skip(index + 1) {
                let first = boundary(&MultiPolygon(vec![first.clone()]));
                let second = boundary(&MultiPolygon(vec![second.clone()]));
                if Euclidean.distance(&first, &second) <= 4.0 * options.curve_tolerance {
                    return Err(constraint(
                        "curve_tolerance",
                        "component separation is uncertain at this tolerance",
                    ));
                }
            }
        }
    }
    let geometry = if curved {
        let distance = match role {
            Role::Bin => -2.0 * options.curve_tolerance,
            Role::Item => 2.0 * options.curve_tolerance,
        };
        original.buffer_with_style(BufferStyle::new(distance).line_join(LineJoin::Round(0.05)))
    } else {
        original
    };
    let bounds = envelope_bounds(&geometry)?;
    let circle = if shape.components.len() == 1 && shape.components[0].holes.is_empty() {
        match shape.components[0].exterior {
            Contour2D::Circle { center, radius } => Some(Circle { center, radius }),
            _ => None,
        }
    } else {
        None
    };
    Ok(PreparedShape {
        boundary: boundary(&geometry),
        geometry,
        bounds,
        material_area,
        circle,
        original_min,
    })
}

pub(super) fn transform(
    shape: &PreparedShape,
    angle: f64,
    mirrored: bool,
    x: f64,
    y: f64,
) -> PreparedShape {
    let (sin, cos) = if (angle / 90.0).fract() == 0.0 {
        match (angle as u32 / 90) % 4 {
            0 => (0.0, 1.0),
            1 => (1.0, 0.0),
            2 => (0.0, -1.0),
            _ => (-1.0, 0.0),
        }
    } else {
        angle.to_radians().sin_cos()
    };
    let apply = |point: Coord<f64>| {
        let px = if mirrored { -point.x } else { point.x };
        Coord { x: px * cos - point.y * sin + x, y: px * sin + point.y * cos + y }
    };
    let geometry = shape.geometry.map_coords(apply);
    let bounds = geometry.bounding_rect().unwrap_or(shape.bounds);
    let circle = shape.circle.map(|circle| {
        let center = apply(Coord { x: circle.center.x, y: circle.center.y });
        Circle { center: Point2D { x: center.x, y: center.y }, radius: circle.radius }
    });
    PreparedShape {
        boundary: boundary(&geometry),
        geometry,
        bounds,
        material_area: shape.material_area,
        circle,
        original_min: shape.original_min,
    }
}

pub(super) fn actual_bounds(shape: &PreparedShape) -> Rect<f64> {
    match shape.circle {
        Some(circle) => Rect::new(
            (circle.center.x - circle.radius, circle.center.y - circle.radius),
            (circle.center.x + circle.radius, circle.center.y + circle.radius),
        ),
        None => shape.bounds,
    }
}

/// Match the geometry used by the pair predicates. In mixed contacts the
/// conservative envelope of a circle extends beyond its source radius.
pub(super) fn contact_bounds(
    first: &PreparedShape,
    second: &PreparedShape,
) -> (Rect<f64>, Rect<f64>) {
    if first.circle.is_some() && second.circle.is_some() {
        (actual_bounds(first), actual_bounds(second))
    } else {
        (first.bounds, second.bounds)
    }
}

// Only near contact: compare the shortest round-trip decimal representations
// on a common integer grid. In particular 0.5 - 0.4 is exactly 0.1 here.
// Unsupported precision or overflow cannot establish clearance.
fn decimal_grid<const N: usize>(values: [f64; N]) -> Option<[i128; N]> {
    if values.iter().all(|v| v.fract() == 0.0) {
        return Some(values.map(|v| v as i128));
    }
    let texts = values.map(|value| value.to_string());
    let places = |text: &str| text.split_once('.').map_or(0, |(_, digits)| digits.len());
    let scale = texts.iter().map(|text| places(text)).max()?;
    let mut scaled = [0; N];
    for (entry, text) in scaled.iter_mut().zip(texts) {
        let shift = u32::try_from(scale - places(&text)).ok()?;
        let digits = text.replace('.', "").parse::<i128>().ok()?;
        *entry = digits.checked_mul(10_i128.checked_pow(shift)?)?;
    }
    Some(scaled)
}

fn clears(limit: f64, occupied: f64, spacing: f64) -> bool {
    if spacing == 0.0 {
        return limit >= occupied;
    }
    if limit <= occupied {
        return false;
    }
    // Use the error window only to select arithmetic, never as extra room.
    let delta = limit - occupied - spacing;
    let scale = limit.abs() + occupied.abs() + spacing;
    if delta.abs() > 8.0 * f64::EPSILON * scale
        || (limit.fract() == 0.0 && occupied.fract() == 0.0 && spacing.fract() == 0.0)
    {
        return delta >= 0.0;
    }
    decimal_grid([limit, occupied, spacing]).is_some_and(|[end, start, gap]| {
        start.checked_add(gap).is_some_and(|required| end >= required)
    })
}

// For containment the allowed center distance is R - r - gap. For separate
// discs the minimum distance is R + r + gap. Keep every term separate until
// the near-contact comparison, including the original center coordinates.
fn circles_clear(a: Circle, b: Circle, spacing: f64, inside: bool) -> bool {
    let (p, q) = (a.center, b.center);
    let distance = distance(p, q);
    let delta = if inside {
        b.radius - a.radius - spacing - distance
    } else {
        distance - a.radius - b.radius - spacing
    };
    let scale = p.x.abs() + p.y.abs() + q.x.abs() + q.y.abs() + a.radius + b.radius + spacing;
    if delta.abs() > 16.0 * f64::EPSILON * scale {
        return delta > 0.0;
    }
    let Some([ax, ay, bx, by, ra, rb, gap]) =
        decimal_grid([p.x, p.y, q.x, q.y, a.radius, b.radius, spacing])
    else {
        return false;
    };
    let Some(margin) = ra.checked_add(gap) else {
        return false;
    };
    let Some(reach) = (if inside { rb.checked_sub(margin) } else { rb.checked_add(margin) })
        .and_then(|value| u128::try_from(value).ok())
    else {
        return false;
    };
    let (dx, dy) = (ax.abs_diff(bx), ay.abs_diff(by));
    if dx == 0 || dy == 0 {
        return if inside { dx.max(dy) <= reach } else { dx.max(dy) >= reach };
    }
    // A scaled coordinate can fit in 128 bits even when its square cannot.
    // carrying_mul returns (low, high). A carry out of the high sum puts
    // the distance beyond every possible squared reach.
    let (xx, high_x) = dx.carrying_mul(dx, 0);
    let (low, high_y) = dy.carrying_mul(dy, xx);
    let Some(high) = high_x.checked_add(high_y) else {
        return !inside;
    };
    let (low_r, high_r) = reach.carrying_mul(reach, 0);
    if inside { (high, low) <= (high_r, low_r) } else { (high, low) >= (high_r, low_r) }
}

// A validated polygon with four axis-aligned sides, no holes, and no other
// components coincides with its envelope.
pub(super) fn is_rectangle(shape: &PreparedShape) -> bool {
    let [polygon] = shape.geometry.0.as_slice() else {
        return false;
    };
    let ring = &polygon.exterior().0;
    polygon.interiors().is_empty()
        && ring.len() == 5
        && ring.windows(2).all(|edge| edge[0].x == edge[1].x || edge[0].y == edge[1].y)
}

pub(super) fn overlaps(first: &PreparedShape, second: &PreparedShape, spacing: f64) -> bool {
    if let (Some(a), Some(b)) = (first.circle, second.circle) {
        return !circles_clear(a, b, spacing, false);
    }
    // A separating axis of the conservative envelopes proves clearance in
    // O(1). Overlapping bounds still require full polygon and hole predicates.
    let (a, b) = (first.bounds, second.bounds);
    if clears(a.min().x, b.max().x, spacing)
        || clears(b.min().x, a.max().x, spacing)
        || clears(a.min().y, b.max().y, spacing)
        || clears(b.min().y, a.max().y, spacing)
    {
        return false;
    }
    if is_rectangle(first) && is_rectangle(second) {
        // Overlapping projections leave only the axis test above. Otherwise
        // compare the nearest corners as points, keeping the original decimal
        // coordinates until the distance comparison.
        let x0 = a.max().x.min(b.max().x);
        let x1 = a.min().x.max(b.min().x);
        let y0 = a.max().y.min(b.max().y);
        let y1 = a.min().y.max(b.min().y);
        if x0 >= x1 || y0 >= y1 {
            return true;
        }
        let corner = |x, y| Circle { center: Point2D { x, y }, radius: 0.0 };
        return !circles_clear(corner(x0, y0), corner(x1, y1), spacing, false);
    }
    // Most rejected strip probes put a corner strictly inside another part.
    // A single such witness proves interior overlap for valid polygons. Keep
    // boundary contacts, crossing edges and holes on the full topology path.
    if let ([p], [q]) = (first.geometry.0.as_slice(), second.geometry.0.as_slice())
        && p.exterior().0.len() <= 32
        && q.exterior().0.len() <= 32
        && p.interiors().is_empty()
        && q.interiors().is_empty()
        && (p == q
            || p.exterior().0.iter().any(|c| q.coordinate_position(c) == CoordPos::Inside)
            || q.exterior().0.iter().any(|c| p.coordinate_position(c) == CoordPos::Inside))
    {
        return true;
    }
    if first.geometry.relate(&second.geometry).get(CoordPos::Inside, CoordPos::Inside)
        == Dimensions::TwoDimensional
    {
        return true;
    }
    spacing > 0.0 && Euclidean.distance(&first.geometry, &second.geometry) < spacing
}

pub(super) fn covered_by(item: &PreparedShape, bin: &PreparedShape, spacing: f64) -> bool {
    if let (Some(item), Some(bin)) = (item.circle, bin.circle) {
        return circles_clear(item, bin, spacing, true);
    }
    if is_rectangle(bin) {
        let (a, b) = (item.bounds, bin.bounds);
        return clears(a.min().x, b.min().x, spacing)
            && clears(a.min().y, b.min().y, spacing)
            && clears(b.max().x, a.max().x, spacing)
            && clears(b.max().y, a.max().y, spacing);
    }
    bin.geometry.relate(&item.geometry).is_covers()
        && (spacing == 0.0 || Euclidean.distance(&bin.boundary, &item.geometry) >= spacing)
}

pub(super) fn anchor_vertices(shape: &PreparedShape) -> (Vec<Point2D>, bool) {
    let mut points: Vec<_> =
        shape.geometry.coords_iter().map(|coord| Point2D { x: coord.x, y: coord.y }).collect();
    points.sort_by(|a, b| a.y.total_cmp(&b.y).then_with(|| a.x.total_cmp(&b.x)));
    points.dedup_by(|a, b| a == b);
    // The geometric predicate still sees every vertex. Contact enumeration is a
    // bounded heuristic; retain evenly sampled contour points plus all bounds.
    let sampled = points.len() > 64;
    if sampled {
        let stride = points.len().div_ceil(60);
        points = points.into_iter().step_by(stride).collect();
    }
    let bounds = actual_bounds(shape);
    points.extend([
        Point2D { x: bounds.min().x, y: bounds.min().y },
        Point2D { x: bounds.max().x, y: bounds.min().y },
        Point2D { x: bounds.min().x, y: bounds.max().y },
        Point2D { x: bounds.max().x, y: bounds.max().y },
    ]);
    (points, sampled)
}

pub(super) fn rectangle_center(bounds: Rect<f64>) -> Point2D {
    Point2D {
        x: (bounds.min().x + bounds.max().x) / 2.0,
        y: (bounds.min().y + bounds.max().y) / 2.0,
    }
}
