//! Indexed contact-anchor construction and bounded polygon-aware beam search.

mod insertion;
mod production;
mod profile;
mod strip;

use std::cmp::Ordering;
use std::collections::HashSet;
use std::rc::Rc;

use geo::{CoordsIter, Validation};

use super::geometry::{
    PreparedShape, Role, actual_bounds, anchor_vertices, constraint, contact_bounds, covered_by,
    overlaps, prepare_shape, rectangle_center, ring_bounds, transform,
};
use super::{
    IrregularLayout, IrregularObjective, IrregularOptions, IrregularPlacement, IrregularProblem,
    IrregularSolution, Point2D,
};
use crate::{BinPackingError, Result};

const MAX_PARTS: usize = 1_000_000;
const MAX_SHEET_PARTS: usize = 10_000;
const CONTACT_LIMIT: usize = 64;
const MAX_CONSTRUCTION_PROBES: usize = 32_768;
const MAX_TOTAL_VERTICES: usize = 262_144;
const MAX_ANCHOR_PROPOSALS: usize = 16_384;
const STRIP_ALGORITHM: &str = "native_irregular_strip";
const ALGORITHM: &str = "native_irregular_contact";

/// Use the same binary length grid for strip profiles and relocation,
/// with a separate precision budget for each search.
fn strip_tick(span: f64, bits: i32) -> Option<f64> {
    if span <= 0. {
        return None;
    }
    let tick = 2f64.powi(span.log2().ceil() as i32 - bits);
    if !(tick > 0. && tick.is_finite()) {
        return None;
    }
    Some(tick)
}

/// Lower-wall coordinate at least `margin` above `lo` under exact `clears`.
fn margin_lower(lo: f64, margin: f64) -> f64 {
    let mut target = lo + margin;
    if margin > 0.0 && !super::geometry::clears(target, lo, margin) {
        target = target.next_up();
    }
    target
}

/// Upper-wall coordinate at least `margin` below `hi` under exact `clears`.
fn margin_upper(hi: f64, margin: f64) -> f64 {
    let mut target = hi - margin;
    if margin > 0.0 && !super::geometry::clears(hi, target, margin) {
        target = target.next_down();
    }
    target
}

/// Translation aligning `bound_min` to at least `target` without 1-ULP underflow.
fn nudge_lower(target: f64, bound_min: f64) -> f64 {
    let mut t = target - bound_min;
    if bound_min + t < target {
        t = t.next_up();
    }
    t
}

/// Translation aligning `bound_max` to at most `target` without 1-ULP overflow.
fn nudge_upper(target: f64, bound_max: f64) -> f64 {
    let mut t = target - bound_max;
    if bound_max + t > target {
        t = t.next_down();
    }
    t
}

/// Align `[lo, hi]` to `target` within `[min_wall, max_wall]`, clamping sub-nanometre
/// upper-wall overshoot when the part fits inside both walls.
fn align_in_walls(target: f64, lo: f64, hi: f64, min_wall: f64, max_wall: f64) -> f64 {
    let mut t = nudge_lower(target, lo);
    if hi + t > max_wall && hi + t - max_wall <= 1e-9 {
        let upper = nudge_upper(max_wall, hi);
        if lo + upper >= min_wall {
            t = upper;
        }
    }
    t
}

struct Oriented {
    geometry: PreparedShape,
    anchors: Vec<Point2D>,
    anchors_sampled: bool,
    angle: f64,
    mirrored: bool,
}

struct PreparedBin {
    geometry: PreparedShape,
    anchors: Vec<Point2D>,
    anchors_sampled: bool,
    defects: Vec<PreparedShape>,
    defect_anchors: Vec<(Vec<Point2D>, bool)>,
}

struct PreparedGeometry {
    bins: Vec<PreparedBin>,
    demands: Vec<PreparedShape>,
    total_quantity: usize,
    angular_sampling: bool,
}

struct PreparedProblem {
    geometry: PreparedGeometry,
    orientations: Vec<Vec<Oriented>>,
}

impl std::ops::Deref for PreparedProblem {
    type Target = PreparedGeometry;

    fn deref(&self) -> &Self::Target {
        &self.geometry
    }
}

fn charge_vertices(total: &mut usize, shape: &PreparedShape) -> Result<()> {
    *total = total.saturating_add(shape.geometry.coords_count());
    if *total > MAX_TOTAL_VERTICES {
        return Err(constraint(
            "geometry",
            "prepared source shapes/defects exceed 262144 vertices",
        ));
    }
    Ok(())
}

fn validate_options(options: &IrregularOptions) -> Result<()> {
    if options.max_states > 200_000
        || !(1..=32).contains(&options.beam_width)
        || !(1..=512).contains(&options.max_candidates_per_item)
        || !(1..=128).contains(&options.max_orientations)
    {
        return Err(constraint(
            "search",
            "requires states 0..=200000, beam 1..=32, candidates 1..=512 and orientations 1..=128",
        ));
    }
    if !options.rotation_step_degrees.is_finite()
        || !(0.1..=180.0).contains(&options.rotation_step_degrees)
        || !options.curve_tolerance.is_finite()
        || !(1e-8..=10_000.0).contains(&options.curve_tolerance)
    {
        return Err(constraint(
            "geometry",
            "angular step must be 0.1..=180 degrees and curve tolerance 1e-8..=10000",
        ));
    }
    for value in [options.item_spacing, options.bin_spacing, options.defect_spacing] {
        if !value.is_finite() || !(0.0..=1_000_000.0).contains(&value) {
            return Err(constraint("spacing", "must be finite, nonnegative and at most 1000000"));
        }
    }
    Ok(())
}

fn open_objective(objective: IrregularObjective) -> bool {
    matches!(
        objective,
        IrregularObjective::OpenDimensionX
            | IrregularObjective::OpenDimensionY
            | IrregularObjective::OpenDimensionXY
    )
}

fn prepare_geometry(
    problem: &IrregularProblem,
    options: &IrregularOptions,
) -> Result<PreparedGeometry> {
    validate_options(options)?;
    if problem.bins.is_empty()
        || problem.bins.len() > 64
        || problem.demands.is_empty()
        || problem.demands.len() > 10_000
        || problem.demands.iter().any(|d| d.quantity == 0 || d.quantity > MAX_PARTS)
    {
        return Err(constraint(
            "problem",
            "requires 1..=64 stocks, 1..=10000 demands and 1..=1000000 copies per row",
        ));
    }
    let total_quantity = problem.demands.iter().fold(0usize, |n, d| n.saturating_add(d.quantity));
    if total_quantity > MAX_PARTS {
        return Err(constraint("demands.quantity", "at most 1000000 total parts are supported"));
    }
    if open_objective(options.objective) && problem.bins.len() != 1 {
        return Err(constraint("objective", "open dimensions require one maximum bin type"));
    }
    for bin in &problem.bins {
        if bin.name.trim().is_empty()
            || !bin.cost.is_finite()
            || bin.cost < 0.0
            || !(bin.cost * (total_quantity + 1) as f64).is_finite()
            || !bin.spacing.is_finite()
            || !(0.0..=1_000_000.0).contains(&bin.spacing)
            || bin.defects.len() > 256
        {
            return Err(constraint(
                "bins",
                "invalid label, cost, spacing, defect count or aggregate cost",
            ));
        }
    }
    let mut vertices = 0usize;
    let mut bins = Vec::new();
    for bin in &problem.bins {
        let geometry = prepare_shape(&bin.shape, options, Role::Bin)?;
        charge_vertices(&mut vertices, &geometry)?;
        let (anchors, anchors_sampled) = anchor_vertices(&geometry);
        let mut defects = Vec::new();
        let mut defect_anchors = Vec::new();
        for defect in &bin.defects {
            let prepared = prepare_shape(defect, options, Role::Item)?;
            if !covered_by(&prepared, &geometry, 0.0) {
                return Err(constraint(
                    "bins.defects",
                    "defects must lie inside the usable bin at the selected tolerance",
                ));
            }
            charge_vertices(&mut vertices, &prepared)?;
            defect_anchors.push(anchor_vertices(&prepared));
            defects.push(prepared);
        }
        bins.push(PreparedBin { geometry, anchors, anchors_sampled, defects, defect_anchors });
    }
    let mut demands = Vec::new();
    let mut angular_sampling = false;
    for demand in &problem.demands {
        if demand.name.trim().is_empty()
            || !demand.profit.is_finite()
            || demand.profit < 0.0
            || !(demand.profit * (total_quantity + 1) as f64).is_finite()
            || demand.allowed_rotations.is_empty()
            || demand.allowed_rotations.len() > 128
        {
            return Err(constraint("demands", "invalid label, profit or rotation range count"));
        }
        let shape = prepare_shape(&demand.shape, options, Role::Item)?;
        charge_vertices(&mut vertices, &shape)?;
        for range in &demand.allowed_rotations {
            if !range.start.is_finite()
                || !range.end.is_finite()
                || !(0.0..=360.0).contains(&range.start)
                || !(range.start..=360.0).contains(&range.end)
            {
                return Err(constraint(
                    "allowed_rotations",
                    "requires inclusive finite intervals in 0..=360 degrees",
                ));
            }
            let span = range.end - range.start;
            angular_sampling |= span > 0.0 && shape.circle.is_none();
        }
        demands.push(shape);
    }
    Ok(PreparedGeometry { bins, demands, total_quantity, angular_sampling })
}

fn prepare_orientations(
    problem: &IrregularProblem,
    options: &IrregularOptions,
    geometry: &PreparedGeometry,
) -> Result<Vec<Vec<Oriented>>> {
    let mut orientations = Vec::with_capacity(problem.demands.len());
    let mut oriented_vertices = 0usize;
    for (demand, shape) in problem.demands.iter().zip(&geometry.demands) {
        let mut angles = Vec::new();
        for range in &demand.allowed_rotations {
            let span = range.end - range.start;
            if shape.circle.is_some() {
                if angles.is_empty() {
                    angles.push(range.start);
                }
                continue;
            }
            let steps = (span / options.rotation_step_degrees).ceil() as usize;
            // Validated spans are at most 360° and the minimum step is 0.1°.
            debug_assert!(steps <= 3_600);
            if steps == 0 {
                angles.push(range.start);
            } else {
                for step in 0..=steps {
                    angles.push(if step == steps {
                        range.end
                    } else {
                        range.start + span * step as f64 / steps as f64
                    });
                }
                angles.push(range.start + span / 2.0);
            }
        }
        angles.sort_by(f64::total_cmp);
        angles.dedup();
        // Zero and 360 produce the same rigid geometry. Keep a legal witness.
        if angles.first() == Some(&0.0) && angles.last() == Some(&360.0) {
            angles.pop();
        }
        let mirrors = if demand.can_mirror && shape.circle.is_none() { 2 } else { 1 };
        if angles.len().saturating_mul(mirrors) > options.max_orientations {
            return Err(constraint(
                "max_orientations",
                "increase the orientation cap or angular step to cover the declared intervals",
            ));
        }
        oriented_vertices = oriented_vertices
            .saturating_add(shape.geometry.coords_count().saturating_mul(angles.len() * mirrors));
        if oriented_vertices > 2_097_152 {
            return Err(constraint("geometry", "oriented demands exceed 2097152 vertices"));
        }
        let mut variants = Vec::new();
        for mirrored in [false, true].into_iter().take(mirrors) {
            for &angle in &angles {
                let rotated = transform(shape, angle, mirrored, 0.0, 0.0);
                let (anchors, anchors_sampled) = anchor_vertices(&rotated);
                variants.push(Oriented {
                    geometry: rotated,
                    anchors,
                    anchors_sampled,
                    angle,
                    mirrored,
                });
            }
        }
        orientations.push(variants);
    }
    Ok(orientations)
}

fn prepare(problem: &IrregularProblem, options: &IrregularOptions) -> Result<PreparedProblem> {
    let geometry = prepare_geometry(problem, options)?;
    let orientations = prepare_orientations(problem, options, &geometry)?;
    Ok(PreparedProblem { geometry, orientations })
}

#[derive(Clone)]
struct Placed {
    placement: IrregularPlacement,
    // Sibling beam states share all previously placed, immutable polygons.
    geometry: Rc<PreparedShape>,
    anchors: Option<Rc<(Vec<Point2D>, bool)>>,
}

#[derive(Clone)]
struct OpenBin {
    source: usize,
    placements: Vec<Placed>,
}

#[derive(Clone)]
struct State {
    layouts: Vec<OpenBin>,
    usage: Vec<usize>,
    counts: Vec<usize>,
}

impl State {
    fn new(problem: &IrregularProblem) -> Self {
        Self {
            layouts: Vec::new(),
            usage: vec![0; problem.bins.len()],
            counts: vec![0; problem.demands.len()],
        }
    }

    fn placed_count(&self) -> usize {
        self.counts.iter().sum()
    }

    fn cost(&self, problem: &IrregularProblem) -> f64 {
        self.usage
            .iter()
            .zip(&problem.bins)
            .map(|(&quantity, bin)| quantity as f64 * bin.cost)
            .sum()
    }

    fn profit(&self, problem: &IrregularProblem) -> f64 {
        self.counts
            .iter()
            .zip(&problem.demands)
            .map(|(&quantity, demand)| quantity as f64 * demand.profit)
            .sum()
    }

    fn extents(&self, prepared: &PreparedProblem) -> (f64, f64) {
        let mut width = 0.0f64;
        let mut height = 0.0f64;
        for layout in &self.layouts {
            let origin = prepared.bins[layout.source].geometry.original_min;
            for placed in &layout.placements {
                let bounds = actual_bounds(&placed.geometry);
                width = width.max(bounds.max().x - origin.x);
                height = height.max(bounds.max().y - origin.y);
            }
        }
        (width, height)
    }
}

fn compare_states(
    first: &State,
    second: &State,
    problem: &IrregularProblem,
    prepared: &PreparedProblem,
    objective: IrregularObjective,
) -> Ordering {
    let count = || second.placed_count().cmp(&first.placed_count());
    let cost = || first.cost(problem).total_cmp(&second.cost(problem));
    let bins = || first.layouts.len().cmp(&second.layouts.len());
    let extent = || {
        let (fw, fh) = first.extents(prepared);
        let (sw, sh) = second.extents(prepared);
        match objective {
            IrregularObjective::OpenDimensionX => fw.total_cmp(&sw).then_with(|| fh.total_cmp(&sh)),
            IrregularObjective::OpenDimensionY => fh.total_cmp(&sh).then_with(|| fw.total_cmp(&sw)),
            _ => (fw * fh).total_cmp(&(sw * sh)).then_with(|| (fw + fh).total_cmp(&(sw + sh))),
        }
    };
    match objective {
        IrregularObjective::Knapsack => second
            .profit(problem)
            .total_cmp(&first.profit(problem))
            .then_with(cost)
            .then_with(bins)
            .then_with(count),
        IrregularObjective::TotalCost => count().then_with(cost).then_with(bins).then_with(extent),
        IrregularObjective::OpenDimensionX
        | IrregularObjective::OpenDimensionY
        | IrregularObjective::OpenDimensionXY => {
            count().then_with(bins).then_with(extent).then_with(cost)
        }
        _ => count().then_with(bins).then_with(cost).then_with(extent),
    }
}

struct Candidate {
    target: usize,
    source: usize,
    placement: IrregularPlacement,
    geometry: PreparedShape,
    capacity: f64,
}

fn feasible(
    candidate: &PreparedShape,
    bin: &PreparedBin,
    placed: &[Placed],
    options: &IrregularOptions,
    boundary_spacing: f64,
) -> bool {
    // Test each pair once. Exact circle pairs can reject before validation,
    // while every polygon predicate requires a valid transformed outline.
    let clear = |analytic: bool| {
        let applies = |other: &PreparedShape| {
            (candidate.circle.is_some() && other.circle.is_some()) == analytic
        };
        (!applies(&bin.geometry) || covered_by(candidate, &bin.geometry, boundary_spacing))
            && !bin
                .defects
                .iter()
                .any(|d| applies(d) && overlaps(candidate, d, options.defect_spacing))
            && !placed.iter().any(|p| {
                applies(&p.geometry) && overlaps(candidate, &p.geometry, options.item_spacing)
            })
    };
    (candidate.circle.is_none() || clear(true)) && candidate.geometry.is_valid() && clear(false)
}

fn push_anchor(anchors: &mut Vec<Point2D>, point: Point2D) {
    if point.x.is_finite()
        && point.y.is_finite()
        && point.x.abs() <= 4_000_000.0
        && point.y.abs() <= 4_000_000.0
    {
        anchors.push(point);
    }
}

// Keep the four axial contacts exact. A trigonometric residual on the other
// axis can put a nominally tangent circle outside the serialized boundary.
fn circle_directions() -> impl Iterator<Item = (f64, f64)> {
    (0..8).map(|index| match index {
        0 => (1.0, 0.0),
        2 => (0.0, 1.0),
        4 => (-1.0, 0.0),
        6 => (0.0, -1.0),
        _ => {
            let (sin, cos) = (f64::from(index) * std::f64::consts::FRAC_PI_4).sin_cos();
            (cos, sin)
        }
    })
}

// Contact generation is O((P + D) * V²) for sampled vertex sets V<=68,
// followed by sorting. Every acceptance predicate uses the full polygons.
fn anchors(
    bin: &PreparedBin,
    existing: &[Placed],
    contacts: &[(Point2D, f64)],
    base_omitted: bool,
    oriented: &Oriented,
    options: &IrregularOptions,
    boundary_spacing: f64,
) -> (Vec<Point2D>, bool) {
    let mut priority = Vec::new();
    let (bounds, container) = contact_bounds(&oriented.geometry, &bin.geometry);
    let xs = [
        nudge_lower(margin_lower(container.min().x, boundary_spacing), bounds.min().x),
        nudge_upper(margin_upper(container.max().x, boundary_spacing), bounds.max().x),
    ];
    let ys = [
        nudge_lower(margin_lower(container.min().y, boundary_spacing), bounds.min().y),
        nudge_upper(margin_upper(container.max().y, boundary_spacing), bounds.max().y),
    ];
    for x in xs {
        for y in ys {
            push_anchor(&mut priority, Point2D { x, y });
        }
    }
    let center = rectangle_center(container);
    let item_center = rectangle_center(bounds);
    push_anchor(
        &mut priority,
        Point2D { x: center.x - item_center.x, y: center.y - item_center.y },
    );
    // Circle centers have analytic contact loci. These witnesses avoid losing
    // useful tangencies among thousands of sampled polygon-vertex alignments.
    if let Some(item) = oriented.geometry.circle {
        if let Some(container) = bin.geometry.circle {
            let radius = container.radius - item.radius - boundary_spacing;
            if radius >= 0.0 {
                for (cos, sin) in circle_directions() {
                    push_anchor(
                        &mut priority,
                        Point2D {
                            x: container.center.x + radius * cos - item.center.x,
                            y: container.center.y + radius * sin - item.center.y,
                        },
                    );
                }
            }
        }
        for (other, gap) in existing
            .iter()
            .map(|p| (p.geometry.as_ref(), options.item_spacing))
            .chain(bin.defects.iter().map(|d| (d, options.defect_spacing)))
        {
            if let Some(other) = other.circle {
                let radius = item.radius + other.radius + gap;
                for (cos, sin) in circle_directions() {
                    push_anchor(
                        &mut priority,
                        Point2D {
                            x: other.center.x + radius * cos - item.center.x,
                            y: other.center.y + radius * sin - item.center.y,
                        },
                    );
                }
            }
        }
    }
    let item_vertices = &oriented.anchors;
    let mut omitted = base_omitted | oriented.anchors_sampled;
    for other in existing {
        let (bounds, other_bounds) = contact_bounds(&oriented.geometry, &other.geometry);
        // Hole lower-left anchors make enclosed material voids available to
        // unrelated parts instead of treating a holed item as its bounding box.
        for polygon in &other.geometry.geometry.0 {
            for hole in polygon.interiors() {
                let hole = ring_bounds(hole);
                push_anchor(
                    &mut priority,
                    Point2D {
                        x: nudge_lower(hole.min().x + options.item_spacing, bounds.min().x),
                        y: nudge_lower(hole.min().y + options.item_spacing, bounds.min().y),
                    },
                );
            }
        }
        for (x, y) in [
            (
                nudge_lower(other_bounds.max().x + options.item_spacing, bounds.min().x),
                nudge_lower(other_bounds.min().y, bounds.min().y),
            ),
            (
                nudge_lower(other_bounds.min().x, bounds.min().x),
                nudge_lower(other_bounds.max().y + options.item_spacing, bounds.min().y),
            ),
            (
                nudge_upper(other_bounds.min().x - options.item_spacing, bounds.max().x),
                nudge_lower(other_bounds.min().y, bounds.min().y),
            ),
            (
                nudge_lower(other_bounds.min().x, bounds.min().x),
                nudge_upper(other_bounds.min().y - options.item_spacing, bounds.max().y),
            ),
        ] {
            push_anchor(&mut priority, Point2D { x, y });
        }
    }
    let mut points = Vec::new();
    'contacts: for &(contact, gap) in contacts {
        for vertex in item_vertices {
            for (dx, dy) in [(0.0, 0.0), (gap, 0.0), (-gap, 0.0), (0.0, gap), (0.0, -gap)]
                .into_iter()
                .take(if gap == 0.0 { 1 } else { 5 })
            {
                if points.len() == MAX_ANCHOR_PROPOSALS {
                    omitted = true;
                    break 'contacts;
                }
                push_anchor(
                    &mut points,
                    Point2D { x: contact.x - vertex.x + dx, y: contact.y - vertex.y + dy },
                );
            }
        }
    }
    // Count raw proposals against the cap, but sort only plausible contacts.
    let in_bounds = |p: &Point2D| {
        p.x + bounds.min().x >= container.min().x
            && p.y + bounds.min().y >= container.min().y
            && p.x + bounds.max().x <= container.max().x
            && p.y + bounds.max().y <= container.max().y
    };
    points.retain(in_bounds);
    points.sort_unstable_by(|a, b| a.y.total_cmp(&b.y).then_with(|| a.x.total_cmp(&b.x)));
    points.dedup();
    // Priority anchors, bin corners, and vertex contacts can all describe
    // the same move. Keep their first occurrence so duplicate probes cannot
    // crowd distinct placements out of a bounded beam. Keep one extra move
    // for truncation reporting, and treat signed zeros as identical.
    let mut seen = HashSet::new();
    let key = |v: f64| if v == 0.0 { 0 } else { v.to_bits() };
    let translations = priority
        .into_iter()
        .filter(in_bounds)
        .chain(points)
        .filter(|p| seen.insert((key(p.x), key(p.y))))
        .take(options.max_candidates_per_item + 1)
        .collect();
    (translations, omitted)
}

fn compare_candidates(
    first: &Candidate,
    second: &Candidate,
    state: &State,
    problem: &IrregularProblem,
    objective: IrregularObjective,
) -> Ordering {
    let first_new = first.target == state.layouts.len();
    let second_new = second.target == state.layouts.len();
    let cost = |candidate: &Candidate, fresh: bool| {
        if fresh { problem.bins[candidate.source].cost } else { 0.0 }
    };
    let bounds_first = actual_bounds(&first.geometry);
    let bounds_second = actual_bounds(&second.geometry);
    let position = match objective {
        IrregularObjective::OpenDimensionX => bounds_first
            .max()
            .x
            .total_cmp(&bounds_second.max().x)
            .then_with(|| bounds_first.max().y.total_cmp(&bounds_second.max().y)),
        IrregularObjective::OpenDimensionY => bounds_first
            .max()
            .y
            .total_cmp(&bounds_second.max().y)
            .then_with(|| bounds_first.max().x.total_cmp(&bounds_second.max().x)),
        _ => bounds_first
            .min()
            .y
            .total_cmp(&bounds_second.min().y)
            .then_with(|| bounds_first.min().x.total_cmp(&bounds_second.min().x)),
    };
    let material = match objective {
        IrregularObjective::TotalCost | IrregularObjective::Knapsack => {
            let first_cost = cost(first, first_new) / first.capacity.max(1.0);
            let second_cost = cost(second, second_new) / second.capacity.max(1.0);
            first_cost.total_cmp(&second_cost).then_with(|| first_new.cmp(&second_new))
        }
        _ => first_new
            .cmp(&second_new)
            .then_with(|| second.capacity.total_cmp(&first.capacity))
            .then_with(|| cost(first, first_new).total_cmp(&cost(second, second_new))),
    };
    material
        .then(position)
        .then_with(|| first.source.cmp(&second.source))
        .then_with(|| {
            first.placement.rotation_degrees.total_cmp(&second.placement.rotation_degrees)
        })
        .then_with(|| first.placement.mirrored.cmp(&second.placement.mirrored))
}

struct Work {
    spent: usize,
    limit: usize,
    omitted: bool,
}

fn candidates(
    problem: &IrregularProblem,
    prepared: &PreparedProblem,
    options: &IrregularOptions,
    state: &State,
    demand: usize,
    work: &mut Work,
    per_call: usize,
) -> Vec<Candidate> {
    let mut retained = Vec::new();
    let mut call_probes = 0usize;
    for target in 0..state.layouts.len() + problem.bins.len() {
        let existing = state.layouts.get(target);
        let source = match existing {
            Some(bin) => bin.source,
            None => target - state.layouts.len(),
        };
        if existing.is_none()
            && (problem.bins[source].quantity.is_some_and(|cap| state.usage[source] >= cap)
                || (open_objective(options.objective) && !state.layouts.is_empty()))
        {
            continue;
        }
        let bin = &prepared.bins[source];
        let placed = existing.map_or(&[][..], |bin| bin.placements.as_slice());
        let boundary_spacing = options.bin_spacing.max(problem.bins[source].spacing);
        if work.spent == work.limit || call_probes == per_call {
            work.omitted = true;
            return retained;
        }
        let mut contacts = Vec::with_capacity(
            bin.anchors.len() + bin.defect_anchors.iter().map(|(v, _)| v.len()).sum::<usize>(),
        );
        let mut base_omitted = bin.anchors_sampled;
        contacts.extend(bin.anchors.iter().map(|&p| (p, boundary_spacing)));
        for other in placed {
            if let Some(cached) = &other.anchors {
                base_omitted |= cached.1;
                contacts.extend(cached.0.iter().map(|&p| (p, options.item_spacing)));
            } else {
                let (vertices, sampled) = anchor_vertices(&other.geometry);
                base_omitted |= sampled;
                contacts.extend(vertices.into_iter().map(|p| (p, options.item_spacing)));
            }
        }
        for (vertices, sampled) in &bin.defect_anchors {
            base_omitted |= *sampled;
            contacts.extend(vertices.iter().map(|&p| (p, options.defect_spacing)));
        }
        let capacity = (bin.geometry.material_area / prepared.demands[demand].material_area)
            .floor()
            .min(problem.demands[demand].quantity as f64)
            .max(1.0);
        for oriented in &prepared.orientations[demand] {
            if work.spent == work.limit || call_probes == per_call {
                work.omitted = true;
                return retained;
            }
            let (translations, omitted) =
                anchors(bin, placed, &contacts, base_omitted, oriented, options, boundary_spacing);
            work.omitted |= omitted || translations.len() > options.max_candidates_per_item;
            for translation in translations.into_iter().take(options.max_candidates_per_item) {
                if work.spent == work.limit || call_probes == per_call {
                    work.omitted = true;
                    return retained;
                }
                work.spent += 1;
                call_probes += 1;
                let geometry =
                    transform(&oriented.geometry, 0.0, false, translation.x, translation.y);
                let candidate = Candidate {
                    target: if existing.is_none() { state.layouts.len() } else { target },
                    source,
                    capacity,
                    geometry,
                    placement: IrregularPlacement {
                        demand_index: demand,
                        x: translation.x,
                        y: translation.y,
                        rotation_degrees: oriented.angle,
                        mirrored: oriented.mirrored,
                    },
                };
                let before_or_equal = |other: &Candidate| {
                    !compare_candidates(other, &candidate, state, problem, options.objective)
                        .is_gt()
                };
                // Equal scores follow earlier probes. Appending to a full beam
                // can only set the omission flag, and only for a feasible move.
                if work.omitted
                    && retained.len() == options.beam_width
                    && retained.last().is_some_and(before_or_equal)
                {
                    continue;
                }
                if !feasible(&candidate.geometry, bin, placed, options, boundary_spacing) {
                    continue;
                }
                let insertion = retained.partition_point(before_or_equal);
                retained.insert(insertion, candidate);
                if retained.len() > options.beam_width {
                    retained.truncate(options.beam_width);
                    work.omitted = true;
                }
            }
        }
    }
    retained
}

fn place(state: &mut State, candidate: Candidate) {
    if candidate.target == state.layouts.len() {
        state.usage[candidate.source] += 1;
        state.layouts.push(OpenBin { source: candidate.source, placements: Vec::new() });
    }
    state.counts[candidate.placement.demand_index] += 1;
    state.layouts[candidate.target].placements.push(Placed {
        placement: candidate.placement,
        anchors: Some(Rc::new(anchor_vertices(&candidate.geometry))),
        geometry: Rc::new(candidate.geometry),
    });
}

fn finish(
    problem: &IrregularProblem,
    prepared: &PreparedProblem,
    options: IrregularOptions,
    state: State,
    work: Work,
    construction_probes: usize,
) -> IrregularSolution {
    let cost = state.cost(problem);
    let profit = state.profit(problem);
    let unplaced_quantities: Vec<_> =
        problem.demands.iter().zip(&state.counts).map(|(d, &count)| d.quantity - count).collect();
    let layouts = state
        .layouts
        .into_iter()
        .map(|bin| {
            let origin = prepared.bins[bin.source].geometry.original_min;
            let used_width = bin
                .placements
                .iter()
                .map(|p| actual_bounds(&p.geometry).max().x - origin.x)
                .fold(0.0f64, f64::max);
            let used_height = bin
                .placements
                .iter()
                .map(|p| actual_bounds(&p.geometry).max().y - origin.y)
                .fold(0.0f64, f64::max);
            IrregularLayout {
                bin_index: bin.source,
                used_area: bin
                    .placements
                    .iter()
                    .map(|p| prepared.demands[p.placement.demand_index].material_area)
                    .sum(),
                used_width,
                used_height,
                placements: bin.placements.into_iter().map(|p| p.placement).collect(),
            }
        })
        .collect();
    IrregularSolution {
        algorithm: ALGORITHM.into(),
        options,
        layouts,
        feasible: unplaced_quantities.iter().all(|&count| count == 0),
        unplaced_quantities,
        total_cost: cost,
        total_profit: profit,
        explored_states: work.spent,
        construction_probes,
        search_truncated: work.omitted || prepared.angular_sampling,
    }
}

pub(super) fn solve(
    problem: IrregularProblem,
    options: IrregularOptions,
    try_strip: bool,
) -> Result<IrregularSolution> {
    let prepared = prepare(&problem, &options)?;
    if try_strip && let Some(result) = strip::solve(&problem, &prepared, &options) {
        return Ok(result);
    }
    let mut rows: Vec<_> = (0..problem.demands.len()).collect();
    rows.sort_by(|&first, &second| {
        let area = prepared.demands[second]
            .material_area
            .total_cmp(&prepared.demands[first].material_area);
        if options.objective == IrregularObjective::Knapsack {
            let a = problem.demands[first].profit / prepared.demands[first].material_area;
            let b = problem.demands[second].profit / prepared.demands[second].material_area;
            b.total_cmp(&a).then(area).then_with(|| first.cmp(&second))
        } else {
            area.then_with(|| first.cmp(&second))
        }
    });
    if prepared.total_quantity > CONTACT_LIMIT {
        return production::solve(&problem, &prepared, options, &rows);
    }
    let order: Vec<_> = rows
        .into_iter()
        .filter(|&row| {
            options.objective != IrregularObjective::Knapsack || problem.demands[row].profit > 0.0
        })
        .flat_map(|row| std::iter::repeat_n(row, problem.demands[row].quantity))
        .collect();
    let mut construction = Work { spent: 0, limit: MAX_CONSTRUCTION_PROBES, omitted: false };
    let mut best = State::new(&problem);
    for &demand in &order {
        let mut moves = candidates(
            &problem,
            &prepared,
            &options,
            &best,
            demand,
            &mut construction,
            MAX_CONSTRUCTION_PROBES,
        );
        if !moves.is_empty() {
            place(&mut best, moves.swap_remove(0));
        }
    }
    let mut work = Work {
        spent: 0,
        limit: options.max_states,
        omitted: construction.omitted || options.max_states == 0,
    };
    let mut beam = vec![State::new(&problem)];
    for (depth, &demand) in order.iter().enumerate() {
        if work.spent == work.limit {
            work.omitted = true;
            break;
        }
        let mut next = Vec::new();
        let allowance = ((work.limit - work.spent)
            / beam.len().saturating_mul(order.len() - depth).max(1))
        .max(1);
        for state in &beam {
            let moves =
                candidates(&problem, &prepared, &options, state, demand, &mut work, allowance);
            for movement in moves {
                let mut child = state.clone();
                place(&mut child, movement);
                if depth + 1 == order.len() {
                    if compare_states(&child, &best, &problem, &prepared, options.objective).is_lt()
                    {
                        best = child;
                    }
                } else {
                    next.push(child);
                }
            }
            // Every skipped copy remains visible in final source accounting.
            let skipped = state.clone();
            if depth + 1 == order.len() {
                if compare_states(&skipped, &best, &problem, &prepared, options.objective).is_lt() {
                    best = skipped;
                }
            } else {
                next.push(skipped);
            }
        }
        if depth + 1 == order.len() {
            break;
        }
        next.sort_by(|a, b| compare_states(a, b, &problem, &prepared, options.objective));
        if next.len() > options.beam_width {
            next.truncate(options.beam_width);
            work.omitted = true;
        }
        beam = next;
    }
    let result = finish(&problem, &prepared, options, best, work, construction.spent);
    validate_prepared(&problem, &prepared, &result)?;
    Ok(result)
}

fn invalid(reason: &str) -> BinPackingError {
    BinPackingError::InvalidSolution { reason: reason.into() }
}

pub(super) fn validate(problem: &IrregularProblem, solution: &IrregularSolution) -> Result<()> {
    let prepared = prepare_geometry(problem, &solution.options)?;
    validate_prepared(problem, &prepared, solution)
}

fn validate_prepared(
    problem: &IrregularProblem,
    prepared: &PreparedGeometry,
    solution: &IrregularSolution,
) -> Result<()> {
    let strip = solution.algorithm == STRIP_ALGORITHM;
    if strip
        && (!strip::eligible_geometry(problem, prepared, &solution.options)
            || !solution.feasible
            || !solution.search_truncated
            || !(prepared.total_quantity..=profile::MAX_FRONTS).contains(&solution.explored_states)
            || solution.construction_probes != 0)
    {
        return Err(invalid("invalid strip result metadata"));
    }
    let production = prepared.total_quantity > CONTACT_LIMIT;
    if (production
        && (solution.algorithm != production::ALGORITHM
            || !solution.search_truncated
            || (!open_objective(solution.options.objective) && solution.explored_states != 0)))
        || (!production && !strip && solution.algorithm != ALGORITHM)
        || solution.unplaced_quantities.len() != problem.demands.len()
        || solution.layouts.len() > prepared.total_quantity
        || solution.explored_states > solution.options.max_states
        || solution.construction_probes > production::probe_limit(prepared.total_quantity)
    {
        return Err(invalid("invalid irregular result metadata or work counts"));
    }
    if open_objective(solution.options.objective) && solution.layouts.len() > 1 {
        return Err(invalid("open-dimension output must use at most one bin"));
    }
    let mut state = State::new(problem);
    for (index, layout) in solution.layouts.iter().enumerate() {
        let bin =
            prepared.bins.get(layout.bin_index).ok_or_else(|| invalid("unknown bin index"))?;
        if layout.placements.is_empty()
            || layout.placements.len() > prepared.total_quantity.min(MAX_SHEET_PARTS)
        {
            return Err(invalid("empty or excessive placements"));
        }
        state.usage[layout.bin_index] += 1;
        if problem.bins[layout.bin_index]
            .quantity
            .is_some_and(|limit| state.usage[layout.bin_index] > limit)
        {
            return Err(invalid("bin inventory exceeded"));
        }
        // An identical consecutive sheet has already passed every geometric
        // and metric check. Inventory and copy counts still apply per sheet.
        let repeated = index > 0 && solution.layouts[index - 1] == *layout;
        let mut placed = production::Index::default();
        let mut area = 0.0;
        let mut width = 0.0f64;
        let mut height = 0.0f64;
        let origin = bin.geometry.original_min;
        for placement in &layout.placements {
            let source = problem
                .demands
                .get(placement.demand_index)
                .ok_or_else(|| invalid("unknown demand index"))?;
            state.counts[placement.demand_index] += 1;
            if state.counts[placement.demand_index] > source.quantity {
                return Err(invalid("source demand was placed too many times"));
            }
            if repeated {
                continue;
            }
            if !placement.x.is_finite()
                || !placement.y.is_finite()
                || placement.x.abs() > 4_000_000.0
                || placement.y.abs() > 4_000_000.0
                || !placement.rotation_degrees.is_finite()
                || !source
                    .allowed_rotations
                    .iter()
                    .any(|range| (range.start..=range.end).contains(&placement.rotation_degrees))
                || (placement.mirrored && !source.can_mirror)
            {
                return Err(invalid("illegal source translation, rotation or reflection"));
            }
            let geometry = transform(
                &prepared.demands[placement.demand_index],
                placement.rotation_degrees,
                placement.mirrored,
                placement.x,
                placement.y,
            );
            if !placed.fits(
                &geometry,
                bin,
                &solution.options,
                solution.options.bin_spacing.max(problem.bins[layout.bin_index].spacing),
            ) {
                return Err(invalid(
                    "placement violates containment, material non-overlap or spacing",
                ));
            }
            let bounds = actual_bounds(&geometry);
            width = width.max(bounds.max().x - origin.x);
            height = height.max(bounds.max().y - origin.y);
            area += prepared.demands[placement.demand_index].material_area;
            placed.insert(geometry);
        }
        if !repeated
            && (layout.used_area != area
                || layout.used_width != width
                || layout.used_height != height)
        {
            return Err(invalid("layout area or extents disagree with source transforms"));
        }
    }
    for ((&placed, &unplaced), demand) in
        state.counts.iter().zip(&solution.unplaced_quantities).zip(&problem.demands)
    {
        if placed.checked_add(unplaced) != Some(demand.quantity) {
            return Err(invalid("placed and unplaced quantities do not conserve source demand"));
        }
    }
    if solution.total_cost != state.cost(problem)
        || solution.total_profit != state.profit(problem)
        || solution.feasible != solution.unplaced_quantities.iter().all(|&quantity| quantity == 0)
    {
        return Err(invalid("incorrect irregular totals or feasibility flag"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::{Contour2D, Polygon2D, Shape2D};
    use super::*;

    #[test]
    fn strip_grids_preserve_power_of_two_scales_and_reject_unusable_steps() {
        assert_eq!(strip_tick(256., 16), Some(1. / 256.));
        assert_eq!(strip_tick(256., 18), Some(1. / 1024.));
        assert_eq!(strip_tick(256.1, 18), Some(1. / 512.));
        for span in [0., f64::from_bits(1), f64::INFINITY] {
            assert_eq!(strip_tick(span, 16), None);
        }
    }

    #[test]
    fn aggregate_vertex_budget_counts_closed_rings_including_holes() {
        let square = |lo, hi| Contour2D::Polygon {
            vertices: [(lo, lo), (hi, lo), (hi, hi), (lo, hi)]
                .map(|(x, y)| Point2D { x, y })
                .into(),
        };
        let frame = Shape2D {
            components: vec![Polygon2D { exterior: square(0., 4.), holes: vec![square(1., 3.)] }],
        };
        let prepared = prepare_shape(&frame, &IrregularOptions::default(), Role::Item)
            .expect("frame with one cutout");
        let mut total = MAX_TOTAL_VERTICES - 10;
        charge_vertices(&mut total, &prepared).expect("both closing vertices fit");
        assert_eq!(total, MAX_TOTAL_VERTICES);
        assert!(matches!(
            charge_vertices(&mut total, &prepared),
            Err(BinPackingError::InvalidConstraint { field, .. }) if field == "geometry"
        ));
    }

    #[test]
    fn contact_proposals_obey_the_same_translation_limits_as_readback() {
        let limit = 4_000_000_f64;
        let corner = Point2D { x: -limit, y: limit };
        let mut anchors = vec![];
        for point in [
            Point2D { x: f64::NAN, y: 0. },
            Point2D { x: 0., y: f64::INFINITY },
            Point2D { x: -limit.next_up(), y: 0. },
            Point2D { x: 0., y: limit.next_up() },
            corner,
        ] {
            push_anchor(&mut anchors, point);
        }
        assert_eq!(anchors, [corner]);
    }

    #[test]
    fn wall_margins_nudges_and_alignment_preserve_exact_clearance() {
        assert_eq!(margin_lower(0.0, 0.0), 0.0);
        assert_eq!(margin_lower(0.0, 1.0), 1.0);
        let lo = margin_lower(0.1, 0.7);
        assert!(super::super::geometry::clears(lo, 0.1, 0.7));
        assert_eq!(lo, 0.8);

        assert_eq!(margin_upper(1.0, 0.0), 1.0);
        assert_eq!(margin_upper(2.0, 1.0), 1.0);
        let hi = margin_upper(1.0, 0.7);
        assert!(super::super::geometry::clears(1.0, hi, 0.7));
        assert_eq!(hi, 0.3);

        let tiny = f64::EPSILON / 4.0;
        let t_lo = nudge_lower(tiny, 1.0);
        assert!(1.0 + t_lo >= tiny);
        assert_eq!(nudge_lower(1.0, 0.0), 1.0);

        let t_hi = nudge_upper(-tiny, -1.0);
        assert!(-1.0 + t_hi <= -tiny);
        assert_eq!(nudge_upper(1.0, 0.0), 1.0);

        assert_eq!(align_in_walls(1.0, 0.0, 1.0, 0.0, 5.0), 1.0);
        assert_eq!(align_in_walls(4.5, 0.0, 1.0, 0.0, 5.0), 4.5);
        assert_eq!(align_in_walls(4.0 + 1e-12, 0.0, 1.0, 0.0, 5.0), 4.0);
        assert_eq!(align_in_walls(0.0, 0.0, 1.0 + 1e-12, 0.0, 1.0), 0.0);
    }

    #[test]
    fn prepare_orientations_enforces_oriented_vertex_cap() {
        use crate::irregular::RotationRange2D;
        use crate::irregular::tests::{bin, fixed_demand, rectangle};

        let ring = Contour2D::Polygon {
            vertices: (0..2048)
                .map(|i| {
                    let (sin, cos) = (std::f64::consts::TAU * f64::from(i) / 2048.0).sin_cos();
                    Point2D { x: cos, y: sin }
                })
                .collect(),
        };
        let shape = Shape2D { components: vec![Polygon2D { exterior: ring, holes: Vec::new() }] };
        let options = IrregularOptions { max_orientations: 128, ..Default::default() };
        let mut prepared_shape = prepare_shape(&shape, &options, Role::Item).expect("2048-gon");
        let poly = prepared_shape.geometry.0[0].clone();
        prepared_shape.geometry.0.resize(16, poly);

        let mut demand = fixed_demand(rectangle(1.0, 1.0), 1);
        demand.can_mirror = true;
        demand.allowed_rotations =
            (0..64).map(|i| RotationRange2D { start: f64::from(i), end: f64::from(i) }).collect();
        let problem =
            IrregularProblem { bins: vec![bin(rectangle(10.0, 10.0))], demands: vec![demand] };
        let geometry = PreparedGeometry {
            bins: Vec::new(),
            demands: vec![prepared_shape],
            total_quantity: 1,
            angular_sampling: false,
        };
        assert!(matches!(
            prepare_orientations(&problem, &options, &geometry),
            Err(BinPackingError::InvalidConstraint { field, reason })
                if field == "geometry" && reason == "oriented demands exceed 2097152 vertices"
        ));
    }

    #[test]
    fn candidates_respects_entry_budgets_and_uncached_placed_anchors() {
        use crate::irregular::tests::{bin, fixed_demand, rectangle};

        let problem = IrregularProblem {
            bins: vec![bin(rectangle(4.0, 4.0))],
            demands: vec![fixed_demand(rectangle(1.0, 1.0), 2)],
        };
        let options = IrregularOptions::default();
        let prepared = prepare(&problem, &options).expect("prepared");
        let empty = State::new(&problem);

        let mut exhausted = Work { spent: 1, limit: 1, omitted: false };
        assert!(
            candidates(&problem, &prepared, &options, &empty, 0, &mut exhausted, 10).is_empty()
        );
        assert!(exhausted.omitted);

        let mut capped = Work { spent: 0, limit: 10, omitted: false };
        assert!(candidates(&problem, &prepared, &options, &empty, 0, &mut capped, 0).is_empty());
        assert!(capped.omitted);

        let mut state = State::new(&problem);
        state.usage[0] = 1;
        state.counts[0] = 1;
        let first_geom = transform(&prepared.orientations[0][0].geometry, 0.0, false, 0.0, 0.0);
        state.layouts.push(OpenBin {
            source: 0,
            placements: vec![Placed {
                placement: IrregularPlacement {
                    demand_index: 0,
                    x: 0.0,
                    y: 0.0,
                    rotation_degrees: 0.0,
                    mirrored: false,
                },
                geometry: Rc::new(first_geom),
                anchors: None,
            }],
        });
        let mut work = Work { spent: 0, limit: 100, omitted: false };
        let found = candidates(&problem, &prepared, &options, &state, 0, &mut work, 100);
        assert!(!found.is_empty());
    }

    #[test]
    fn narrow_beams_match_full_ranking_and_probe_counts_including_ties() {
        use crate::irregular::tests::{bin, fixed_demand, rectangle};

        let mut stock = bin(rectangle(4., 4.));
        stock.quantity = Some(2);
        let problem = IrregularProblem {
            bins: vec![stock],
            demands: vec![fixed_demand(rectangle(1., 1.), 3)],
        };
        for objective in [
            IrregularObjective::BinCount,
            IrregularObjective::TotalCost,
            IrregularObjective::Knapsack,
            IrregularObjective::Feasibility,
            IrregularObjective::OpenDimensionX,
            IrregularObjective::OpenDimensionY,
            IrregularObjective::OpenDimensionXY,
        ] {
            let options = IrregularOptions { objective, ..IrregularOptions::default() };
            let prepared = prepare(&problem, &options).expect("prepared");
            let mut state = State::new(&problem);
            let mut setup = Work { spent: 0, limit: 100, omitted: false };
            let mut first = candidates(&problem, &prepared, &options, &state, 0, &mut setup, 100);
            place(&mut state, first.swap_remove(0));
            if !open_objective(objective) {
                // Two identical copies produce equal scores with different targets.
                state.layouts.push(state.layouts[0].clone());
                state.usage[0] += 1;
                state.counts[0] += 1;
            }
            let run = |beam_width, per_call, omitted| {
                let options = IrregularOptions { beam_width, ..options.clone() };
                let mut work = Work { spent: 0, limit: 100, omitted };
                let moves =
                    candidates(&problem, &prepared, &options, &state, 0, &mut work, per_call)
                        .into_iter()
                        .map(|c| (c.target, c.source, c.placement))
                        .collect::<Vec<_>>();
                (moves, work)
            };
            for budget in [1, 5, 100] {
                let (all, full) = run(32, budget, false);
                assert!(all.len() < 32);
                if budget == 100 {
                    assert!(!full.omitted);
                    assert!(all.len() > 2);
                    if !open_objective(objective) {
                        assert_eq!((all[0].0, all[1].0), (0, 1));
                        assert_eq!(all[0].2, all[1].2);
                    }
                }
                for width in [1, 2] {
                    for omitted in [false, true] {
                        let (moves, work) = run(width, budget, omitted);
                        assert_eq!(moves, all[..width.min(all.len())]);
                        assert_eq!(work.spent, full.spent);
                        assert_eq!(work.omitted, omitted || full.omitted || all.len() > width);
                    }
                }
            }
        }
    }

    #[test]
    fn infeasible_lower_ranked_probes_do_not_mark_a_full_beam_truncated() {
        use crate::irregular::tests::{bin, fixed_demand, rectangle};

        let mut stock = bin(rectangle(2., 1.));
        stock.quantity = Some(1);
        let problem = IrregularProblem {
            bins: vec![stock],
            demands: vec![fixed_demand(rectangle(1., 1.), 2)],
        };
        let mut options = IrregularOptions::default();
        let prepared = prepare(&problem, &options).expect("prepared");
        let mut state = State::new(&problem);
        let mut setup = Work { spent: 0, limit: 100, omitted: false };
        let right = candidates(&problem, &prepared, &options, &state, 0, &mut setup, 100)
            .into_iter()
            .find(|c| c.placement.x == 1.)
            .expect("right half");
        place(&mut state, right);

        options.beam_width = 1;
        let mut work = Work { spent: 0, limit: 100, omitted: false };
        let moves = candidates(&problem, &prepared, &options, &state, 0, &mut work, 100);
        assert_eq!(moves.len(), 1);
        assert_eq!(moves[0].placement.x, 0.);
        assert!(work.spent > 1);
        assert!(!work.omitted);
    }

    #[test]
    fn all_zero_profit_knapsack_returns_empty_valid_solution() {
        use crate::irregular::tests::{bin, fixed_demand, rectangle};

        let mut free = fixed_demand(rectangle(1.0, 1.0), 2);
        free.profit = 0.0;
        let problem =
            IrregularProblem { bins: vec![bin(rectangle(4.0, 4.0))], demands: vec![free] };
        let options =
            IrregularOptions { objective: IrregularObjective::Knapsack, ..Default::default() };
        let result = solve(problem, options, false).expect("zero-profit knapsack");
        assert!(result.layouts.is_empty());
        assert_eq!(result.total_profit, 0.0);
        assert_eq!(result.unplaced_quantities, [2]);
    }
}
