//! Convert a rectangular, single-open-dimension problem to a transverse
//! band model. Only the original source geometry decides feasibility.

use std::rc::Rc;

use super::super::Contour2D;
use super::super::geometry::is_rectangle;
use super::profile::{self, MAX_BANDS, Profile};
use super::{
    IrregularObjective, IrregularOptions, IrregularPlacement, IrregularProblem, IrregularSolution,
    OpenBin, Placed, PreparedProblem, STRIP_ALGORITHM, State, Work, finish, transform,
    validate_prepared,
};

/// Align notches as well as whole shapes. Prefer a coarse exact partition
/// when possible. Otherwise minimize the sum of upward rounding distances
/// at the vertex heights, including their clearance offsets.
fn partition(spans: &[f64], height: f64, limit: usize) -> usize {
    let loss = |n: usize| {
        let pitch = height / n as f64;
        spans.iter().map(|h| (h / pitch).ceil() * pitch - h).sum::<f64>()
    };
    (1..=limit.min(MAX_BANDS)).min_by(|&a, &b| loss(a).total_cmp(&loss(b))).unwrap_or(1)
}

/// Shared by the search and readback of the reported algorithm.
pub(super) fn eligible(
    problem: &IrregularProblem,
    prepared: &PreparedProblem,
    options: &IrregularOptions,
) -> bool {
    let stock = &problem.bins[0];
    matches!(
        options.objective,
        IrregularObjective::OpenDimensionX | IrregularObjective::OpenDimensionY
    ) && options.max_states > 0
        && prepared.total_quantity >= 2
        && stock.quantity != Some(0)
        && stock.defects.is_empty()
        && is_rectangle(&prepared.bins[0].geometry)
        && prepared.orientations.iter().map(Vec::len).sum::<usize>() <= 32
        && problem.demands.iter().all(|p| {
            matches!(
                p.shape.components.as_slice(),
                [component] if matches!(component.exterior, Contour2D::Polygon { .. })
            )
        })
}

pub(super) fn solve(
    problem: &IrregularProblem,
    prepared: &PreparedProblem,
    options: &IrregularOptions,
) -> Option<IrregularSolution> {
    if !eligible(problem, prepared, options) {
        return None;
    }
    let stock = &problem.bins[0];
    let bin = &prepared.bins[0].geometry;
    let transpose = options.objective == IrregularObjective::OpenDimensionY;
    let axes = |x, y| if transpose { (y, x) } else { (x, y) };
    let (start, base) = axes(bin.bounds.min().x, bin.bounds.min().y);
    let (length, height) = axes(bin.bounds.width(), bin.bounds.height());
    let margin = stock.spacing.max(options.bin_spacing);
    let gap = options.item_spacing;
    let usable = height - 2. * margin;
    if usable <= 0. || length <= 2. * margin {
        return None;
    }
    let mut variants = Vec::new();
    let mut spans = Vec::new();
    let mut widest = 0_f64;
    for (row, group) in prepared.orientations.iter().enumerate() {
        let before = variants.len();
        for (angle, shape) in group.iter().enumerate() {
            let b = shape.geometry.bounds;
            let (w, h) = axes(b.width(), b.height());
            if h <= usable && w <= length - 2. * margin {
                variants.push((row, angle));
                for point in shape.geometry.geometry.0[0].exterior().points() {
                    let (_, y) = axes(point.x() - b.min().x, point.y() - b.min().y);
                    spans.push(y);
                    if gap > 0.0 {
                        spans.push(y + gap);
                    }
                }
                widest = widest.max(w + gap);
            }
        }
        if before == variants.len() {
            return None;
        }
    }
    let bands = partition(&spans, usable + gap, options.max_candidates_per_item);
    let pitch = (usable + gap) / bands as f64;
    // Keep a short binary fraction so neighboring contacts in typical
    // millimetre layouts survive serialization as decimal coordinates.
    if widest <= 0.0 {
        return None;
    }
    let unit = 2f64.powi(widest.log2().ceil() as i32 - 16);
    if !(unit > 0. && unit.is_finite()) {
        return None;
    }
    let mut shapes = Vec::new();
    for (row, angle) in variants {
        let geometry = &prepared.orientations[row][angle].geometry;
        let origin = geometry.bounds.min();
        // Treat holes as filled for the search. They are preserved when
        // the original polygon is reconstructed for the independent check.
        let points = geometry.geometry.0[0]
            .exterior()
            .0
            .iter()
            .map(|p| axes(p.x - origin.x, p.y - origin.y))
            .collect::<Vec<_>>();
        let shape = Profile::new(row, angle, &points, pitch, unit, gap)?;
        shapes.push(shape);
    }
    let counts = problem.demands.iter().map(|p| p.quantity).collect::<Vec<_>>();
    let (spent, path) =
        profile::build(&shapes, &counts, bands, options.beam_width, options.max_states)?;
    // Keep exact fits first. A decimal contact can round just inside the
    // clearance threshold. On failure only, spread the same origins by a
    // small relative amount. No new fronts are searched, no parts are
    // scaled and both attempts must pass the original strict validator.
    let reconstruct = |factor: f64| {
        let mut state = State::new(problem);
        state.usage[0] = 1;
        let mut placements = Vec::with_capacity(path.len());
        for step in &path {
            let p = &shapes[step.variant];
            let oriented = &prepared.orientations[p.row][p.angle];
            let local = oriented.geometry.bounds.min();
            let (u, v) = axes(
                start + margin + (unit * step.x as f64) * factor,
                base + margin + (pitch * step.band as f64) * factor,
            );
            let (x, y) = (u - local.x, v - local.y);
            let placement = IrregularPlacement {
                demand_index: p.row,
                x,
                y,
                rotation_degrees: oriented.angle,
                mirrored: oriented.mirrored,
            };
            let geometry = Rc::new(transform(&oriented.geometry, 0., false, x, y));
            placements.push(Placed { placement, geometry });
            state.counts[p.row] += 1;
        }
        state.layouts.push(OpenBin { source: 0, placements });
        let work = Work { spent, limit: options.max_states, omitted: true };
        let mut result = finish(problem, prepared, options.clone(), state, work, 0);
        result.algorithm = STRIP_ALGORITHM.into();
        // Rounding and envelope approximations are never grounds for accepting a
        // candidate. A miss here leaves the ordinary solver's budget intact.
        validate_prepared(problem, prepared, &result).ok()?;
        Some(result)
    };
    reconstruct(1.).or_else(|| if gap > 0. { reconstruct(1. + 2f64.powi(-36)) } else { None })
}
