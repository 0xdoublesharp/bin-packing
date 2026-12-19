//! Convert a rectangular, single-open-dimension problem to a transverse
//! band model. Only the original source geometry decides feasibility.

use std::rc::Rc;

use super::super::Contour2D;
use super::super::geometry::is_rectangle;
use super::insertion::{self, Piece, Position};
use super::profile::{self, MAX_BANDS, Profile};
use super::{
    IrregularObjective, IrregularOptions, IrregularPlacement, IrregularProblem, IrregularSolution,
    OpenBin, Placed, PreparedGeometry, PreparedProblem, STRIP_ALGORITHM, State, Work,
    align_in_walls, finish, transform, validate_prepared,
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

const PROFILE_LIMIT: usize = 32;

fn pairable(prepared: &PreparedProblem) -> bool {
    (2..=20).contains(&prepared.total_quantity)
        && prepared.total_quantity.is_multiple_of(2)
        && prepared
            .orientations
            .iter()
            .flatten()
            .map(|p| p.geometry.geometry.0[0].exterior().0.len())
            .sum::<usize>()
            <= 512
}

/// Geometry and problem checks shared by the search and readback validator.
pub(super) fn eligible_geometry(
    problem: &IrregularProblem,
    prepared: &PreparedGeometry,
    options: &IrregularOptions,
) -> bool {
    let stock = &problem.bins[0];
    matches!(
        options.objective,
        IrregularObjective::OpenDimensionX | IrregularObjective::OpenDimensionY
    ) && options.max_states > 0
        && (2..=super::CONTACT_LIMIT).contains(&prepared.total_quantity)
        && stock.quantity != Some(0)
        && stock.defects.is_empty()
        && is_rectangle(&prepared.bins[0].geometry)
        && problem.demands.iter().all(|p| {
            matches!(
                p.shape.components.as_slice(),
                [component] if matches!(component.exterior, Contour2D::Polygon { .. })
            )
        })
}

fn eligible(
    problem: &IrregularProblem,
    prepared: &PreparedProblem,
    options: &IrregularOptions,
) -> bool {
    eligible_geometry(problem, prepared, options)
        && (prepared.orientations.iter().map(Vec::len).sum::<usize>() <= PROFILE_LIMIT
            || pairable(prepared))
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
    let unit = super::strip_tick(widest, 16)?;
    // Skip the contact cache entirely for detailed contours and large jobs.
    let compact = insertion::eligible(
        prepared.total_quantity,
        variants.iter().map(|&(row, angle)| {
            prepared.orientations[row][angle].geometry.geometry.0[0].exterior().0.len() - 1
        }),
    );
    let pair = prepared.total_quantity <= options.max_states && pairable(prepared);
    let mut shapes = Vec::new();
    let mut pieces = Vec::new();
    for &(row, angle) in &variants {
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
        if compact || pair {
            pieces.push(Piece::new(row, &points, gap));
        }
        if let Some(profile) = Profile::new(row, angle, &points, pitch, unit, gap) {
            shapes.push(profile);
        }
    }
    let counts = problem.demands.iter().map(|p| p.quantity).collect::<Vec<_>>();
    // Keep exact fits first. A decimal contact can round just inside the
    // clearance threshold. On failure only, spread the same origins by a
    // small relative amount. No new fronts are searched, no parts are
    // scaled and every attempt must pass the original strict validator.
    let (min_x, max_x) = (bin.bounds.min().x + margin, bin.bounds.max().x - margin);
    let (min_y, max_y) = (bin.bounds.min().y + margin, bin.bounds.max().y - margin);
    let reconstruct = |steps: &[Position], spent: usize, factor: f64, inset: f64| {
        let mut state = State::new(problem);
        state.usage[0] = 1;
        let mut placements = Vec::with_capacity(steps.len());
        for step in steps {
            let (row, angle) = variants[step.variant];
            let oriented = &prepared.orientations[row][angle];
            let local = oriented.geometry.bounds.min();
            let local_max = oriented.geometry.bounds.max();
            let (w, h) = axes(oriented.geometry.bounds.width(), oriented.geometry.bounds.height());
            let offset = |at: f64, room: f64| {
                // Move each origin away from its nearest wall. Never
                // perturb a part that exactly spans the usable dimension.
                if room <= 0.0 {
                    return at;
                }
                let nudge = inset.min(room * 0.5);
                let raw = if at <= room * 0.5 { at * factor + nudge } else { at * factor - nudge };
                raw.clamp(nudge, (room - nudge).max(nudge))
            };
            let (u, v) = axes(
                start + margin + offset(step.x, length - 2. * margin - w),
                base + margin + offset(step.y, usable - h),
            );
            let x = align_in_walls(u, local.x, local_max.x, min_x, max_x);
            let y = align_in_walls(v, local.y, local_max.y, min_y, max_y);
            let placement = IrregularPlacement {
                demand_index: row,
                x,
                y,
                rotation_degrees: oriented.angle,
                mirrored: oriented.mirrored,
            };
            let geometry = Rc::new(transform(&oriented.geometry, 0., false, x, y));
            placements.push(Placed { placement, geometry, anchors: None });
            state.counts[row] += 1;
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
    let checked = |steps: &[Position], spent: usize| {
        // Subtracting an off-origin or rotated corner can move a boundary
        // contact one ulp outside the permitted stock. Try moving origins
        // inward, with original geometry and margins.
        let inset = 64. * f64::EPSILON * (start.abs() + base.abs() + length + height);
        let spread = 1. + 2f64.powi(-36);
        reconstruct(steps, spent, 1., 0.)
            .or_else(|| if gap > 0. { reconstruct(steps, spent, spread, 0.) } else { None })
            .or_else(|| reconstruct(steps, spent, 1., inset))
            .or_else(|| if gap > 0. { reconstruct(steps, spent, spread, inset) } else { None })
    };
    let score = |s: &IrregularSolution| axes(s.layouts[0].used_width, s.layouts[0].used_height);
    let mut incumbent = None;
    if pair {
        let areas: Vec<_> = prepared.demands.iter().map(|d| d.material_area).collect();
        if let Some(steps) = insertion::paired_rows(&pieces, &areas, &counts, usable, gap)
            && let Some(result) = checked(&steps, steps.len())
        {
            // A full-height tiling already reaches the material bound.
            let area: f64 = areas.iter().zip(&counts).map(|(&a, &n)| a * n as f64).sum();
            if (score(&result).0 - margin) * usable <= area {
                return Some(result);
            }
            incumbent = Some(result);
        }
    }
    if shapes.len() != variants.len()
        || prepared.orientations.iter().map(Vec::len).sum::<usize>() > PROFILE_LIMIT
    {
        return incumbent;
    }
    let Some((spent, path)) =
        profile::build(&shapes, &counts, bands, options.beam_width, options.max_states)
    else {
        return incumbent;
    };
    let seed = path
        .iter()
        .map(|s| Position { variant: s.variant, x: s.x as f64 * unit, y: s.band as f64 * pitch })
        .collect::<Vec<_>>();
    if let Some(seed) = checked(&seed, spent)
        && incumbent.as_ref().is_none_or(|old| score(&seed) < score(old))
    {
        incumbent = Some(seed);
    }
    if !compact {
        return incumbent;
    }
    let Some(candidate) = insertion::improve(
        &pieces,
        &path,
        pitch,
        usable,
        gap,
        options.max_states,
        options.max_candidates_per_item,
    )
    .and_then(|s| checked(&s, spent)) else {
        return incumbent;
    };
    match incumbent {
        Some(old) if score(&old) <= score(&candidate) => Some(old),
        _ => Some(candidate),
    }
}
