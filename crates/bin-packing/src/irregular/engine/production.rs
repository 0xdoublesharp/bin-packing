//! Large orders keep one sheet of geometry and one ordered set of contact
//! points. Copying a finished pattern consumes inventory without another search.
use std::collections::BTreeSet;

use rstar::{
    AABB, RTree,
    primitives::{GeomWithData, Rectangle},
};

use super::*;

pub(super) const ALGORITHM: &str = "native_irregular_frontier";

pub(super) fn probe_limit(quantity: usize) -> usize {
    if quantity <= CONTACT_LIMIT {
        MAX_CONSTRUCTION_PROBES
    } else {
        MAX_CONSTRUCTION_PROBES + 32 * quantity
    }
}

// Include both the analytic circle and the polygon used for mixed contacts.
// Round outwards near decimal tangencies. Only the narrow phase decides fits.
fn envelope(shape: &PreparedShape, gap: f64) -> AABB<[f64; 2]> {
    let a = actual_bounds(shape);
    let b = shape.bounds;
    let pad = gap + 64. * f64::EPSILON * (gap + 8_000_000.);
    AABB::from_corners(
        [a.min().x.min(b.min().x) - pad, a.min().y.min(b.min().y) - pad],
        [a.max().x.max(b.max().x) + pad, a.max().y.max(b.max().y) + pad],
    )
}

#[derive(Default)]
pub(super) struct Index(RTree<GeomWithData<Rectangle<[f64; 2]>, Box<PreparedShape>>>);

impl Index {
    pub(super) fn insert(&mut self, shape: PreparedShape) {
        self.0
            .insert(GeomWithData::new(Rectangle::from_aabb(envelope(&shape, 0.)), Box::new(shape)));
    }

    pub(super) fn fits(
        &self,
        shape: &PreparedShape,
        bin: &PreparedBin,
        options: &IrregularOptions,
        margin: f64,
    ) -> bool {
        feasible(shape, bin, &[], options, margin)
            && !self
                .0
                .locate_in_envelope_intersecting(envelope(shape, options.item_spacing))
                .any(|other| overlaps(shape, &other.data, options.item_spacing))
    }
}

// Keys always contain finite coordinates. Sort along the open axis first.
#[derive(Clone, Copy, Debug)]
struct Anchor(f64, f64);

impl Ord for Anchor {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.total_cmp(&other.0).then_with(|| self.1.total_cmp(&other.1))
    }
}
impl PartialOrd for Anchor {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl PartialEq for Anchor {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}
impl Eq for Anchor {}

#[derive(Clone, Copy)]
enum Strategy {
    Contact(usize),
    Columns,
}

struct Sheet<'a> {
    bin: &'a PreparedBin,
    options: &'a IrregularOptions,
    margin: f64,
    frontier: BTreeSet<Anchor>,
    pockets: Vec<Anchor>,
    strategy: Strategy,
    index: Index,
    layout: IrregularLayout,
}

impl Sheet<'_> {
    fn axes(&self, x: f64, y: f64) -> Anchor {
        if self.options.objective == IrregularObjective::OpenDimensionX {
            Anchor(x, y)
        } else {
            Anchor(y, x)
        }
    }

    fn offer(&mut self, x: f64, y: f64) {
        let b = self.bin.geometry.bounds;
        if x < b.max().x - self.margin && y < b.max().y - self.margin {
            self.frontier.insert(self.axes(x, y));
        }
    }

    fn contacts(&mut self, shape: &PreparedShape, gap: f64) {
        let b = shape.bounds;
        self.offer(b.max().x + gap, b.min().y);
        self.offer(b.min().x, b.max().y + gap);
        if matches!(self.strategy, Strategy::Columns) {
            return;
        }
        // Inside corners and pocket starts can admit the next part even
        // when its bounding box intersects material bounds already indexed.
        if shape.circle.is_none() && !super::super::geometry::is_rectangle(shape) {
            for polygon in &shape.geometry.0 {
                for hole in polygon.interiors() {
                    let bounds = ring_bounds(hole);
                    self.pockets.push(self.axes(bounds.min().x + gap, bounds.min().y + gap));
                }
            }
            for p in shape
                .geometry
                .0
                .iter()
                .flat_map(|polygon| polygon.exterior().coords_iter())
                .take(12)
            {
                if p.x < b.max().x && p.y < b.max().y && (p.x > b.min().x || p.y > b.min().y) {
                    self.offer(p.x + gap, p.y + gap);
                    if p.x > b.min().x && p.y > b.min().y {
                        self.offer(p.x + gap, b.min().y);
                        self.offer(b.min().x, p.y + gap);
                    }
                }
            }
        }
    }

    fn fill(&mut self, row: usize, variants: &[Oriented], quantity: usize, work: &mut Work) {
        let mut choices: Vec<_> = variants.iter().collect();
        match self.strategy {
            Strategy::Contact(turn) => choices.rotate_left(turn % variants.len()),
            Strategy::Columns => {
                // Prefer low strip length per copy in a full transverse column.
                // Ignore interior contacts in this trial to avoid fragmented rows.
                let b = self.bin.geometry.bounds;
                let gap = self.options.item_spacing;
                let across = self.axes(b.width(), b.height()).1 - 2. * self.margin;
                let pitch = |v: &Oriented| {
                    let b = v.geometry.bounds;
                    let Anchor(length, height) = self.axes(b.width(), b.height());
                    let copies = ((across + gap) / (height + gap)).floor();
                    if copies < 1. { f64::INFINITY } else { (length + gap) / copies }
                };
                choices.sort_by(|a, b| pitch(a).total_cmp(&pitch(b)));
            }
        }
        if !super::super::geometry::is_rectangle(&self.bin.geometry) {
            let center = rectangle_center(self.bin.geometry.bounds);
            for variant in &choices {
                let b = variant.geometry.bounds;
                self.offer(center.x - b.width() * 0.5, center.y - b.height() * 0.5);
            }
        }
        let mut deferred = Vec::new();
        let mut restarted = false;
        let mut count = 0;
        let mut tried = 0;
        while count < quantity
            && self.layout.placements.len() < MAX_SHEET_PARTS
            && work.spent < work.limit
        {
            if tried == self.options.max_candidates_per_item {
                // Interior contacts from previous rows can hide the whole
                // free end of a strip. Resume at the first clear cross-section.
                if restarted || self.layout.placements.is_empty() {
                    break;
                }
                let origin = self.bin.geometry.original_min;
                let gap = self.options.item_spacing;
                let lo = self.bin.geometry.bounds.min();
                let next = if self.options.objective == IrregularObjective::OpenDimensionX {
                    self.axes(origin.x + self.layout.used_width + gap, lo.y + self.margin)
                } else {
                    self.axes(lo.x + self.margin, origin.y + self.layout.used_height + gap)
                };
                // Keep the skipped prefix available to later demand rows.
                // A successful placement allows another restart at the new edge.
                let suffix = self.frontier.split_off(&next);
                deferred.extend(std::mem::replace(&mut self.frontier, suffix));
                self.frontier.insert(next);
                restarted = true;
                tried = 0;
            }
            let Some(anchor) = self.frontier.pop_first() else { break };
            let Anchor(x, y) = self.axes(anchor.0, anchor.1);
            tried += 1;
            let mut accepted = false;
            for variant in &choices {
                if work.spent == work.limit {
                    break;
                }
                work.spent += 1;
                let b = variant.geometry.bounds;
                let tx = nudge_lower(x, b.min().x);
                let ty = nudge_lower(y, b.min().y);
                if tx.abs() > 4_000_000.
                    || ty.abs() > 4_000_000.
                    || b.max().x + tx > self.bin.geometry.bounds.max().x
                    || b.max().y + ty > self.bin.geometry.bounds.max().y
                {
                    continue;
                }
                let shape = transform(&variant.geometry, 0., false, tx, ty);
                if !self.index.fits(&shape, self.bin, self.options, self.margin) {
                    continue;
                }
                let origin = self.bin.geometry.original_min;
                let bounds = actual_bounds(&shape);
                self.layout.used_width = self.layout.used_width.max(bounds.max().x - origin.x);
                self.layout.used_height = self.layout.used_height.max(bounds.max().y - origin.y);
                self.layout.used_area += shape.material_area;
                self.layout.placements.push(IrregularPlacement {
                    demand_index: row,
                    x: tx,
                    y: ty,
                    rotation_degrees: variant.angle,
                    mirrored: variant.mirrored,
                });
                self.contacts(&shape, self.options.item_spacing);
                self.index.insert(shape);
                count += 1;
                tried = 0;
                restarted = false;
                accepted = true;
                break;
            }
            if !accepted {
                deferred.push(anchor);
            }
        }
        // Smaller or differently shaped rows may fit rejected points.
        self.frontier.extend(deferred);
        self.frontier.extend(self.pockets.drain(..));
    }
}

pub(super) fn solve(
    problem: &IrregularProblem,
    prepared: &PreparedProblem,
    options: IrregularOptions,
    rows: &[usize],
) -> Result<IrregularSolution> {
    let mut work = Work { spent: 0, limit: probe_limit(prepared.total_quantity), omitted: true };
    let mut best = build(problem, prepared, &options, rows, Strategy::Contact(0), &mut work);
    let probes = work.spent;
    // Try other legal starting orientations on strips within the caller's
    // improvement budget. A failed trial cannot displace a complete result.
    work.spent = 0;
    work.limit = options.max_states;
    if open_objective(options.objective) {
        let score = |s: &IrregularSolution| {
            let unplaced: usize = s.unplaced_quantities.iter().sum();
            let extent = s.layouts.first().map_or(0., |l| match options.objective {
                IrregularObjective::OpenDimensionX => l.used_width,
                IrregularObjective::OpenDimensionY => l.used_height,
                _ => l.used_width * l.used_height,
            });
            (unplaced, extent)
        };
        let turns = prepared.orientations.iter().map(Vec::len).max().unwrap_or(1);
        for strategy in std::iter::once(Strategy::Columns).chain((1..turns).map(Strategy::Contact))
        {
            if work.spent == work.limit {
                break;
            }
            let trial = build(problem, prepared, &options, rows, strategy, &mut work);
            if score(&trial) < score(&best) {
                best = trial;
            }
        }
        if let Some(trial) = sweep(problem, prepared, &options, rows, &mut work)
            && score(&trial) < score(&best)
        {
            best = trial;
        }
        if let Some(valid) = compact(problem, prepared, &best, &mut work)
            .filter(|trial| score(trial) < score(&best))
            .and_then(|mut trial| {
                trial.construction_probes = probes;
                checked_trial(problem, prepared, trial)
            })
        {
            return Ok(valid);
        }
    }
    best.construction_probes = probes;
    best.explored_states = work.spent;
    validate_prepared(problem, prepared, &best)?;
    Ok(best)
}

// Both strip refinements reconstruct approximate contacts. An invalid trial
// must never replace the incumbent, even when its reported length is shorter.
fn checked_trial(
    problem: &IrregularProblem,
    prepared: &PreparedProblem,
    trial: IrregularSolution,
) -> Option<IrregularSolution> {
    validate_prepared(problem, prepared, &trial).ok()?;
    Some(trial)
}

/// Refine a complete incumbent only. Convert physical translations to the
/// strip's local frame and keep a source mapping for every legal orientation.
fn compact(
    problem: &IrregularProblem,
    prepared: &PreparedProblem,
    best: &IrregularSolution,
    work: &mut Work,
) -> Option<IrregularSolution> {
    let options = &best.options;
    let stock = &prepared.bins[0];
    let count = prepared.total_quantity;
    // Each move scans all insertion slots. Keep default construction cheap
    // and cap the number of full passes even for a very large state budget.
    let moves = (work.limit - work.spent).min(work.limit / count).min(count * 14);
    if !best.feasible
        || count > insertion::MAX_RELOCATION
        || moves < count
        || options.objective == IrregularObjective::OpenDimensionXY
        || !stock.defects.is_empty()
        || !super::super::geometry::is_rectangle(&stock.geometry)
        || prepared.orientations.iter().map(Vec::len).sum::<usize>() > 32
    {
        return None;
    }
    let transpose = options.objective == IrregularObjective::OpenDimensionY;
    let axes = |x, y| if transpose { (y, x) } else { (x, y) };
    let b = stock.geometry.bounds;
    let margin = options.bin_spacing.max(problem.bins[0].spacing);
    let height = axes(b.width(), b.height()).1 - 2. * margin;
    // Stack contacts undergo independent additions and subtractions when
    // mapped back to drawing coordinates. Reserve rounding room for those
    // operations on both axes. Exact zero-gap contacts must remain possible.
    let mut gap = options.item_spacing;
    if gap > 0. {
        gap +=
            64. * f64::EPSILON * (b.min().x.abs() + b.min().y.abs() + b.width() + b.height() + gap);
    }
    let mut pieces = Vec::new();
    let mut variants = Vec::new();
    for (row, group) in prepared.orientations.iter().enumerate() {
        for v in group {
            let shape = &v.geometry;
            if shape.circle.is_some()
                || shape.geometry.0.len() != 1
                || shape.geometry.coords_count() > 64
            {
                return None;
            }
            let lo = shape.bounds.min();
            let outline = shape.geometry.0[0]
                .exterior()
                .coords_iter()
                .map(|p| axes(p.x - lo.x, p.y - lo.y))
                .collect::<Vec<_>>();
            pieces.push(insertion::Piece::new(row, &outline, gap));
            variants.push((row, v));
        }
    }
    let mut seed = Vec::with_capacity(count);
    for p in &best.layouts[0].placements {
        let variant = variants.iter().position(|&(row, v)| {
            row == p.demand_index && v.angle == p.rotation_degrees && v.mirrored == p.mirrored
        })?;
        let lo = variants[variant].1.geometry.bounds.min();
        let (x, raw_y) = axes(p.x + lo.x - b.min().x - margin, p.y + lo.y - b.min().y - margin);
        let max_y = nudge_upper(height, pieces[variant].height()).max(0.0);
        let y = if (-1e-9..0.0).contains(&raw_y) {
            0.0
        } else if raw_y > max_y && raw_y - max_y <= 1e-9 {
            max_y
        } else {
            raw_y
        };
        seed.push(insertion::Position { variant, x, y });
    }
    seed.sort_by(|a, b| a.x.total_cmp(&b.x).then_with(|| a.y.total_cmp(&b.y)));
    let improved =
        insertion::relocate(&pieces, &seed, height, gap, options.max_candidates_per_item, moves)?;
    work.spent += moves;
    let steps = improved.into_iter().map(|s| {
        let (row, oriented) = variants[s.variant];
        (row, oriented, s.x, s.y)
    });
    Some(reconstruct(problem, prepared, options, work, steps))
}

// Both front sweeps and relocations use strip-local bounding-box origins.
// Convert to physical source transforms before validation and comparison.
fn reconstruct<'a>(
    problem: &IrregularProblem,
    prepared: &PreparedProblem,
    options: &IrregularOptions,
    work: &Work,
    steps: impl IntoIterator<Item = (usize, &'a Oriented, f64, f64)>,
) -> IrregularSolution {
    let b = prepared.bins[0].geometry.bounds;
    let margin = options.bin_spacing.max(problem.bins[0].spacing);
    let mut state = State::new(problem);
    state.usage[0] = 1;
    let mut placements = Vec::with_capacity(prepared.total_quantity);
    let (min_x, max_x) = (margin_lower(b.min().x, margin), margin_upper(b.max().x, margin));
    let (min_y, max_y) = (margin_lower(b.min().y, margin), margin_upper(b.max().y, margin));
    for (row, oriented, u, v) in steps {
        let lo = oriented.geometry.bounds.min();
        let hi = oriented.geometry.bounds.max();
        let (dx, dy) =
            if options.objective == IrregularObjective::OpenDimensionY { (v, u) } else { (u, v) };
        let x = align_in_walls(min_x + dx, lo.x, hi.x, min_x, max_x);
        let y = align_in_walls(min_y + dy, lo.y, hi.y, min_y, max_y);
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
    let mut trial = finish(
        problem,
        prepared,
        options.clone(),
        state,
        Work { spent: work.spent, limit: work.limit, omitted: true },
        0,
    );
    trial.algorithm = ALGORITHM.into();
    trial
}

/// Slide the actual left and right profiles together. A step or a sloping
/// edge can meet its neighbour between the usual bounding-box anchors.
/// This is an optional improvement. The caller checks the original polygons.
fn sweep(
    problem: &IrregularProblem,
    prepared: &PreparedProblem,
    options: &IrregularOptions,
    rows: &[usize],
    work: &mut Work,
) -> Option<IrregularSolution> {
    let bin = &prepared.bins[0];
    let stock = &problem.bins[0];
    if options.objective == IrregularObjective::OpenDimensionXY
        || prepared.total_quantity > MAX_SHEET_PARTS
        || prepared.total_quantity > work.limit - work.spent
        || !bin.defects.is_empty()
        || stock.quantity == Some(0)
        || !super::super::geometry::is_rectangle(&bin.geometry)
        || prepared.orientations.iter().map(Vec::len).sum::<usize>() > 128
    {
        return None;
    }
    let transpose = options.objective == IrregularObjective::OpenDimensionY;
    let axes = |x, y| if transpose { (y, x) } else { (x, y) };
    let b = bin.geometry.bounds;
    let margin = options.bin_spacing.max(stock.spacing);
    let height = axes(b.width(), b.height()).1 - 2. * margin;
    let mut widest = 0_f64;
    let mut vertices = 0;
    // Profile construction clips each oriented edge once per covered band.
    // Fall back to the existing contact search on highly detailed outlines.
    let mut profile_edges = 0;
    for (row, group) in prepared.orientations.iter().enumerate() {
        for v in group {
            let b = v.geometry.bounds;
            widest = widest.max(axes(b.width(), b.height()).0);
        }
        let shape = &prepared.demands[row];
        if shape.circle.is_some() || shape.geometry.0.len() != 1 {
            return None;
        }
        profile_edges += shape.geometry.0[0].exterior().0.len() * group.len();
        vertices += shape.geometry.coords_count() * problem.demands[row].quantity;
    }
    if height <= 0. || vertices > MAX_TOTAL_VERTICES || profile_edges > 8192 {
        return None;
    }
    let mut front = profile::Sweep::new(
        rows.len(),
        height,
        widest,
        options.item_spacing,
        options.max_candidates_per_item,
    )?;
    let mut probes = 0;
    for (row, group) in prepared.orientations.iter().enumerate() {
        for (angle, v) in group.iter().enumerate() {
            let lo = v.geometry.bounds.min();
            let outline: Vec<_> = v.geometry.geometry.0[0]
                .exterior()
                .coords_iter()
                .map(|p| axes(p.x - lo.x, p.y - lo.y))
                .collect();
            front.add(row, angle, &outline);
        }
        let per_copy = front.probes(row);
        if per_copy == 0 {
            return None;
        }
        probes += per_copy * problem.demands[row].quantity;
        if probes > work.limit - work.spent {
            return None;
        }
    }
    let mut best = None;
    let mut shortest = f64::INFINITY;
    // Try a balanced sweep, a tight local fit, then a strong length bias.
    for penalty in [4, 0, 32] {
        if probes > work.limit - work.spent {
            break;
        }
        work.spent += probes;
        front.reset();
        let mut steps = Vec::with_capacity(prepared.total_quantity);
        for &row in rows {
            for _ in 0..problem.demands[row].quantity {
                let (angle, u, v) = front.place(row, penalty)?;
                steps.push((row, &prepared.orientations[row][angle], u, v));
            }
        }
        let trial = reconstruct(problem, prepared, options, work, steps);
        let layout = &trial.layouts[0];
        let length = axes(layout.used_width, layout.used_height).0;
        if length <= shortest
            && let Some(valid) = checked_trial(problem, prepared, trial)
        {
            shortest = length;
            best = Some(valid);
        }
    }
    best
}

fn build(
    problem: &IrregularProblem,
    prepared: &PreparedProblem,
    options: &IrregularOptions,
    rows: &[usize],
    strategy: Strategy,
    work: &mut Work,
) -> IrregularSolution {
    let mut state = State::new(problem);
    let mut layouts = Vec::new();
    let mut stocks: Vec<_> = (0..problem.bins.len()).collect();
    stocks.sort_by(|&a, &b| {
        let area = |i: usize| prepared.bins[i].geometry.material_area;
        let cost = |i: usize| problem.bins[i].cost / area(i);
        match options.objective {
            IrregularObjective::TotalCost | IrregularObjective::Knapsack => {
                cost(a).total_cmp(&cost(b)).then_with(|| area(b).total_cmp(&area(a)))
            }
            _ => area(b).total_cmp(&area(a)).then_with(|| cost(a).total_cmp(&cost(b))),
        }
    });
    let mut remaining = prepared.total_quantity;
    for source in stocks {
        let bin = &prepared.bins[source];
        let stock = &problem.bins[source];
        let limit = stock.quantity.unwrap_or(MAX_PARTS).min(if open_objective(options.objective) {
            1
        } else {
            MAX_PARTS
        });
        let margin = options.bin_spacing.max(stock.spacing);
        while state.usage[source] < limit && remaining > 0 && work.spent < work.limit {
            let mut sheet = Sheet {
                bin,
                options,
                strategy,
                margin,
                frontier: BTreeSet::new(),
                pockets: Vec::new(),
                index: Index::default(),
                layout: IrregularLayout {
                    bin_index: source,
                    placements: Vec::new(),
                    used_area: 0.,
                    used_width: 0.,
                    used_height: 0.,
                },
            };
            let lo = bin.geometry.bounds.min();
            sheet.offer(margin_lower(lo.x, margin), margin_lower(lo.y, margin));
            if !super::super::geometry::is_rectangle(&bin.geometry) {
                for &p in &bin.anchors {
                    sheet.offer(margin_lower(p.x, margin), margin_lower(p.y, margin));
                }
            }
            for defect in &bin.defects {
                sheet.contacts(defect, options.defect_spacing);
                let hi = defect.bounds.max();
                sheet.offer(margin_lower(hi.x, options.defect_spacing), margin_lower(lo.y, margin));
                sheet.offer(margin_lower(lo.x, margin), margin_lower(hi.y, options.defect_spacing));
            }
            let mut pattern = Vec::new();
            let mut copies = limit - state.usage[source];
            for &row in rows {
                let demand = &problem.demands[row];
                let needed = demand.quantity - state.counts[row];
                if needed == 0
                    || (options.objective == IrregularObjective::Knapsack && demand.profit == 0.)
                {
                    continue;
                }
                let before = sheet.layout.placements.len();
                sheet.fill(row, &prepared.orientations[row], needed, work);
                let placed = sheet.layout.placements.len() - before;
                if placed != 0 {
                    pattern.push((row, placed));
                    copies = copies.min(needed / placed);
                }
                if sheet.layout.placements.len() == MAX_SHEET_PARTS || work.spent == work.limit {
                    break;
                }
            }
            if pattern.is_empty() {
                break;
            }
            for (row, count) in pattern {
                state.counts[row] += copies * count;
                remaining -= copies * count;
            }
            state.usage[source] += copies;
            layouts.extend(std::iter::repeat_n(sheet.layout, copies));
        }
    }
    let mut result = finish(
        problem,
        prepared,
        options.clone(),
        state,
        Work { spent: 0, limit: 0, omitted: true },
        0,
    );
    result.layouts = layouts;
    result.algorithm = ALGORITHM.into();
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::irregular::tests::{bin, fixed_demand, rectangle};

    #[test]
    fn shorter_reconstructed_strip_must_still_clear_every_part() {
        let options = IrregularOptions {
            objective: IrregularObjective::OpenDimensionX,
            ..Default::default()
        };
        let problem = IrregularProblem {
            bins: vec![bin(rectangle(100., 1.))],
            demands: vec![fixed_demand(rectangle(1., 1.), 65)],
        };
        let prepared = prepare(&problem, &options).expect("strip");
        let work = Work { spent: 65, limit: options.max_states, omitted: true };
        let row = &prepared.orientations[0][0];
        for step in [1., 0.99] {
            let positions = (0..65).map(|i| (0, row, f64::from(i) * step, 0.));
            let trial = reconstruct(&problem, &prepared, &options, &work, positions);
            assert_eq!(checked_trial(&problem, &prepared, trial).is_some(), step == 1.);
        }
    }

    #[test]
    fn sweep_charges_only_whole_passes_and_skips_overheight_parts() {
        let options = IrregularOptions {
            objective: IrregularObjective::OpenDimensionX,
            max_candidates_per_item: 4,
            ..Default::default()
        };
        let mut problem = IrregularProblem {
            bins: vec![bin(rectangle(100., 4.))],
            demands: vec![fixed_demand(rectangle(1., 1.), 65)],
        };
        let prepared = prepare(&problem, &options).expect("strip");
        // Four transverse positions per copy, with three possible sweeps.
        for (limit, expected) in [(64, 0), (259, 0), (260, 260), (519, 260), (520, 520), (780, 780)]
        {
            let mut work = Work { spent: 0, limit, omitted: false };
            let trial = sweep(&problem, &prepared, &options, &[0], &mut work);
            assert_eq!(work.spent, expected);
            assert_eq!(trial.is_some(), expected != 0);
        }
        problem.demands[0].shape = rectangle(1., 5.);
        let prepared = prepare(&problem, &options).expect("tall part");
        let mut work = Work { spent: 0, limit: 1000, omitted: false };
        assert!(sweep(&problem, &prepared, &options, &[0], &mut work).is_none());
        assert_eq!(work.spent, 0);
    }

    #[test]
    fn frontier_drops_out_of_range_anchors_and_keeps_work_bounded() {
        let options = IrregularOptions { max_candidates_per_item: 1, ..Default::default() };
        let problem = IrregularProblem {
            bins: vec![bin(rectangle(100., 4.))],
            demands: vec![fixed_demand(rectangle(1., 1.), 65)],
        };
        let prepared = prepare(&problem, &options).expect("strip");
        let mut sheet = Sheet {
            bin: &prepared.bins[0],
            options: &options,
            margin: 0.,
            frontier: BTreeSet::new(),
            pockets: vec![],
            strategy: Strategy::Contact(0),
            index: Index::default(),
            layout: IrregularLayout {
                bin_index: 0,
                placements: vec![],
                used_width: 0.,
                used_height: 0.,
                used_area: 0.,
            },
        };
        for (x, y) in [(-4_000_001., 0.), (0., -4_000_001.)] {
            sheet.offer(x, y);
            let mut work = Work { spent: 0, limit: 10, omitted: false };
            sheet.fill(0, &prepared.orientations[0], 65, &mut work);
            assert_eq!(work.spent, 1);
            assert!(sheet.layout.placements.is_empty());
            sheet.frontier.clear();
        }
        sheet.offer(0., 0.);
        let mut work = Work { spent: 0, limit: 1, omitted: false };
        sheet.fill(0, &prepared.orientations[0], 65, &mut work);
        assert_eq!(sheet.layout.placements.len(), 1);
        assert_eq!(work.spent, 1);
    }

    #[test]
    fn anchor_equality_and_partial_ordering_match_total_order() {
        assert_eq!(Anchor(1.0, 2.0), Anchor(1.0, 2.0));
        assert_ne!(Anchor(1.0, 2.0), Anchor(1.0, 3.0));
        assert_eq!(Anchor(1.0, 2.0).partial_cmp(&Anchor(2.0, 1.0)), Some(Ordering::Less));
        assert_eq!(Anchor(1.0, 3.0).partial_cmp(&Anchor(1.0, 2.0)), Some(Ordering::Greater));
    }

    #[test]
    fn frontier_stops_after_failed_restart_and_mid_variant_budget_exhaustion() {
        use crate::irregular::RotationRange2D;

        let options = IrregularOptions { max_candidates_per_item: 1, ..Default::default() };
        let mut tall = fixed_demand(rectangle(1.0, 5.0), 65);
        tall.allowed_rotations.push(RotationRange2D { start: 90.0, end: 90.0 });
        let problem = IrregularProblem {
            bins: vec![bin(rectangle(100.0, 4.0))],
            demands: vec![
                fixed_demand(rectangle(1.0, 1.0), 1),
                fixed_demand(rectangle(1.0, 5.0), 65),
                tall,
            ],
        };
        let prepared = prepare(&problem, &options).expect("prepared");
        let mut sheet = Sheet {
            bin: &prepared.bins[0],
            options: &options,
            margin: 0.0,
            frontier: BTreeSet::new(),
            pockets: Vec::new(),
            strategy: Strategy::Contact(0),
            index: Index::default(),
            layout: IrregularLayout {
                bin_index: 0,
                placements: Vec::new(),
                used_width: 0.0,
                used_height: 0.0,
                used_area: 0.0,
            },
        };
        sheet.offer(0.0, 0.0);
        let mut work = Work { spent: 0, limit: 10, omitted: false };
        sheet.fill(0, &prepared.orientations[0], 1, &mut work);
        assert_eq!(sheet.layout.placements.len(), 1);

        sheet.frontier.clear();
        sheet.offer(0.0, 0.0);
        sheet.offer(10.0, 0.0);
        sheet.offer(20.0, 0.0);
        let mut work = Work { spent: 0, limit: 100, omitted: false };
        sheet.fill(1, &prepared.orientations[1], 65, &mut work);
        assert_eq!(sheet.layout.placements.len(), 1);

        sheet.frontier.clear();
        sheet.offer(0.0, 0.0);
        let mut work = Work { spent: 0, limit: 1, omitted: false };
        sheet.fill(2, &prepared.orientations[2], 65, &mut work);
        assert_eq!(work.spent, 1);
        assert_eq!(sheet.layout.placements.len(), 1);
    }

    #[test]
    fn compact_clamps_negative_wall_rounding_and_rejects_out_of_band_seed() {
        use crate::irregular::{Contour2D, Polygon2D, Shape2D};

        let shifted = Shape2D {
            components: vec![Polygon2D {
                exterior: Contour2D::Polygon {
                    vertices: [(0.0, 0.1), (200.0, 0.1), (200.0, 4.5), (0.0, 4.5)]
                        .map(|(x, y)| Point2D { x, y })
                        .into(),
                },
                holes: Vec::new(),
            }],
        };
        let options = IrregularOptions {
            objective: IrregularObjective::OpenDimensionX,
            bin_spacing: 0.2,
            max_states: 20_000,
            ..Default::default()
        };
        let problem = IrregularProblem {
            bins: vec![bin(shifted)],
            demands: vec![fixed_demand(rectangle(1.0, 1.0), 65)],
        };
        let prepared = prepare(&problem, &options).expect("shifted strip");
        let placements: Vec<_> = (0..65)
            .map(|i| IrregularPlacement {
                demand_index: 0,
                x: 0.2 + i as f64,
                y: 0.3,
                rotation_degrees: 0.0,
                mirrored: false,
            })
            .collect();
        let mut seed = IrregularSolution {
            algorithm: ALGORITHM.into(),
            options: options.clone(),
            layouts: vec![IrregularLayout {
                bin_index: 0,
                used_area: 65.0,
                used_width: 65.2,
                used_height: 1.2,
                placements,
            }],
            feasible: true,
            unplaced_quantities: vec![0],
            total_cost: 1.0,
            total_profit: 65.0,
            explored_states: 0,
            construction_probes: 0,
            search_truncated: true,
        };
        let mut work = Work { spent: 0, limit: 20_000, omitted: true };
        assert!(compact(&problem, &prepared, &seed, &mut work).is_some());

        seed.layouts[0].placements[0].y = 4.0;
        let mut work = Work { spent: 0, limit: 20_000, omitted: true };
        assert!(compact(&problem, &prepared, &seed, &mut work).is_none());
    }

    #[test]
    fn build_sorts_stocks_for_bin_count_and_stops_when_probe_budget_expires() {
        let mut expensive = bin(rectangle(10.0, 10.0));
        expensive.cost = 5.0;
        let mut cheap = bin(rectangle(10.0, 10.0));
        cheap.cost = 1.0;
        let mut small = bin(rectangle(5.0, 5.0));
        small.cost = 0.5;
        let problem = IrregularProblem {
            bins: vec![small, expensive, cheap],
            demands: vec![fixed_demand(rectangle(1.0, 1.0), 65)],
        };
        let options = IrregularOptions::default();
        let prepared = prepare(&problem, &options).expect("bin count problem");
        let mut work = Work { spent: 0, limit: 10_000, omitted: true };
        let result = build(&problem, &prepared, &options, &[0], Strategy::Contact(0), &mut work);
        assert!(result.feasible);
        assert_eq!(result.layouts.len(), 1);
        assert_eq!(result.layouts[0].bin_index, 2);

        let budget_problem = IrregularProblem {
            bins: vec![bin(rectangle(10.0, 10.0))],
            demands: vec![
                fixed_demand(rectangle(1.0, 1.0), 1),
                fixed_demand(rectangle(1.0, 1.0), 65),
            ],
        };
        let budget_prepared = prepare(&budget_problem, &options).expect("budget problem");
        let mut work = Work { spent: 0, limit: 1, omitted: true };
        let partial = build(
            &budget_problem,
            &budget_prepared,
            &options,
            &[0, 1],
            Strategy::Contact(0),
            &mut work,
        );
        assert_eq!(partial.layouts.len(), 1);
        assert_eq!(partial.unplaced_quantities, [0, 65]);
    }
}
