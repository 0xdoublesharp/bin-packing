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
                    if let Some(bounds) = hole.bounding_rect() {
                        self.pockets.push(self.axes(bounds.min().x + gap, bounds.min().y + gap));
                    }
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
                let tx = x - b.min().x;
                let ty = y - b.min().y;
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
    }
    best.construction_probes = probes;
    best.explored_states = work.spent;
    validate_prepared(problem, prepared, &best)?;
    Ok(best)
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
            sheet.offer(lo.x + margin, lo.y + margin);
            if !super::super::geometry::is_rectangle(&bin.geometry) {
                for p in anchor_vertices(&bin.geometry).0 {
                    sheet.offer(p.x + margin, p.y + margin);
                }
                let center = rectangle_center(bin.geometry.bounds);
                sheet.offer(center.x, center.y);
            }
            for defect in &bin.defects {
                sheet.contacts(defect, options.defect_spacing);
                let hi = defect.bounds.max();
                sheet.offer(hi.x + options.defect_spacing, lo.y + margin);
                sheet.offer(lo.x + margin, hi.y + options.defect_spacing);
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
