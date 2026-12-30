//! Sweep one bin by transverse sections. Keep a box active until its
//! footprint can be replaced; every extra layer consumes unused volume.
//! A miss leaves the rest of Auto and its lower bound unchanged.
//!
//! Coordinates below use x for the sweep direction. Bits in `left`
//! index individual copies, while bits in `active` index the path of
//! placed boxes. Active footprints are disjoint in yz. Released boxes
//! all end at or before x (Optimality.section_step).
use super::common::{build_solution, placement_feasible, volume_u64};
use super::{Placement3D, Rotation3D, SolverMetrics3D, ThreeDProblem, ThreeDSolution};
use crate::axis::{bits, deficit};
use std::cmp::Reverse;

// Area fits u32; even 32 maximum box volumes fit u64.
const _: () = assert!(super::MAX_DIMENSION_3D <= 1 << 15);
const MAX_BOXES: usize = u32::BITS as usize;
const VISITS_PER_AXIS: usize = 2048;

#[derive(Clone, Copy, Eq, PartialEq)]
struct Tile {
    size: [u32; 3],
    rotation: Rotation3D,
}

#[derive(Clone, Copy)]
struct Entry {
    row: usize,
    tile: Tile,
    lo: [u32; 3],
    hi: [u32; 3],
}

struct Search {
    cap: [u32; 3],
    pieces: Vec<Vec<Tile>>,
    path: Vec<Entry>,
    previous: Vec<u32>,
    visits: usize,
    limit: usize,
}

fn reachable(mask: u128, length: u32) -> bool {
    mask & (1 << (length % 128)) != 0
}

// A short axis has exact subset sums. For a longer axis, wrap modulo
// 128: collisions can only admit extra choices (Contour.section_projection).
#[inline]
fn extend(mask: u128, length: u32, capacity: u32) -> u128 {
    if capacity < 128 { mask << length } else { mask.rotate_left(length) }
}

impl Search {
    // For each tile, look for full lines through it along both transverse
    // axes. Each other copy can contribute at most once. Eliminate only
    // unsupported orientations in this sweep (BoxRecovery.transverse_support).
    fn restrict(&mut self, all: u32) -> bool {
        let [_, h, d] = self.cap;
        for row in bits(all) {
            // All orientations fit at the origin. Keep short axes exact even on deep retries.
            let [ys, zs, areas, _] = self.projections(all ^ (1 << row), u32::MAX, self.cap);
            self.pieces[row].retain(|t| {
                reachable(ys, h - t.size[1])
                    && reachable(zs, d - t.size[2])
                    && reachable(areas, h * d - t.size[1] * t.size[2])
            });
            if self.pieces[row].is_empty() {
                return false;
            }
        }
        true
    }

    // First uncovered point in a transverse section. A covered row
    // stays covered until one of its rectangles ends.
    fn corner(&self, active: u32) -> Option<[u32; 2]> {
        let [_, h, d] = self.cap;
        let mut z = 0;
        while z < d {
            let mut y = 0;
            let mut next = d;
            while y < h {
                let old = y;
                for i in bits(active) {
                    let b = &self.path[i];
                    if b.lo[2] <= z && z < b.hi[2] && b.lo[1] <= y && y < b.hi[1] {
                        y = b.hi[1];
                        next = next.min(b.hi[2]);
                    }
                }
                if old == y {
                    return Some([y, z]);
                }
            }
            z = next;
        }
        None
    }

    // A section must fill both rays from the corner and its entire
    // uncovered area. Each shift reads the *old* mask, so a box can
    // contribute at most one orientation. Modulo 128, collisions only
    // admit extra choices (Contour.section_projection).
    #[inline]
    fn projections(&self, left: u32, width: u32, cap: [u32; 3]) -> [u128; 4] {
        let mut mask = [1u128; 4];
        for i in bits(left) {
            let old = mask;
            for t in &self.pieces[i] {
                if t.size[0] <= width {
                    mask[0] |= extend(old[0], t.size[1], cap[1]);
                    mask[1] |= extend(old[1], t.size[2], cap[2]);
                    mask[2] |= old[2].rotate_left(t.size[1] * t.size[2]);
                    mask[3] |= extend(old[3], t.size[0], cap[0]);
                }
            }
        }
        mask
    }

    fn fill(&mut self, x: u32, left: u32, active: u32, slack: u64) -> bool {
        if left == 0 {
            return true;
        }
        if self.visits >= self.limit {
            return false;
        }
        self.visits += 1;
        let Some([y, z]) = self.corner(active) else {
            return self.advance(x, left, active, slack);
        };
        let mut y_end = self.cap[1];
        let mut z_end = self.cap[2];
        let mut area = self.cap[1] * self.cap[2];
        for i in bits(active) {
            let b = &self.path[i];
            area -= b.tile.size[1] * b.tile.size[2];
            if b.lo[1] > y && b.lo[2] <= z && z < b.hi[2] {
                y_end = y_end.min(b.lo[1]);
            }
            if b.lo[2] > z && b.lo[1] <= y && y < b.hi[1] {
                z_end = z_end.min(b.lo[2]);
            }
        }
        let width = self.cap[0] - x;
        let cap = self.cap;
        let mut choices = Vec::new();
        for row in bits(left) {
            // Equal copies have identical continuations. Always take the
            // first remaining one, regardless of their source row labels.
            if self.previous[row] & left != 0 {
                continue;
            }
            let rest = left ^ (1 << row);
            let mut reach = None;
            for &tile in &self.pieces[row] {
                let [w, h, d] = tile.size;
                if w > width || y + h > y_end || z + d > z_end {
                    continue;
                }
                if bits(active).any(|i| {
                    let b = &self.path[i];
                    y < b.hi[1] && y + h > b.lo[1] && z < b.hi[2] && z + d > b.lo[2]
                }) {
                    continue;
                }
                let [ys, zs, areas, widths] =
                    *reach.get_or_insert_with(|| self.projections(rest, width, cap));
                if !reachable(ys, y_end - y - h)
                    || !reachable(zs, z_end - z - d)
                    || !reachable(areas, area - h * d)
                {
                    continue;
                }
                // Each footprint covers a disjoint set of x-rays. Count
                // the gaps behind the proposed box, in the open area,
                // and behind each active box (Contour.section_waste).
                let gap = |len| deficit(widths, len);
                let mut loss = volume_u64(gap(width - w), h, d)
                    + u64::from(area - h * d) * u64::from(gap(width));
                for i in bits(active) {
                    let b = &self.path[i];
                    let skip = x.saturating_sub(b.hi[0]) + gap(self.cap[0] - x.max(b.hi[0]));
                    loss += volume_u64(skip, b.tile.size[1], b.tile.size[2]);
                }
                if loss > slack {
                    continue;
                }
                let contacts = u8::from(y + h == y_end) + u8::from(z + d == z_end);
                choices.push((
                    Reverse((contacts, Reverse(loss), u64::from(h * d), w)),
                    Entry { row, tile, lo: [x, y, z], hi: [x + w, y + h, z + d] },
                ));
            }
        }
        choices.sort_by_key(|c| c.0);
        let next = active | (1 << self.path.len());
        for (_, entry) in choices {
            self.path.push(entry);
            if self.fill(x, left ^ (1 << entry.row), next, slack) {
                return true;
            }
            self.path.pop();
            if self.visits >= self.limit {
                break;
            }
        }
        false
    }

    // All footprints now cover the section. Choose a later plane at
    // which to replace one or more of them. A box occupying more than
    // the available depth can never start at or beyond that plane.
    fn advance(&mut self, x: u32, left: u32, active: u32, slack: u64) -> bool {
        let need = bits(left)
            .map(|i| self.pieces[i].iter().map(|t| t.size[0]).min().unwrap_or(0))
            .max()
            .unwrap_or(0);
        let last = self.cap[0] - need;
        let mut cuts = [0; MAX_BOXES];
        let mut n = 0;
        for i in bits(active) {
            let end = self.path[i].hi[0];
            if x < end && end <= last && !cuts[..n].contains(&end) {
                cuts[n] = end;
                n += 1;
            }
        }
        cuts[..n].sort_unstable();
        for &cut in &cuts[..n] {
            // Charge gaps of released boxes permanently. For retained
            // boxes we only check the minimum loss so far: the next
            // section still refers to their original physical endpoints.
            let mut eligible = 0u32;
            let mut ending = 0;
            let mut forced = 0;
            for i in bits(active) {
                let b = &self.path[i];
                if b.hi[0] > cut {
                    continue;
                }
                eligible |= 1 << i;
                if b.hi[0] == cut {
                    ending |= 1 << i;
                }
                forced += volume_u64(cut - b.hi[0], b.tile.size[1], b.tile.size[2]);
            }
            // Later cuts can only increase this lower bound.
            if forced > slack {
                break;
            }
            let [_, _, areas, _] = self.projections(left, self.cap[0] - cut, self.cap);
            // Enumerate nonempty subsets of eligible in increasing mask
            // order. Require at least one end at this cut so a subset
            // is tried only once. Failed subsets also consume visits.
            let mut free = 0u32;
            loop {
                free = free.wrapping_sub(eligible) & eligible;
                if free == 0 {
                    break;
                }
                if self.visits >= self.limit {
                    return false;
                }
                self.visits += 1;
                if free & ending == 0 {
                    continue;
                }
                let mut loss = 0;
                let mut area = 0;
                for i in bits(free) {
                    let b = &self.path[i];
                    area += b.tile.size[1] * b.tile.size[2];
                    loss += volume_u64(cut - b.hi[0], b.tile.size[1], b.tile.size[2]);
                }
                if reachable(areas, area) && self.fill(cut, left, active ^ free, slack - loss) {
                    return true;
                }
            }
        }
        false
    }
}

// Fast slicing template for multi-bin repeated kits (`target > 1`). Only
// runs rotation-aware `block_join` (skipping transverse section sweeps).
pub(super) fn repeated_template(problem: &ThreeDProblem, target: u64) -> Option<ThreeDSolution> {
    attempt(problem, true, target)
}

// Reserve section and slicing recovery for orders the ordinary portfolio
// could not certify. This cannot displace an earlier optimal incumbent.
pub(super) fn recover(
    problem: &ThreeDProblem,
    slicing: bool,
    target: u64,
) -> Option<ThreeDSolution> {
    attempt(problem, slicing, target)
}

fn attempt(problem: &ThreeDProblem, slicing: bool, target: u64) -> Option<ThreeDSolution> {
    let [bin] = problem.bins.as_slice() else { return None };
    let copies = usize::try_from(target).ok()?;
    if !(1..=super::MAX_BIN_COUNT_3D).contains(&copies)
        || bin.quantity.is_some_and(|stock| stock < copies)
    {
        return None;
    }
    let source = crate::block_join::assignments(
        &problem.demands,
        copies,
        MAX_BOXES,
        |d| d.quantity,
        |d| (d.width, d.height, d.depth, d.allowed_rotations),
    )?;
    let n = source.slots;
    let cap = [bin.width, bin.height, bin.depth];
    let capacity = volume_u64(bin.width, bin.height, bin.depth);
    let mut slack = capacity;
    let mut pieces = Vec::with_capacity(n);
    let mut rows = Vec::with_capacity(n);
    for (row, count) in source.groups(problem.demands.iter().map(|d| d.quantity)) {
        let d = &problem.demands[row];
        slack = slack.checked_sub(volume_u64(d.width, d.height, d.depth) * count as u64)?;
        let mut tiles = Vec::<Tile>::new();
        for rotation in d.allowed_rotations.iter() {
            let (w, h, z) = rotation.apply(d.width, d.height, d.depth);
            let size = [w, h, z];
            if (0..3).all(|i| size[i] <= cap[i]) && !tiles.iter().any(|t| t.size == size) {
                tiles.push(Tile { size, rotation });
            }
        }
        if tiles.is_empty() {
            return None;
        }
        rows.extend(std::iter::repeat_n(row, count));
        pieces.extend(std::iter::repeat_n(tiles, count));
    }
    let mut search = Search {
        cap,
        pieces,
        previous: Vec::new(),
        path: Vec::with_capacity(n),
        visits: 0,
        limit: 0,
    };
    // Require dense fill (at most one average part or 1/8 of the bin empty)
    // before running bottom-up or top-down slicing joins, and pass each
    // item's full permitted rotation mask so results do not depend on input
    // axis order.
    if slack > 0 && slack * n.min(8) as u64 <= capacity {
        let items = || {
            rows.iter().map(|&r| {
                let d = &problem.demands[r];
                ([d.width, d.height, d.depth], d.allowed_rotations.bits())
            })
        };
        if let Some((placements, visits)) = crate::block_join::layout(cap, items(), slack, false)
            .or_else(|| crate::block_join::layout(cap, items(), slack, true))
        {
            search.visits = visits;
            for (row, (lo, rot_bit)) in placements.into_iter().enumerate() {
                let d = &problem.demands[rows[row]];
                let rotation = Rotation3D::from_bit(rot_bit);
                let (w, h, z) = rotation.apply(d.width, d.height, d.depth);
                let size = [w, h, z];
                let hi = std::array::from_fn(|k| lo[k] + size[k]);
                search.path.push(Entry { row, tile: Tile { size, rotation }, lo, hi });
            }
            return replay(problem, &source, &rows, search, 0, true);
        }
    }
    // When the unused space could hold an average part, full transverse
    // sections are a poor model. Leave open space to the space constructors.
    if slicing || slack * n as u64 > capacity {
        return None;
    }
    let all = u32::MAX >> (MAX_BOXES - n);
    let original = search.pieces.clone();
    search.previous = (0..n)
        .map(|i| original[..i].iter().rposition(|p| *p == original[i]).map_or(0, |j| 1 << j))
        .collect();
    for axis in 0..3 {
        if axis != 0 {
            search.cap = cap;
            search.cap.rotate_left(axis);
            search.pieces.clone_from(&original);
            for t in search.pieces.iter_mut().flatten() {
                t.size.rotate_left(axis);
            }
        }
        if !search.restrict(all) {
            continue;
        }
        // Keep the full budget for small interlocking orders (n <= 12) and
        // scale smoothly with 1/n^3 so larger dense misses stay bounded.
        let per_axis = (VISITS_PER_AXIS * 1728 / (n * n * n).max(1728)).max(64);
        search.limit = search.visits + per_axis;
        if search.fill(0, all, 0, slack) {
            return replay(problem, &source, &rows, search, axis, false);
        }
    }
    None
}

// Check each original copy, its authorized orientation, and the physical
// placement independently of the search. See BoxRecovery.replay_valid.
fn replay(
    problem: &ThreeDProblem,
    source: &crate::block_join::Assignments,
    rows: &[usize],
    search: Search,
    axis: usize,
    slicing: bool,
) -> Option<ThreeDSolution> {
    let bin = &problem.bins[0];
    let mut seen = 0u32;
    if search.path.len() != source.slots {
        return None;
    }
    let mut placements = Vec::with_capacity(search.path.len());
    for entry in &search.path {
        let d = &problem.demands[*rows.get(entry.row)?];
        let rotation = entry.tile.rotation;
        if seen & (1 << entry.row) != 0 || !d.allowed_rotations.contains(rotation) {
            return None;
        }
        seen |= 1 << entry.row;
        let (width, height, depth) = rotation.apply(d.width, d.height, d.depth);
        let mut point = entry.lo;
        point.rotate_right(axis);
        let [x, y, z] = point;
        if !placement_feasible(
            x,
            y,
            z,
            width,
            height,
            depth,
            bin.width,
            bin.height,
            bin.depth,
            &placements,
        ) {
            return None;
        }
        placements.push(Placement3D {
            name: d.name.clone(),
            x,
            y,
            z,
            width,
            height,
            depth,
            rotation,
        });
    }
    let metrics = SolverMetrics3D {
        iterations: axis + 1,
        explored_states: search.visits,
        ..Default::default()
    };
    let bins = source.layouts(placements, search.path.iter().map(|entry| entry.row), |p, row| {
        p.name.clone_from(&problem.demands[row].name);
    });
    build_solution(
        if slicing { "slicing_joins" } else { "section_sweep" },
        &problem.bins,
        // Contour.replicate_layout. The divisibility and inventory
        // checks above apply to every row, including repeated labels.
        bins,
        Vec::new(),
        metrics,
        slicing,
    )
    .ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::three_d::{Bin3D, BoxDemand3D, RotationMask3D};

    fn mixed() -> ThreeDProblem {
        ThreeDProblem {
            bins: vec![Bin3D {
                name: "stock".into(),
                width: 12,
                height: 10,
                depth: 8,
                cost: 1.0,
                quantity: Some(1),
            }],
            demands: vec![
                BoxDemand3D {
                    name: "panel".into(),
                    width: 5,
                    height: 6,
                    depth: 8,
                    allowed_rotations: RotationMask3D::YXZ,
                    quantity: 2,
                },
                BoxDemand3D {
                    name: "side".into(),
                    width: 5,
                    height: 10,
                    depth: 7,
                    allowed_rotations: RotationMask3D::XYZ,
                    quantity: 1,
                },
            ],
        }
    }

    #[test]
    fn section_search_rejects_a_thin_part_longer_than_the_stock() {
        let mut p = mixed();
        p.demands[1].width = 13;
        p.demands[1].height = 1;
        assert!(recover(&p, false, 1).is_none());
    }

    #[test]
    fn replay_checks_every_slot_rotation_and_placement() {
        let mut p = mixed();
        p.demands.truncate(1);
        let source =
            crate::block_join::assignments(&p.demands, 1, MAX_BOXES, |d| d.quantity, |d| d.width)
                .expect("two panels");
        let first = Entry {
            row: 0,
            tile: Tile { size: [6, 5, 8], rotation: Rotation3D::Yxz },
            lo: [0; 3],
            hi: [6, 5, 8],
        };
        let second = Entry { row: 1, lo: [6, 0, 0], hi: [12, 5, 8], ..first };
        let check = |path| {
            let search = Search {
                cap: [12, 10, 8],
                pieces: vec![],
                path,
                previous: vec![],
                visits: 1,
                limit: 1,
            };
            replay(&p, &source, &[0, 0], search, 0, false)
        };
        assert!(check(vec![first, second]).is_some());
        assert!(check(vec![first]).is_none());
        assert!(check(vec![first, Entry { row: 0, ..second }]).is_none());
        let mut forbidden = second;
        forbidden.tile.rotation = Rotation3D::Xyz;
        assert!(check(vec![first, forbidden]).is_none());
        assert!(check(vec![first, Entry { row: 1, ..first }]).is_none());
    }

    #[test]
    fn grouped_and_split_copies_keep_rotation_and_mixed_gaps() {
        let mut p = mixed();
        let s = recover(&p, true, 1).expect("unequal faces");
        assert_eq!(s.algorithm, "slicing_joins");
        assert!(s.guillotine && !s.exact && s.unplaced.is_empty());
        assert_eq!(s.total_waste_volume, 130);
        let placements = &s.layouts[0].placements;
        assert_eq!(placements.len(), 3);
        for panel in &placements[..2] {
            assert_eq!(panel.rotation, Rotation3D::Yxz);
            assert_eq!([panel.width, panel.height, panel.depth], [6, 5, 8]);
        }
        p.demands[0].quantity = 1;
        p.demands.insert(1, p.demands[0].clone());
        let split = recover(&p, true, 1).expect("separate copies");
        assert_eq!(split.layouts, s.layouts);
        assert_eq!(split.metrics.explored_states, s.metrics.explored_states);
        p.demands.reverse();
        assert!(recover(&p, true, 1).is_some());
    }

    #[test]
    fn repeat_only_whole_orders_at_the_stock_limit() {
        let mut p = mixed();
        for d in &mut p.demands {
            d.quantity *= 2;
        }
        assert!(recover(&p, true, 2).is_none());
        p.bins[0].quantity = Some(2);
        let s = recover(&p, true, 2).expect("two identical orders");
        assert_eq!(s.layouts.len(), 2);
        assert_eq!(s.layouts[0], s.layouts[1]);
        assert_eq!(s.total_waste_volume, 260);
        p.demands[1].quantity -= 1;
        assert!(recover(&p, true, 2).is_none());
        assert!(recover(&p, true, 0).is_none());

        // Split labels across two copies exercise slot relabeling in replay.
        let mut split = mixed();
        split.bins[0].quantity = Some(2);
        let mut second_side = split.demands[1].clone();
        second_side.name = "side_b".into();
        split.demands[0].quantity = 4;
        split.demands.push(second_side);
        let relabeled = recover(&split, true, 2).expect("split-label copies");
        assert_eq!(relabeled.layouts.len(), 2);
        let names: Vec<_> = relabeled
            .layouts
            .iter()
            .flat_map(|l| l.placements.iter().map(|t| t.name.as_str()))
            .collect();
        assert!(names.contains(&"side") && names.contains(&"side_b"));
    }

    #[test]
    fn advance_stops_immediately_when_visit_budget_is_exhausted() {
        let entry = Entry {
            row: 0,
            tile: Tile { size: [4, 10, 8], rotation: Rotation3D::Xyz },
            lo: [0, 0, 0],
            hi: [4, 10, 8],
        };
        let mut search = Search {
            cap: [10, 10, 8],
            pieces: vec![
                vec![entry.tile],
                vec![Tile { size: [5, 10, 8], rotation: Rotation3D::Xyz }],
            ],
            path: vec![entry],
            previous: vec![0, 0],
            visits: 1,
            limit: 1,
        };
        assert!(!search.advance(0, 0b10, 0b01, 100));
    }

    #[test]
    fn copy_mask_uses_the_high_bit_and_declines_overflow() {
        let mut p = mixed();
        p.bins[0].width = 33;
        p.demands.truncate(1);
        let unit = &mut p.demands[0];
        unit.allowed_rotations = RotationMask3D::XYZ;
        (unit.width, unit.height, unit.depth) = (1, 10, 8);
        unit.quantity = 32;
        let s = recover(&p, true, 1).expect("full mask");
        let mut xs: Vec<_> = s.layouts[0].placements.iter().map(|t| t.x).collect();
        xs.sort_unstable();
        assert_eq!(xs, (0..32).collect::<Vec<_>>());
        p.demands[0].quantity += 1;
        assert!(recover(&p, false, 1).is_none());
    }

    #[test]
    fn residue_collisions_never_certify_an_overlap_or_ignore_stock() {
        // Every dimension and area aliases zero in the projection masks.
        let unit = 128;
        let piece = |name: &str, w, h| BoxDemand3D {
            name: name.into(),
            width: w * unit,
            height: h * unit,
            depth: 10 * unit,
            allowed_rotations: RotationMask3D::XYZ,
            quantity: 1,
        };
        let mut p = ThreeDProblem {
            bins: vec![Bin3D {
                name: "stock".into(),
                width: 10 * unit,
                height: 10 * unit,
                depth: 10 * unit,
                cost: 1.0,
                quantity: Some(1),
            }],
            demands: vec![piece("a", 6, 8), piece("b", 7, 7)],
        };
        // 97% of capacity, yet no separating axis.
        assert!(recover(&p, false, 1).is_none());
        p.demands = vec![piece("a", 6, 10), piece("b", 4, 10)];
        let s = recover(&p, false, 1).expect("exact fill");
        assert_eq!((s.bin_count, s.total_waste_volume), (1, 0));
        p.bins[0].quantity = Some(0);
        assert!(recover(&p, false, 1).is_none());
        p.bins[0].quantity = Some(1);
        p.demands[0].quantity = 2;
        assert!(recover(&p, false, 1).is_none());
        p.demands[0].quantity = 1;
        p.bins.push(Bin3D { name: "second".into(), ..p.bins[0].clone() });
        assert!(recover(&p, false, 1).is_none());
    }

    #[test]
    fn dense_box_miss_fixture_survives_restrict_and_runs_section_sweep() {
        // Mirrors `holdout::dense_box_misses()`: verify axis-0 `restrict()`
        // passes and `fill()` actually performs sweep visits.
        let boxes = [
            (52, 40, 35, false),
            (52, 35, 40, false),
            (48, 40, 35, true),
            (48, 35, 40, true),
            (55, 40, 25, false),
            (55, 25, 40, false),
            (55, 35, 25, true),
            (55, 25, 35, true),
            (54, 40, 25, false),
            (54, 25, 40, false),
            (53, 40, 25, true),
            (53, 25, 40, true),
            (49, 40, 35, false),
            (49, 35, 40, false),
            (57, 40, 25, false),
            (57, 25, 40, false),
        ];
        let cap = [100, 100, 100];
        let capacity = volume_u64(100, 100, 100);
        let mut slack = capacity;
        let mut pieces = Vec::with_capacity(boxes.len());
        for (w, h, d, all_rot) in boxes {
            slack -= volume_u64(w, h, d);
            let mask = if all_rot { RotationMask3D::ALL } else { RotationMask3D::XYZ };
            let mut tiles = Vec::new();
            for rotation in mask.iter() {
                let (rw, rh, rd) = rotation.apply(w, h, d);
                let size = [rw, rh, rd];
                if !tiles.iter().any(|t: &Tile| t.size == size) {
                    tiles.push(Tile { size, rotation });
                }
            }
            pieces.push(tiles);
        }
        assert!(slack * boxes.len() as u64 <= capacity);
        let all = (1u32 << boxes.len()) - 1;
        let mut search = Search {
            cap,
            pieces,
            previous: vec![0; boxes.len()],
            path: Vec::with_capacity(boxes.len()),
            visits: 0,
            limit: 256,
        };
        assert!(search.restrict(all), "axis-0 restrict must pass");
        assert!(!search.fill(0, all, 0, slack), "fixture should remain a sweep miss");
        assert!(search.visits > 0, "section_sweep::fill must execute visits");
    }
}
