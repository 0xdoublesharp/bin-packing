//! Sweep one bin by transverse sections. Keep a box active until its
//! footprint can be replaced; every extra layer consumes unused volume.
//! A miss leaves the rest of Auto and its lower bound unchanged.
//!
//! Coordinates below use x for the sweep direction. Bits in `left`
//! index unplaced demands, while bits in `active` index the path of
//! placed boxes. Active footprints are disjoint in yz. Released boxes
//! all end at or before x (Optimality.section_step).
use super::common::{build_solution, placement_feasible, volume_u64};
use super::{Placement3D, Rotation3D, SolverMetrics3D, ThreeDProblem, ThreeDSolution};
use std::cmp::Reverse;

// Area fits u32; even 16 maximum box volumes fit u64.
const _: () = assert!(super::MAX_DIMENSION_3D <= 1 << 15);
const MAX_BOXES: usize = 16;
const VISITS_PER_AXIS: usize = 2048;

#[derive(Clone, Copy)]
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
    visits: usize,
    limit: usize,
}

fn bits(mut mask: u32) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let i = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(i)
    })
}

fn reachable(mask: u128, length: u32) -> bool {
    mask & (1 << (length % 128)) != 0
}

impl Search {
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
    fn projections(&self, left: u32, width: u32) -> [u128; 4] {
        let mut mask = [1u128; 4];
        for i in bits(left) {
            let old = mask;
            for t in &self.pieces[i] {
                if t.size[0] <= width {
                    mask[0] |= old[0].rotate_left(t.size[1]);
                    mask[1] |= old[1].rotate_left(t.size[2]);
                    mask[2] |= old[2].rotate_left(t.size[1] * t.size[2]);
                    mask[3] |= old[3].rotate_left(t.size[0]);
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
        let mut choices = Vec::new();
        for row in bits(left) {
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
                    *reach.get_or_insert_with(|| self.projections(rest, width));
                if !reachable(ys, y_end - y - h)
                    || !reachable(zs, z_end - z - d)
                    || !reachable(areas, area - h * d)
                {
                    continue;
                }
                // Each footprint covers a disjoint set of x-rays. Count
                // the gaps behind the proposed box, in the open area,
                // and behind each active box (Contour.section_waste).
                let gap = |len: u32| widths.rotate_left(127 - len % 128).leading_zeros();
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
                    Reverse((contacts, Reverse(loss), h * d, w)),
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
            let [_, _, areas, _] = self.projections(left, self.cap[0] - cut);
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

pub(super) fn candidate(problem: &ThreeDProblem) -> Option<ThreeDSolution> {
    let [bin] = problem.bins.as_slice() else { return None };
    let n = problem.demands.len();
    if !(2..=MAX_BOXES).contains(&n)
        || bin.quantity == Some(0)
        || problem.demands.iter().any(|d| d.quantity != 1)
    {
        return None;
    }
    let cap = [bin.width, bin.height, bin.depth];
    let capacity = volume_u64(bin.width, bin.height, bin.depth);
    let used = problem.demands.iter().map(|d| volume_u64(d.width, d.height, d.depth)).sum();
    let slack = capacity.checked_sub(used)?;
    // With gaps, target dense bins and require at least one box
    // with a fixed orientation. Otherwise both the gap positions and
    // all orientations branch before a section has any constraints.
    if slack > capacity / 10 {
        return None;
    }
    let mut pieces = Vec::with_capacity(n);
    for d in &problem.demands {
        let mut tiles = Vec::<Tile>::new();
        for rotation in d.allowed_rotations.iter() {
            let (w, h, z) = rotation.apply(d.width, d.height, d.depth);
            let size = [w, h, z];
            if (0..3).all(|i| size[i] <= cap[i]) && !tiles.iter().any(|t| t.size == size) {
                tiles.push(Tile { size, rotation });
            }
        }
        pieces.push(tiles);
    }
    if slack != 0 && pieces.iter().all(|tiles| tiles.len() > 1) {
        return None;
    }
    let mut search = Search { cap, pieces, path: Vec::with_capacity(n), visits: 0, limit: 0 };
    for axis in 0..3 {
        if axis != 0 {
            for piece in &mut search.pieces {
                for t in piece {
                    t.size.rotate_left(1);
                }
            }
            search.cap.rotate_left(1);
        }
        search.limit = search.visits + VISITS_PER_AXIS;
        if !search.fill(0, (1 << n) - 1, 0, slack) {
            continue;
        }
        // Replay physical extents, dropping any reserved gaps
        // (Optimality.release_reservations). Check the actual boxes
        // against the original bin independently of section state.
        let mut placements = Vec::with_capacity(n);
        for entry in search.path {
            let d = &problem.demands[entry.row];
            let rotation = entry.tile.rotation;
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
        return build_solution(
            "section_sweep",
            &problem.bins,
            vec![(0, placements)],
            Vec::new(),
            metrics,
            false,
        )
        .ok();
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::three_d::{Bin3D, BoxDemand3D, RotationMask3D};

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
        assert!(candidate(&p).is_none());
        p.demands = vec![piece("a", 6, 10), piece("b", 4, 10)];
        let s = candidate(&p).expect("exact fill");
        assert_eq!((s.bin_count, s.total_waste_volume), (1, 0));
        p.bins[0].quantity = Some(0);
        assert!(candidate(&p).is_none());
        p.bins[0].quantity = Some(1);
        p.demands[0].quantity = 2;
        assert!(candidate(&p).is_none());
        p.demands[0].quantity = 1;
        p.bins.push(Bin3D { name: "second".into(), ..p.bins[0].clone() });
        assert!(candidate(&p).is_none());
    }
}
