//! Dense, rotatable orders. Build small slicing patterns by quantity, then
//! look up the missing pattern by its exact set of parts. Only a complete
//! cover at the area bound can bypass the usual constructors.

use super::{Placement2D, RectDemand2D, SolverMetrics2D, TwoDOptions, TwoDProblem, TwoDSolution};
use crate::axis::area_u64;
use std::collections::HashMap;

const MAX_PARTS: usize = 28;
const MAX_PATTERNS: usize = 32_768;
const PROBES: usize = 4_000_000;

#[derive(Clone, Copy)]
struct Child {
    id: usize,
    transpose: bool,
}

#[derive(Clone, Copy)]
struct Pattern {
    mask: u32,
    // Long side first. Each axis includes one trailing kerf.
    w: u32,
    h: u32,
    material: u64,
    split: Option<([Child; 2], bool)>,
    previous: Option<usize>,
    steps: usize,
}

impl Pattern {
    fn axes(self, transpose: bool) -> (u32, u32) {
        if transpose { (self.h, self.w) } else { (self.w, self.h) }
    }
}

struct Search {
    w: u32,
    h: u32,
    kerf: u32,
    min_side: u32,
    average_waste: u64,
    patterns: Vec<Pattern>,
    last: HashMap<u32, usize>,
    sheets: Vec<usize>,
    budget: usize,
}

impl Search {
    fn trim(&self, gap: u32) -> bool {
        gap == 0 || gap >= self.kerf
    }

    // Thin strips cannot take another part. This estimate is a search
    // preference only, never a lower bound used to declare infeasibility.
    fn slivers(&self, w: u32, h: u32) -> u64 {
        let dx = self.w - w;
        let dy = self.h - h;
        area_u64(if dx < self.min_side { dx } else { 0 }, h)
            + area_u64(if dy < self.min_side { dy } else { 0 }, w)
    }

    fn insert(&mut self, mut p: Pattern) -> Option<()> {
        let mut other = self.last.get(&p.mask).copied();
        while let Some(id) = other {
            self.budget = self.budget.checked_sub(1)?;
            let prev = self.patterns[id];
            if prev.w <= p.w && prev.h <= p.h {
                return Some(());
            }
            other = prev.previous;
        }
        let id = self.patterns.len();
        if id == MAX_PATTERNS {
            return None;
        }
        p.previous = self.last.insert(p.mask, id);
        if p.previous.is_none()
            && 2 * (area_u64(self.w, self.h) - p.material) <= 3 * self.average_waste
        {
            self.sheets.push(id);
        }
        self.patterns.push(p);
        Some(())
    }

    fn join(&mut self, a: usize, b: usize, scale: u64, tolerance: u64) -> Option<()> {
        let (l, r) = (self.patterns[a], self.patterns[b]);
        if l.mask & r.mask != 0 {
            return Some(());
        }
        let material = l.material + r.material;
        let capacity = area_u64(self.w, self.h);
        if material > capacity {
            return Some(());
        }
        for lt in [false, true] {
            let (lw, lh) = l.axes(lt);
            for rt in [false, true] {
                let (rw, rh) = r.axes(rt);
                let width = lw + rw;
                let height = lh.max(rh);
                let (w, h) = (width.max(height), width.min(height));
                if w > self.w
                    || h > self.h
                    || !self.trim(lh.abs_diff(rh))
                    || !self.trim(self.w - w)
                    || !self.trim(self.h - h)
                {
                    continue;
                }
                let area = area_u64(w, h);
                let loss = area - material;
                // As the order grows, keep tighter intermediate blocks.
                // Allow a looser final join on an almost full sheet.
                if loss * scale > area * tolerance
                    && (loss * 10 > area || 2 * (capacity - material) > 3 * self.average_waste)
                {
                    continue;
                }
                let mut slivers = self.slivers(w, h);
                if w <= self.h {
                    slivers = slivers.min(self.slivers(h, w));
                }
                if (slivers + loss) * 2 > 3 * self.average_waste {
                    continue;
                }
                let vertical = width >= height;
                let children = [
                    Child { id: a, transpose: lt ^ !vertical },
                    Child { id: b, transpose: rt ^ !vertical },
                ];
                self.insert(Pattern {
                    w,
                    h,
                    mask: l.mask | r.mask,
                    material,
                    steps: l.steps + r.steps + usize::from(lh != rh),
                    split: Some((children, vertical)),
                    previous: None,
                })?;
            }
        }
        Some(())
    }

    fn margin_count(&self, id: usize) -> usize {
        let p = self.patterns[id];
        p.steps + usize::from(p.w != self.w) + usize::from(p.h != self.h)
    }

    // Anchor each sheet on a remaining part to break permutation symmetry.
    // Among covers, prefer aligned siblings and fewer unused edge strips.
    fn cover(&mut self, n: usize, target: usize) -> Option<[Vec<usize>; 2]> {
        let mut by_part = vec![Vec::new(); n];
        for &id in &self.sheets {
            let mut bits = self.patterns[id].mask;
            while bits != 0 {
                by_part[bits.trailing_zeros() as usize].push(id);
                bits &= bits - 1;
            }
        }
        let mut best = [Vec::new(), Vec::new()];
        let mut scores = [usize::MAX; 2];
        let mut extra = 32_768;
        let all = (1u32 << n) - 1;
        let anchor = by_part.iter().min_by_key(|p| p.len())?;
        'outer: for &a in anchor {
            let rest = all ^ self.patterns[a].mask;
            let middle = (target == 3).then(|| &by_part[rest.trailing_zeros() as usize]);
            let choices = middle.into_iter().flatten().copied().map(Some);
            for b in choices.chain((target == 2).then_some(None)) {
                if self.budget == 0 || extra == 0 {
                    break 'outer;
                }
                self.budget -= 1;
                if !best[0].is_empty() {
                    extra -= 1;
                }
                let mask = b.map_or(0, |i| self.patterns[i].mask);
                if mask & !rest != 0 {
                    continue;
                }
                if let Some(&c) = self.last.get(&(rest ^ mask)) {
                    let cost = self.margin_count(a)
                        + b.map_or(0, |i| self.margin_count(i))
                        + self.margin_count(c);
                    if cost < scores[1] {
                        scores[1] = cost;
                        best[1].clear();
                        best[1].push(a);
                        best[1].extend(b);
                        best[1].push(c);
                        if cost < scores[0] {
                            scores.swap(0, 1);
                            best.swap(0, 1);
                        }
                    }
                }
            }
        }
        (!best[0].is_empty()).then_some(best)
    }

    fn build(
        &mut self,
        leaves: &[Pattern],
        target: usize,
        tolerance: u64,
    ) -> Option<[Vec<usize>; 2]> {
        self.patterns.clear();
        self.sheets.clear();
        self.last.clear();
        let n = leaves.len();
        for &leaf in leaves {
            self.insert(leaf)?;
        }
        let mut levels = vec![0..0, 0..n];
        let capacity = area_u64(self.w, self.h);
        let smallest = leaves.iter().map(|p| p.material).min()?;

        // Prefer roughly balanced sheet loads. Fallback handles skewed orders.
        for count in 2..=(n - target + 1).min(n.div_ceil(target) + 1) {
            let start = self.patterns.len();
            for left in 1..=count / 2 {
                let right = count - left;
                for a in levels[left].clone() {
                    if self.patterns[a].material + smallest > capacity {
                        continue;
                    }
                    let mut other = levels[right].clone();
                    if left == right {
                        other.start = a + 1;
                    }
                    self.budget = self.budget.checked_sub(other.len())?;
                    for b in other {
                        self.join(a, b, 10 * n as u64, tolerance)?;
                    }
                }
            }
            levels.push(start..self.patterns.len());
            if count * target >= n
                && let Some(roots) = self.cover(n, target)
            {
                return Some(roots);
            }
            if levels[count].is_empty() && levels[count.div_ceil(2)..].iter().all(|r| r.is_empty())
            {
                break;
            }
        }
        None
    }

    fn emit(
        &self,
        node: Child,
        origin: (u32, u32),
        parts: &[&RectDemand2D],
        out: &mut Vec<Placement2D>,
    ) {
        let p = self.patterns[node.id];
        let (x, y) = origin;
        if let Some(([mut a, mut b], vertical)) = p.split {
            a.transpose ^= node.transpose;
            b.transpose ^= node.transpose;
            let (w, h) = self.patterns[a.id].axes(a.transpose);
            let next = if vertical ^ node.transpose { (x + w, y) } else { (x, y + h) };
            self.emit(a, origin, parts, out);
            self.emit(b, next, parts, out);
        } else {
            let d = parts[p.mask.trailing_zeros() as usize];
            let (w, h) = p.axes(node.transpose);
            let (width, height) = (w - self.kerf, h - self.kerf);
            out.push(Placement2D {
                name: d.name.clone(),
                x,
                y,
                width,
                height,
                rotated: width != d.width,
            });
        }
    }
}

pub(super) fn candidate(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Option<(TwoDSolution, Option<TwoDSolution>)> {
    let [sheet] = problem.sheets.as_slice() else { return None };
    let n: usize = problem.demands.iter().map(|d| d.quantity).sum();
    if sheet.edge_kerf_relief
        || !(4..=MAX_PARTS).contains(&n)
        || problem.demands.iter().any(|d| !d.can_rotate)
    {
        return None;
    }
    let k = sheet.kerf;
    let w = sheet.width.max(sheet.height).checked_add(k)?;
    let h = sheet.width.min(sheet.height).checked_add(k)?;
    let area = area_u64(w, h);
    // Bound sums of two sides, the expanded area and the density comparisons.
    if w > u32::MAX / 2 || area > u64::MAX / (MAX_PARTS as u64 * 10) {
        return None;
    }
    let parts: Vec<_> =
        problem.demands.iter().flat_map(|d| std::iter::repeat_n(d, d.quantity)).collect();
    let leaves: Vec<_> = parts
        .iter()
        .enumerate()
        .map(|(i, d)| {
            let (w, h) = (d.width.max(d.height) + k, d.width.min(d.height) + k);
            Pattern {
                mask: 1 << i,
                w,
                h,
                material: area_u64(w, h),
                steps: 0,
                split: None,
                previous: None,
            }
        })
        .collect();
    let material: u64 = leaves.iter().map(|p| p.material).sum();
    let target = material.div_ceil(area);
    if !(2..=3).contains(&target)
        || sheet.quantity.is_some_and(|q| q < target as usize)
        || material * 5 < area * target * 4
    {
        return None;
    }
    let mut search = Search {
        w,
        h,
        kerf: k,
        min_side: leaves.iter().map(|p| p.h).min()?,
        average_waste: (area * target - material) / target,
        patterns: Vec::new(),
        last: HashMap::new(),
        sheets: Vec::new(),
        budget: PROBES,
    };
    // Divide a slack allowance across the copies. Widen it after a
    // cheap miss. Neither a miss nor exhausting the budget proves anything.
    let limits = [6, 7, 9, 12];
    for (iteration, tolerance) in limits.into_iter().enumerate() {
        if let Some([first, second]) = search.build(&leaves, target as usize, tolerance) {
            let layout = |roots: Vec<usize>| {
                let layouts = roots
                    .into_iter()
                    .map(|id| {
                        let mut placements = Vec::new();
                        search.emit(
                            Child { id, transpose: sheet.width < sheet.height },
                            (0, 0),
                            &parts,
                            &mut placements,
                        );
                        (0, placements)
                    })
                    .collect();
                TwoDSolution::from_layouts(
                    "slicing_patterns",
                    true,
                    &problem.sheets,
                    layouts,
                    Vec::new(),
                    SolverMetrics2D {
                        iterations: iteration + 1,
                        explored_states: PROBES - search.budget,
                        notes: Vec::new(),
                    },
                    options.min_usable_side,
                )
                .ok()
            };
            return Some((layout(first)?, if second.is_empty() { None } else { layout(second) }));
        }
        if search.budget < PROBES / 2 {
            break;
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::two_d::{
        Sheet2D,
        geometry::{IndexedLayout2D, evaluate_layouts, slicing_tree},
    };

    fn order(width: u32, height: u32, kerf: u32) -> TwoDProblem {
        TwoDProblem {
            sheets: vec![Sheet2D {
                name: "stock".into(),
                width: width - kerf,
                height: height - kerf,
                kerf,
                quantity: Some(2),
                cost: 1.,
                edge_kerf_relief: false,
            }],
            demands: [(51, 31), (26, 51), (48, 31), (26, 48)]
                .into_iter()
                .enumerate()
                .map(|(i, (w, h))| RectDemand2D {
                    name: i.to_string(),
                    width: w - kerf,
                    height: h - kerf,
                    quantity: 2,
                    can_rotate: true,
                })
                .collect(),
        }
    }

    fn strip_order(length: u32, widths: &[u32]) -> TwoDProblem {
        let mut problem = order(length, 1, 0);
        problem.sheets[0].quantity = None;
        problem.demands = widths
            .iter()
            .enumerate()
            .map(|(i, &width)| RectDemand2D {
                name: i.to_string(),
                width,
                height: 1,
                quantity: 1,
                can_rotate: true,
            })
            .collect();
        problem
    }

    fn search_with_leaves(w: u32, h: u32, average_waste: u64, sizes: &[(u32, u32)]) -> Search {
        let mut search = Search {
            w,
            h,
            kerf: 0,
            min_side: sizes.iter().map(|&(_, h)| h).min().expect("parts"),
            average_waste,
            patterns: Vec::new(),
            last: HashMap::new(),
            sheets: Vec::new(),
            budget: PROBES,
        };
        for (i, &(w, h)) in sizes.iter().enumerate() {
            search
                .insert(Pattern {
                    mask: 1 << i,
                    w,
                    h,
                    material: area_u64(w, h),
                    split: None,
                    previous: None,
                    steps: 0,
                })
                .expect("leaf");
        }
        search
    }

    #[test]
    fn cover_needs_a_complement_and_a_probe_to_use_it() {
        let mut search = search_with_leaves(8, 4, 8, &[(4, 3); 4]);
        for i in 1..4 {
            search.join(0, i, 40, 6).expect("pair");
        }
        // Every sheet uses part zero. Each part occurs, but no two
        // patterns can cover all four parts without overlap.
        assert!(search.cover(4, 2).is_none());
        search.join(2, 3, 40, 6).expect("complement");
        search.budget = 0;
        assert!(search.cover(4, 2).is_none());
        search.budget = 1;
        let [first, second] = search.cover(4, 2).expect("one lookup suffices");
        assert_eq!(first, [search.sheets[0], search.last[&0b1100]]);
        assert!(second.is_empty());
    }

    #[test]
    fn neither_the_wider_nor_the_taller_join_dominates_the_other() {
        let mut search = search_with_leaves(8, 4, 8, &[(4, 3); 2]);
        search.join(0, 1, 50, 6).expect("pair");
        let count = search.patterns.len();
        search.join(1, 0, 50, 6).expect("same two parts");
        assert_eq!(search.patterns.len(), count);
        let mut sizes: Vec<_> =
            search.patterns.iter().filter(|p| p.mask == 3).map(|p| (p.w, p.h)).collect();
        sizes.sort_unstable();
        assert_eq!(sizes, [(6, 4), (8, 3)]);
    }

    #[test]
    fn an_almost_full_final_join_can_exceed_the_intermediate_loss_limit() {
        // A 5% step loss exceeds 6/140, but the missing strip fits within
        // one and a half times the average waste only at eight or above.
        for waste in [7, 8] {
            let mut search = search_with_leaves(22, 10, waste, &[(11, 10), (11, 9)]);
            search.join(0, 1, 140, 6).expect("join");
            assert_eq!(search.last.contains_key(&3), waste == 8);
        }
    }

    #[test]
    fn an_exhausted_pattern_search_defers_to_the_regular_strip_solver() {
        // Even with no geometric waste, the subsets of 18 distinct copies
        // outgrow the retained pattern budget before the nine-part level.
        let problem = strip_order(9, &[1; 18]);
        let options = TwoDOptions::default();
        assert!(candidate(&problem, &options).is_none());
        let result = crate::two_d::solve_2d(problem.clone(), options).expect("fallback");
        assert_eq!(result.sheet_count, 2);
        crate::two_d::bounded_search::validate_solution(&problem, &result).expect("all parts");
    }

    #[test]
    fn a_unique_cover_needs_no_runner_up_even_with_a_full_sheet_leaf() {
        for widths in [&[7, 3, 6, 4][..], &[10, 7, 3, 6, 4]] {
            let problem = strip_order(10, widths);
            let (best, second) = candidate(&problem, &TwoDOptions::default()).expect("exact cover");
            assert_eq!(best.sheet_count, widths.len() - 2);
            assert_eq!(best.total_waste_area, 0);
            assert!(second.is_none());
            crate::two_d::bounded_search::validate_solution(&problem, &best).expect("all strips");
        }
    }

    #[test]
    fn dense_joins_reject_sub_kerf_sibling_and_stock_margins() {
        // Padded 8x10 parts can only pair along their short sides.
        let mut problem = order(16, 10, 3);
        problem.demands.truncate(2);
        for part in &mut problem.demands {
            part.width = 5;
            part.height = 7;
        }
        let opts = TwoDOptions::default();
        let (best, _) = candidate(&problem, &opts).expect("flush edges");
        crate::two_d::bounded_search::validate_solution(&problem, &best).expect("kerfed pairs");
        for (dx, dy) in [(1, 0), (0, 1)] {
            let mut with_margin = problem.clone();
            with_margin.sheets[0].width += dx;
            with_margin.sheets[0].height += dy;
            assert!(candidate(&with_margin, &opts).is_none());
        }
        // One shorter part forces a one-unit step between its edge and its sibling.
        problem.demands[1].quantity = 1;
        problem.demands[0].quantity = 3;
        problem.demands[1].height -= 1;
        assert!(candidate(&problem, &opts).is_none());
    }

    #[test]
    fn a_large_number_of_equal_covers_still_yields_two_valid_choices() {
        let problem = strip_order(5, &[1; 15]);
        let (best, second) = candidate(&problem, &TwoDOptions::default()).expect("three sheets");
        let second = second.expect("alternate partition");
        assert_ne!(best.layouts, second.layouts);
        for solution in [best, second] {
            assert_eq!(solution.sheet_count, 3);
            assert_eq!(solution.total_waste_area, 0);
            crate::two_d::bounded_search::validate_solution(&problem, &solution)
                .expect("partition");
        }
    }

    #[test]
    fn oversized_density_products_fall_back_before_search() {
        let mut problem = order(1_000_000_000, 1_000_000_000, 0);
        for demand in &mut problem.demands {
            demand.width = 500_000_000;
            demand.height = 500_000_000;
        }
        let options = TwoDOptions::default();
        assert!(candidate(&problem, &options).is_none());
        problem.sheets[0].width = u32::MAX / 2 + 1;
        assert!(candidate(&problem, &options).is_none());
    }

    #[test]
    fn dense_cover_replays_rotations_copies_and_trailing_kerf() {
        for k in 0..=3 {
            for (w, h) in [(102, 57), (57, 102)] {
                let p = order(w, h, k);
                let (s, _) = candidate(&p, &TwoDOptions::default()).expect("two full patterns");
                assert!(s.guillotine && s.unplaced.is_empty());
                assert_eq!(s.sheet_count, 2);
                let layouts = s
                    .layouts
                    .iter()
                    .map(|sheet| {
                        assert!(
                            slicing_tree(&sheet.placements, w - k, h - k)
                                .expect("geometry")
                                .is_some()
                        );
                        IndexedLayout2D {
                            stock_index: 0,
                            placements: sheet
                                .placements
                                .iter()
                                .map(|a| (a.name.parse().expect("index"), a.clone()))
                                .collect(),
                        }
                    })
                    .collect();
                let checked = evaluate_layouts(&p, layouts, 0).expect("replay");
                assert!(checked.unplaced.is_empty());
                assert_eq!(s.total_waste_area, checked.total_waste_area);
            }
        }
    }

    #[test]
    fn shortlist_preserves_source_rows_and_exposes_another_minimum_cover() {
        use crate::two_d::{CandidateOptions2D, solve_2d_candidates, solve_2d_indexed};
        let mut p = order(102, 57, 3);
        p.demands = p
            .demands
            .into_iter()
            .flat_map(|d| {
                std::iter::repeat_n(RectDemand2D { name: "panel".into(), quantity: 1, ..d }, 2)
            })
            .collect();
        let options =
            TwoDOptions { seed: Some(0), guillotine_required: true, ..Default::default() };
        let limits = CandidateOptions2D { max_solves: 2, ..Default::default() };
        let layouts = solve_2d_candidates(&p, options.clone(), &limits).expect("shortlist");
        assert_eq!(layouts[0], solve_2d_indexed(&p, options).expect("baseline"));
        assert!(layouts.len() >= 2);
        for c in layouts {
            let mut rows = c.demand_indices.into_iter().flatten().collect::<Vec<_>>();
            rows.sort_unstable();
            assert_eq!(rows, (0..8).collect::<Vec<_>>());
            assert_eq!(c.solution.sheet_count, 2);
        }
    }

    #[test]
    fn leaves_restricted_stock_and_grain_to_general_solver() {
        let mut p = order(102, 57, 3);
        let opts = TwoDOptions::default();
        p.demands[0].can_rotate = false;
        assert!(candidate(&p, &opts).is_none());
        p.demands[0].can_rotate = true;
        p.sheets[0].quantity = Some(1);
        assert!(candidate(&p, &opts).is_none());
        p.sheets[0].quantity = None;
        p.sheets[0].edge_kerf_relief = true;
        assert!(candidate(&p, &opts).is_none());
    }
}
