//! Nested bounded knapsacks for mixed-size slicing orders. Select parts
//! for one strip by covered area, then select whole strips by height.
//! All arithmetic and disjointness checks use the padded sheet.
use super::model::gcd;
use super::{Placement2D, SolverMetrics2D, TwoDOptions, TwoDProblem, TwoDSolution};
use crate::axis::area_u64;

const WINDOW: usize = u32::BITS as usize;
const CELLS: usize = 256;

#[derive(Clone, Copy)]
struct Entry {
    length: u32,
    value: u64,
    id: usize,
}

// Put the largest remaining anchor in its own bin, then optimize the next
// WINDOW entries. Rounding weights up and capacity down can discard a fit
// but can never overfill a bin. A backward sweep reads only the old states.
// The bit mask is a witness even after earlier cells have been overwritten.
fn take(pool: &mut Vec<Entry>, capacity: u32, steps: &mut usize) -> Option<Vec<usize>> {
    let anchor = pool.pop()?;
    let room = capacity.checked_sub(anchor.length)?;
    // Scale out a common unit before rounding. A change of units then
    // gives the same table whenever the reduced grid fits exactly.
    let window = pool.iter().rev().take(WINDOW);
    let mut unit = 1;
    if room > CELLS as u32 {
        unit = room;
        for entry in window.clone().filter(|e| e.length <= room) {
            unit = gcd(unit, entry.length);
            if unit == 1 {
                break;
            }
        }
    }
    let step = (room / unit).div_ceil(CELLS as u32).max(1).saturating_mul(unit);
    let top = (room / step) as usize;
    let mut dp = [(0u64, 0u32); CELLS + 1];
    let mut last = 0;
    let mut best = (0, 0);
    for (i, entry) in window.clone().enumerate() {
        let w = entry.length.div_ceil(step) as usize;
        if w > top {
            continue;
        }
        let hi = last.min(top - w);
        *steps += hi + 1;
        for j in (0..=hi).rev() {
            let (value, mask) = dp[j];
            if value == 0 && j != 0 {
                continue;
            }
            // The chosen lengths fit the span. Values are either lengths
            // or areas bounded in total by one padded sheet (< 2^62).
            let sum = value + entry.value;
            let slot = &mut dp[j + w];
            if sum > slot.0 {
                *slot = (sum, mask | (1 << i));
                if sum > best.0 {
                    best = *slot;
                }
            }
        }
        last = top.min(last + w);
    }
    // Rounded weights may leave physical space unused. Refill only
    // from the same window, using original lengths and unique bits.
    if step > unit {
        let mut free = room;
        for (i, entry) in window.clone().enumerate() {
            if best.1 & (1 << i) != 0 {
                free = free.checked_sub(entry.length)?;
            }
        }
        for (i, entry) in window.enumerate() {
            if best.1 & (1 << i) == 0 && entry.length <= free {
                free -= entry.length;
                best.1 |= 1 << i;
            }
        }
    }
    let mut selected = Vec::with_capacity(1 + best.1.count_ones() as usize);
    selected.push(anchor.id);
    if best.1 != 0 {
        let end = pool.len();
        let begin = end - pool.len().min(WINDOW);
        let mut bit = end - begin;
        let chosen = pool.extract_if(begin.., |_| {
            bit -= 1;
            best.1 & (1 << bit) != 0
        });
        selected.extend(chosen.map(|entry| entry.id));
    }
    Some(selected)
}

#[derive(Clone, Copy)]
struct Part {
    row: usize,
    w: u32,
    h: u32,
    rotated: bool,
}

type Layouts = Vec<(usize, Vec<Placement2D>)>;

// O(n log n + n * WINDOW * CELLS) time and O(n + CELLS) space. The
// transpose changes both coordinate axes, preserving grain constraints.
fn build(
    problem: &TwoDProblem,
    transposed: bool,
    limit: usize,
    steps: &mut usize,
) -> Option<Layouts> {
    let sheet = &problem.sheets[0];
    let k = sheet.kerf;
    let axes = |x, y| if transposed { (y, x) } else { (x, y) };
    let (width, height) = axes(sheet.width + k, sheet.height + k);
    let mut parts = Vec::new();
    for (row, d) in problem.demands.iter().enumerate() {
        let (mut w, mut h) = axes(d.width + k, d.height + k);
        let rotated = w > width || h > height;
        if rotated {
            if !d.can_rotate || h > width || w > height {
                return None;
            }
            std::mem::swap(&mut w, &mut h);
        }
        parts.extend(std::iter::repeat_n(Part { row, w, h, rotated }, d.quantity));
    }
    parts.sort_by_key(|p| (p.h, p.w));
    let mut pool: Vec<_> = parts
        .iter()
        .enumerate()
        .map(|(id, p)| Entry { id, length: p.w, value: area_u64(p.w, p.h) })
        .collect();
    let mut strips = Vec::new();
    let mut bands = Vec::new();
    let mut used = 0u64;
    while !pool.is_empty() {
        let strip = take(&mut pool, width, steps)?;
        let h = parts[strip[0]].h;
        used += u64::from(h);
        if used > u64::from(height) * limit as u64 {
            return None;
        }
        bands.push(Entry { id: strips.len(), length: h, value: u64::from(h) });
        strips.push(strip);
    }
    bands.reverse();
    let mut groups = Vec::new();
    while !bands.is_empty() {
        if groups.len() == limit {
            return None;
        }
        groups.push(take(&mut bands, height, steps)?);
    }
    let mut layouts = Vec::with_capacity(groups.len());
    for group in groups {
        let mut layout = Vec::new();
        let mut top = 0;
        for band in group {
            let mut left = 0;
            let strip = &strips[band];
            for &id in strip {
                let Part { row, w, h, rotated } = parts[id];
                let (x, y) = axes(left, top);
                let (width, height) = axes(w - k, h - k);
                let name = problem.demands[row].name.clone();
                layout.push(Placement2D { name, x, y, width, height, rotated });
                left += w;
            }
            debug_assert!(left <= width);
            top += parts[strip[0]].h;
        }
        debug_assert!(top <= height);
        layouts.push((0, layout));
    }
    debug_assert_eq!(layouts.iter().map(|(_, layout)| layout.len()).sum::<usize>(), parts.len());
    Some(layouts)
}

pub(super) fn challenger(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    incumbent: Option<&TwoDSolution>,
) -> Option<TwoDSolution> {
    let [sheet] = problem.sheets.as_slice() else { return None };
    if sheet.edge_kerf_relief || !(2..=1024).contains(&problem.demands.len()) {
        return None;
    }
    let n: usize = problem.demands.iter().map(|d| d.quantity).sum();
    if !(24..=1024).contains(&n) {
        return None;
    }
    let mut limit = sheet.quantity.unwrap_or(n).min(n);
    if let Some(best) = incumbent.filter(|s| s.unplaced.is_empty()) {
        limit = limit.min(best.sheet_count.saturating_sub(1));
    }
    let k = sheet.kerf;
    let total: u128 = problem
        .demands
        .iter()
        .map(|d| u128::from(area_u64(d.width + k, d.height + k)) * d.quantity as u128)
        .sum();
    let lower = total.div_ceil(u128::from(area_u64(sheet.width + k, sheet.height + k))) as usize;
    let mut steps = 0;
    let mut iterations = 0;
    let mut best = None;
    for transposed in [false, true] {
        if limit < lower {
            break;
        }
        iterations += 1;
        if let Some(layouts) = build(problem, transposed, limit, &mut steps) {
            limit = layouts.len() - 1;
            best = Some(layouts);
        }
    }
    TwoDSolution::from_layouts(
        "strip_knapsack",
        true,
        &problem.sheets,
        best?,
        Vec::new(),
        SolverMetrics2D { iterations, explored_states: steps, notes: Vec::new() },
        options.min_usable_side,
    )
    .ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::two_d::{RectDemand2D, Sheet2D, bounded_search::validate_solution};

    #[test]
    fn scaled_exact_fills_do_not_lose_the_last_piece_to_rounding() {
        for scale in [1, 100, 10_000_000] {
            let mut pool: Vec<_> =
                (0..5).map(|id| Entry { length: 5 * scale, value: 1, id }).collect();
            let chosen = take(&mut pool, 25 * scale, &mut 0).expect("exact strip");
            assert_eq!(chosen.len(), 5);
            assert!(pool.is_empty());
        }
        // No common divisor. The rounded table cannot fit both 999
        // and 1001 but the physical space left after the anchor can.
        let mut pool: Vec<_> = [999, 1001, 500]
            .into_iter()
            .enumerate()
            .map(|(id, length)| Entry { id, length, value: length.into() })
            .collect();
        assert_eq!(take(&mut pool, 2500, &mut 0).expect("true residual").len(), 3);
        let mut pool: Vec<_> = [1000, 1001, 500]
            .into_iter()
            .enumerate()
            .map(|(id, length)| Entry { id, length, value: length.into() })
            .collect();
        assert_eq!(take(&mut pool, 2500, &mut 0).expect("overfull window").len(), 2);
        assert_eq!(pool.len(), 1);
    }

    #[test]
    fn exact_windows_match_every_subset_and_keep_each_copy_once() {
        for capacity in [7, 17, 32, 256, 1103, 1 << 30] {
            for seed in 1..=20 {
                let mut pool: Vec<_> = (0..9)
                    .map(|id| Entry {
                        length: 1 + (id as u32 * 13 + seed) % capacity,
                        value: (seed as u64 + id as u64 * 7) % 23 + 1,
                        id,
                    })
                    .collect();
                let original = pool.clone();
                let selected = take(&mut pool, capacity, &mut 0).expect("fit");
                let used: u64 = selected.iter().map(|&i| u64::from(original[i].length)).sum();
                assert!(used <= u64::from(capacity));
                let mut all: Vec<_> =
                    pool.iter().map(|e| e.id).chain(selected.iter().copied()).collect();
                all.sort_unstable();
                assert_eq!(all, (0..9).collect::<Vec<_>>());
                if capacity <= CELLS as u32 {
                    let mut best = 0;
                    for mask in 256..512 {
                        let picked = original.iter().filter(|e| mask & (1 << e.id) != 0);
                        if picked.clone().map(|e| e.length).sum::<u32>() <= capacity {
                            best = best.max(picked.map(|e| e.value).sum::<u64>());
                        }
                    }
                    assert_eq!(selected.iter().map(|&i| original[i].value).sum::<u64>(), best);
                }
            }
        }
    }

    #[test]
    fn full_window_and_transpose_preserve_stock_grain_and_kerf() {
        let mut pool: Vec<_> = (0..70).map(|id| Entry { length: 1, value: 1, id }).collect();
        assert_eq!(take(&mut pool, 70, &mut 0).expect("full window").len(), WINDOW + 1);
        assert_eq!(pool.len(), 70 - WINDOW - 1);
        let mut p = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "s".into(),
                width: 37,
                height: 16,
                cost: 1.0,
                quantity: None,
                kerf: 2,
                edge_kerf_relief: false,
            }],
            demands: [(6, 21, true), (7, 8, false), (10, 4, true)]
                .into_iter()
                .enumerate()
                .map(|(i, (width, height, can_rotate))| RectDemand2D {
                    name: i.to_string(),
                    width,
                    height,
                    quantity: 13,
                    can_rotate,
                })
                .collect(),
        };
        for (width, height, can_rotate) in [(6, 21, false), (6, 38, true), (17, 21, true)] {
            let mut impossible = p.clone();
            let part = &mut impossible.demands[0];
            part.width = width;
            part.height = height;
            part.can_rotate = can_rotate;
            assert!(build(&impossible, false, 39, &mut 0).is_none());
        }
        for transpose in [false, true] {
            let layouts = build(&p, transpose, 39, &mut 0).expect("strip packing");
            let s = TwoDSolution::from_layouts(
                "test",
                true,
                &p.sheets,
                layouts,
                Vec::new(),
                SolverMetrics2D { iterations: 1, explored_states: 0, notes: vec![] },
                0,
            )
            .expect("solution");
            validate_solution(&p, &s).expect("geometry and inventory");
            crate::two_d::geometry::assert_slicing(&s);
        }
        let winner = challenger(&p, &Default::default(), None).expect("complete");
        assert!(challenger(&p, &Default::default(), Some(&winner)).is_none());
        p.sheets[0].quantity = Some(winner.sheet_count - 1);
        assert!(challenger(&p, &Default::default(), None).is_none());
        p.sheets[0].quantity = None;
        p.sheets[0].edge_kerf_relief = true;
        assert!(challenger(&p, &Default::default(), None).is_none());
    }
}
