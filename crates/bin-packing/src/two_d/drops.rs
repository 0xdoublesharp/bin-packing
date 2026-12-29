//! Drop extraction and usable-drop scoring for finished 2D layouts.
//!
//! Given a sheet and its placements, this module computes two metrics
//! over the unused region:
//!
//! - `largest_usable_drop_area`: area of the biggest axis-aligned
//!   rectangle that fits entirely in the unused region and whose sides
//!   both satisfy `>= min_usable_side`.
//! - `sum_sq_usable_drop_areas`: sum of `area²` over a canonical
//!   disjoint rectilinear partition of the unused region, filtered by
//!   `min_usable_side`. Rewards consolidation without a tunable knob:
//!   merging two adjacent drops into one strictly increases the sum.

use super::model::{Placement2D, Rect, Sheet2D};

/// Compute `(largest_usable_drop_area, sum_sq_usable_drop_areas)` for a
/// finished layout. Filters by `min_usable_side`: any rectangle with
/// either side below the threshold contributes zero.
///
/// `largest_usable_drop_area` is the area of the single largest maximal
/// free rectangle whose width and height both satisfy `>= min_usable_side`.
/// A histogram tracks the uninterrupted free height at each x-interval.
///
/// `sum_sq_usable_drop_areas` sums `area²` over a canonical
/// horizontal-strip disjoint partition of the free region, filtering out
/// rectangles with either side `< min_usable_side`. The sum-of-squares
/// metric rewards consolidation: merging two drops into one strictly
/// increases the sum.
///
/// Both metrics share a sweep over placement edges. With p placements
/// there are O(p) bands, each scanning O(p) placements and columns once.
/// Total cost is O(p²) time and O(p) auxiliary space, independent of the
/// sheet's numerical dimensions.
pub(crate) fn usable_drop_metrics(
    sheet: &Sheet2D,
    placements: &[Placement2D],
    min_usable_side: u32,
) -> (u64, u128) {
    if min_usable_side > sheet.width.min(sheet.height) {
        return (0, 0);
    }
    let clipped = clipped_placements(sheet, placements);
    usable_drop_metrics_clipped(sheet, clipped, min_usable_side)
}

/// Same metrics directly from compact `Rect` placements (avoids cloning `Placement2D`
/// strings inside `rotation_tree` nodes).
pub(super) fn usable_drop_metrics_rects(
    sheet: &Sheet2D,
    placements: &[Rect],
    min_usable_side: u32,
) -> (u64, u128) {
    if min_usable_side > sheet.width.min(sheet.height) {
        return (0, 0);
    }
    let clipped: Vec<ClippedPlacement> = placements
        .iter()
        .filter_map(|p| {
            let x_lo = p.x.min(sheet.width);
            let x_hi = p.x.saturating_add(p.width).min(sheet.width);
            let y_lo = p.y.min(sheet.height);
            let y_hi = p.y.saturating_add(p.height).min(sheet.height);
            (x_lo < x_hi && y_lo < y_hi).then_some(ClippedPlacement { x_lo, x_hi, y_lo, y_hi })
        })
        .collect();
    usable_drop_metrics_clipped(sheet, clipped, min_usable_side)
}

fn usable_drop_metrics_clipped(
    sheet: &Sheet2D,
    mut clipped: Vec<ClippedPlacement>,
    min_usable_side: u32,
) -> (u64, u128) {
    if clipped.is_empty() {
        let area = u64::from(sheet.width) * u64::from(sheet.height);
        return (area, u128::from(area).pow(2));
    }
    clipped.sort_unstable_by_key(|p| p.x_lo);
    let ys = y_boundaries(sheet, &clipped);

    // Each column holds its physical left edge and current free height.
    // The zero-height sentinel at sheet.width closes the last run and stack.
    let mut columns = Vec::with_capacity(clipped.len() * 2 + 2);
    columns.extend([(0, 0_u32), (sheet.width, 0)]);
    for p in &clipped {
        columns.extend([(p.x_lo, 0), (p.x_hi, 0)]);
    }
    columns.sort_unstable();
    columns.dedup();

    let mut largest = 0;
    let mut sum_sq = 0_u128;
    let mut stack = Vec::with_capacity(columns.len());
    for band in ys.windows(2) {
        let (top, bottom) = (band[0], band[1]);
        let band_height = bottom - top;
        let mut active = clipped.iter().filter(|p| p.y_lo <= top && p.y_hi >= bottom).peekable();
        let mut occupied_until = 0;
        let mut free_start = None;
        for (x, height) in &mut columns {
            while let Some(p) = active.next_if(|p| p.x_lo == *x) {
                occupied_until = occupied_until.max(p.x_hi);
            }
            if *x < occupied_until || *x == sheet.width {
                *height = 0;
                // The canonical partition counts each maximal free run once
                // per band, even when adjacent bands have identical runs.
                if let Some(left) = free_start.take() {
                    let width = *x - left;
                    if width >= min_usable_side && band_height >= min_usable_side {
                        let area = u128::from(width) * u128::from(band_height);
                        sum_sq = sum_sq.saturating_add(area * area);
                    }
                }
            } else {
                free_start.get_or_insert(*x);
                *height = height.saturating_add(band_height);
            }
        }
        largest = largest.max(histogram_max(&columns, min_usable_side, &mut stack));
    }
    (largest, sum_sq)
}

#[derive(Debug, Clone, Copy)]
struct ClippedPlacement {
    x_lo: u32,
    x_hi: u32,
    y_lo: u32,
    y_hi: u32,
}

fn clipped_placements(sheet: &Sheet2D, placements: &[Placement2D]) -> Vec<ClippedPlacement> {
    placements
        .iter()
        .filter_map(|placement| {
            let x_lo = placement.x.min(sheet.width);
            let x_hi = placement.x.saturating_add(placement.width).min(sheet.width);
            let y_lo = placement.y.min(sheet.height);
            let y_hi = placement.y.saturating_add(placement.height).min(sheet.height);
            (x_lo < x_hi && y_lo < y_hi).then_some(ClippedPlacement { x_lo, x_hi, y_lo, y_hi })
        })
        .collect()
}

fn y_boundaries(sheet: &Sheet2D, placements: &[ClippedPlacement]) -> Vec<u32> {
    let mut ys: Vec<u32> = Vec::with_capacity(placements.len() * 2 + 2);
    ys.push(0);
    ys.push(sheet.height);
    for placement in placements {
        ys.push(placement.y_lo);
        ys.push(placement.y_hi);
    }
    ys.sort_unstable();
    ys.dedup();
    ys
}

/// Largest free rectangle ending at this band's bottom edge. A maximum
/// can be extended to placement or sheet edges on all sides. Its height
/// must equal the shortest column it spans and its width can extend to the
/// nearest shorter column on either side. Extension preserves side minima.
///
/// Increasing heights on the stack carry the earliest x still supporting
/// each height. A lower column closes taller spans and inherits their left
/// edge. Each entry is pushed and popped once, so a band takes O(p) time.
fn histogram_max(columns: &[(u32, u32)], min_side: u32, stack: &mut Vec<(u32, u32)>) -> u64 {
    let mut best = 0;
    for &(x, height) in columns {
        let mut start = x;
        while let Some(&(left, taller)) = stack.last()
            && taller > height
        {
            stack.pop();
            start = left;
            let width = x - left;
            if width >= min_side {
                best = best.max(u64::from(width) * u64::from(taller));
            }
        }
        // Equal heights share the existing, wider span. Lower heights still
        // accumulate in the histogram until they reach the threshold.
        if height > 0 && height >= min_side && stack.last().is_none_or(|&(_, h)| h < height) {
            stack.push((start, height));
        }
    }
    debug_assert!(stack.is_empty());
    best
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sheet(width: u32, height: u32) -> Sheet2D {
        Sheet2D {
            name: "s".to_string(),
            width,
            height,
            cost: 1.0,
            quantity: None,
            kerf: 0,
            edge_kerf_relief: false,
        }
    }

    fn place(x: u32, y: u32, width: u32, height: u32) -> Placement2D {
        Placement2D { name: "p".to_string(), x, y, width, height, rotated: false }
    }

    // Reference slab sweep for small sheets. Check every pair of y boundaries
    // and scan physical x units against the original, unclipped placements.
    // Only adjacent boundaries belong to the horizontal-strip partition.
    fn slab_metrics(s: &Sheet2D, parts: &[Placement2D], min_side: u32) -> (u64, u128) {
        let mut ys = vec![0, s.height];
        for p in parts {
            if p.x < s.width && p.y < s.height {
                ys.extend([p.y, s.height.min(p.y.saturating_add(p.height))]);
            }
        }
        ys.sort_unstable();
        ys.dedup();
        let (mut largest, mut sum) = (0, 0);
        for (i, &top) in ys.iter().enumerate() {
            for (offset, &bottom) in ys[i + 1..].iter().enumerate() {
                let height = bottom - top;
                let mut width = 0;
                for x in 0..=s.width {
                    let blocked = parts.iter().any(|p| {
                        p.x <= x
                            && x < p.x.saturating_add(p.width)
                            && p.y < bottom
                            && top < p.y.saturating_add(p.height)
                    });
                    if x < s.width && !blocked {
                        width += 1;
                        continue;
                    }
                    if width >= min_side && height >= min_side {
                        let area = u64::from(width) * u64::from(height);
                        largest = largest.max(area);
                        if offset == 0 {
                            sum += u128::from(area).pow(2);
                        }
                    }
                    width = 0;
                }
            }
        }
        (largest, sum)
    }

    #[test]
    fn histogram_matches_all_slab_pairs_on_nonuniform_grids() {
        for k in [0, 1] {
            let s = Sheet2D { kerf: k, edge_kerf_relief: k > 0, ..sheet(15 - 2 * k, 12 - 2 * k) };
            for mask in 0..512 {
                let mut parts = Vec::new();
                for (i, x) in [0, 4, 9, 15].windows(2).enumerate() {
                    for (j, y) in [0, 3, 5, 12].windows(2).enumerate() {
                        if mask & (1 << (i * 3 + j)) != 0 {
                            parts.push(place(x[0], y[0], x[1] - x[0] - k, y[1] - y[0] - k));
                        }
                    }
                }
                for min_side in 0..=13 {
                    assert_eq!(
                        usable_drop_metrics(&s, &parts, min_side),
                        slab_metrics(&s, &parts, min_side),
                        "kerf={k}, mask={mask}, min_side={min_side}"
                    );
                }
            }
        }
    }

    #[test]
    fn outside_relief_pieces_do_not_split_the_partition() {
        let s = Sheet2D { kerf: 2, edge_kerf_relief: true, ..sheet(10, 10) };
        let parts = [place(0, 0, 9, 9), place(11, 0, 1, 4), place(0, 11, 4, 1)];
        assert_eq!(usable_drop_metrics(&s, &parts, 0), (10, 181));
        let rects = parts.map(|p| Rect { x: p.x, y: p.y, width: p.width, height: p.height });
        assert_eq!(usable_drop_metrics_rects(&s, &rects, 0), (10, 181));
    }

    #[test]
    fn drop_metrics_scale_with_edges_instead_of_sheet_dimensions() {
        let side = 1 << 30;
        let s = sheet(side, side);
        let parts = [place(0, 0, side / 2, side)];
        assert_eq!(usable_drop_metrics(&s, &parts, side / 2), (1 << 59, 1 << 118));
    }

    #[test]
    fn empty_placements_make_the_whole_sheet_one_drop() {
        // 10×10 sheet, no placements -> single 10×10 drop.
        //   largest = 100
        //   sum_sq  = 10000
        let s = sheet(10, 10);
        let (largest, sum_sq) = usable_drop_metrics(&s, &[], 0);
        assert_eq!(largest, 100);
        assert_eq!(sum_sq, 10_000);
    }

    #[test]
    fn full_sheet_placement_yields_zero_metrics() {
        // A single placement covering the full sheet leaves no drop.
        let s = sheet(10, 10);
        let (largest, sum_sq) = usable_drop_metrics(&s, &[place(0, 0, 10, 10)], 0);
        assert_eq!(largest, 0);
        assert_eq!(sum_sq, 0);
    }

    #[test]
    fn single_corner_placement_yields_l_shape_largest_and_partition_sum() {
        // 10×10 sheet with a 4×4 placement in the top-left corner.
        //
        // Free region is an L-shape. Maximal free rectangles:
        //   top-right strip:   x=4..10, y=0..10  -> 6×10 = 60
        //   bottom-left strip: x=0..10, y=4..10  -> 10×6 = 60
        // Largest MFR area = 60.
        //
        // Horizontal-strip disjoint partition (bands at y=0, 4, 10):
        //   band y=0..4: x free in [4..10] -> 6×4 = 24
        //   band y=4..10: x free in [0..10] -> 10×6 = 60
        // sum_sq = 24² + 60² = 576 + 3600 = 4176.
        let s = sheet(10, 10);
        let (largest, sum_sq) = usable_drop_metrics(&s, &[place(0, 0, 4, 4)], 0);
        assert_eq!(largest, 60);
        assert_eq!(sum_sq, 4_176);
    }

    #[test]
    fn two_placements_produce_multiple_drops() {
        // 10×10 sheet with two 3×3 placements at opposite corners
        // (top-left and bottom-right). Several MFRs; hand-compute the
        // horizontal-strip partition.
        //
        // Placements:
        //   a = (0,0) 3×3
        //   b = (7,7) 3×3
        //
        // y-band boundaries: 0, 3, 7, 10.
        //   band y=0..3: x free in [3..10] -> 7×3 = 21
        //   band y=3..7: x free in [0..10] -> 10×4 = 40
        //   band y=7..10: x free in [0..7]  -> 7×3 = 21
        // sum_sq = 21² + 40² + 21² = 441 + 1600 + 441 = 2482.
        //
        // Largest MFR: the middle band is 10×4 = 40 or there's a 7×7
        // rectangle spanning y=0..7, x=3..10. Check: that rectangle is
        // free (doesn't intersect either placement). 7×7 = 49 > 40.
        // Similarly x=0..7, y=3..10 is 7×7 = 49. Largest = 49.
        let s = sheet(10, 10);
        let placements = vec![place(0, 0, 3, 3), place(7, 7, 3, 3)];
        let (largest, sum_sq) = usable_drop_metrics(&s, &placements, 0);
        assert_eq!(largest, 49);
        assert_eq!(sum_sq, 2_482);
    }

    #[test]
    fn threshold_filters_strips_below_minimum_side() {
        // 20×10 sheet with two 9×10 placements separated by a 2-unit gap.
        //   a = (0,0)  9×10
        //   b = (11,0) 9×10
        // Free region: a 2×10 strip at x=9..11. That strip is the only
        // drop. Width 2 is below min_usable_side=3, so it contributes
        // zero.
        let s = sheet(20, 10);
        let placements = vec![place(0, 0, 9, 10), place(11, 0, 9, 10)];

        let (largest_unfiltered, sum_sq_unfiltered) = usable_drop_metrics(&s, &placements, 0);
        assert_eq!(largest_unfiltered, 20); // 2×10 strip
        assert_eq!(sum_sq_unfiltered, 400); // 20²

        let (largest_filtered, sum_sq_filtered) = usable_drop_metrics(&s, &placements, 3);
        assert_eq!(largest_filtered, 0);
        assert_eq!(sum_sq_filtered, 0);
    }

    #[test]
    fn sum_sq_strictly_increases_when_drops_merge() {
        // Two fragmented layouts covering the same total waste.
        //
        // Use a minimal setup:
        //   Sheet 6×2. Waste scenarios:
        //     A: placement (2,0) 2×2 -> two free strips: 2×2 at x=0..2 (area 4)
        //        and 2×2 at x=4..6 (area 4). sum_sq = 4² + 4² = 32.
        //     B: placement (0,0) 2×2 -> one free 4×2 strip. sum_sq = 8² = 64.
        //   Same waste area (8), merged wins on sum_sq.
        let s = sheet(6, 2);
        let (_, sum_sq_fragmented) = usable_drop_metrics(&s, &[place(2, 0, 2, 2)], 0);
        let (_, sum_sq_merged) = usable_drop_metrics(&s, &[place(0, 0, 2, 2)], 0);
        assert!(
            sum_sq_merged > sum_sq_fragmented,
            "merged layout should have higher sum_sq: merged={sum_sq_merged} fragmented={sum_sq_fragmented}"
        );
    }

    #[test]
    fn largest_drop_bounded_by_waste_area() {
        // Defensive invariant: largest drop must not exceed waste area.
        let s = sheet(10, 10);
        let placements = vec![place(0, 0, 3, 3), place(7, 7, 3, 3)];
        let (largest, _) = usable_drop_metrics(&s, &placements, 0);
        let used_area =
            placements.iter().map(|p| u64::from(p.width) * u64::from(p.height)).sum::<u64>();
        let sheet_area = u64::from(s.width) * u64::from(s.height);
        assert!(largest <= sheet_area - used_area);
    }

    #[test]
    fn sum_sq_bounded_by_waste_area_squared() {
        // Defensive invariant: sum_sq must not exceed waste_area squared.
        let s = sheet(10, 10);
        let placements = vec![place(2, 2, 6, 6)];
        let (_, sum_sq) = usable_drop_metrics(&s, &placements, 0);
        let used_area =
            placements.iter().map(|p| u128::from(p.width) * u128::from(p.height)).sum::<u128>();
        let sheet_area = u128::from(s.width) * u128::from(s.height);
        let waste_area = sheet_area - used_area;
        assert!(sum_sq <= waste_area * waste_area);
    }

    #[test]
    fn minimum_side_above_stock_short_side_rules_out_even_an_empty_drop() {
        assert_eq!(usable_drop_metrics_rects(&sheet(3, 10), &[], 4), (0, 0));
        assert_eq!(usable_drop_metrics_rects(&sheet(3, 10), &[], 3), (30, 900));
    }
}
