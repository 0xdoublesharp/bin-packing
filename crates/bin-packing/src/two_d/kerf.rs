//! Kerf-area accounting for finished 2D layouts.
//!
//! Given a sheet and its placements, computes the total area consumed by
//! kerf lines. Algorithms produce placements that satisfy the edge-gap
//! constraint (placements are separated by at least `kerf` along every
//! shared edge), so the accounting scans gaps between adjacent placements
//! and measures the union of their cut bands on unused sheet material.

use std::collections::BTreeMap;

use super::model::{Placement2D, Rect, Sheet2D, union_area};

/// Total area lost to kerf lines on a single sheet.
///
/// The accounting rule (D7, "cut-line model"): for each distinct kerf band
/// — a strip of width `kerf` between two groups of placements separated
/// by exactly `kerf` along one axis — the covered length along the
/// perpendicular axis is the intersection of the convex hulls of the two
/// groups' perpendicular spans. Clip bands to the sheet, count crossings
/// once, and exclude material occupied by parts. Boundary edges do
/// not consume kerf (the factory edge is not a cut).
///
/// Returns `0` when `sheet.kerf == 0` or when there are fewer than two
/// placements on the sheet. O(n log n) time and O(n) space to collect
/// at most 2n cut bands and measure their union with the parts.
pub(crate) fn kerf_area_for_layout(sheet: &Sheet2D, placements: &[Placement2D]) -> u64 {
    let kerf = sheet.kerf;
    if kerf == 0 || placements.len() < 2 {
        return 0;
    }

    // For each edge coordinate, track the convex hull of spans on the
    // perpendicular axis. A vertical band at x = gap_start..gap_start+kerf
    // exists when some placement has its right edge at gap_start and some
    // placement has its left edge at gap_start + kerf. Horizontal bands use
    // bottom/top edges analogously.
    let mut left_edges: BTreeMap<u32, SpanHull> = BTreeMap::new();
    let mut right_edges: BTreeMap<u32, SpanHull> = BTreeMap::new();
    let mut top_edges: BTreeMap<u32, SpanHull> = BTreeMap::new();
    let mut bottom_edges: BTreeMap<u32, SpanHull> = BTreeMap::new();

    for placement in placements {
        let right = placement.x.saturating_add(placement.width).min(sheet.width);
        let bottom = placement.y.saturating_add(placement.height).min(sheet.height);

        include_span(&mut left_edges, placement.x, placement.y, bottom);
        include_span(&mut right_edges, right, placement.y, bottom);
        include_span(&mut top_edges, placement.y, placement.x, right);
        include_span(&mut bottom_edges, bottom, placement.x, right);
    }

    let mut regions = Vec::new();
    for (x, y, height) in bands(&right_edges, &left_edges, kerf) {
        regions.push(Rect { x, y, width: kerf.min(sheet.width.saturating_sub(x)), height });
    }
    for (y, x, width) in bands(&bottom_edges, &top_edges, kerf) {
        regions.push(Rect { x, y, width, height: kerf.min(sheet.height.saturating_sub(y)) });
    }
    if regions.is_empty() {
        return 0;
    }

    // A convex hull can bridge a different part. Measuring |cuts ∪ parts|
    // minus the disjoint parts excludes these bridges as well as crossings.
    let mut used = 0;
    for part in placements {
        let rect = Rect {
            x: part.x,
            y: part.y,
            width: part.width.min(sheet.width.saturating_sub(part.x)),
            height: part.height.min(sheet.height.saturating_sub(part.y)),
        };
        used += rect.area();
        regions.push(rect);
    }
    union_area(&regions).saturating_sub(used)
}

#[derive(Debug, Clone, Copy)]
struct SpanHull {
    lo: u32,
    hi: u32,
}

impl SpanHull {
    fn include(&mut self, lo: u32, hi: u32) {
        self.lo = self.lo.min(lo);
        self.hi = self.hi.max(hi);
    }
}

fn include_span(edges: &mut BTreeMap<u32, SpanHull>, edge: u32, lo: u32, hi: u32) {
    // Edge relief can put the entire part past one boundary. Ignore its
    // empty clipped span on this axis. Its other span can still mark a
    // cut that starts inside the sheet and runs out through that edge.
    if lo >= hi {
        return;
    }
    edges.entry(edge).and_modify(|span| span.include(lo, hi)).or_insert(SpanHull { lo, hi });
}

fn bands<'a>(
    earlier_edges: &'a BTreeMap<u32, SpanHull>,
    later_edges: &'a BTreeMap<u32, SpanHull>,
    kerf: u32,
) -> impl Iterator<Item = (u32, u32, u32)> + 'a {
    earlier_edges.iter().filter_map(move |(&start, earlier)| {
        let later = later_edges.get(&start.checked_add(kerf)?)?;
        let lo = earlier.lo.max(later.lo);
        let length = earlier.hi.min(later.hi).saturating_sub(lo);
        (length > 0).then_some((start, lo, length))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sheet(width: u32, height: u32, kerf: u32) -> Sheet2D {
        Sheet2D {
            name: "s".to_string(),
            width,
            height,
            cost: 1.0,
            quantity: None,
            kerf,
            edge_kerf_relief: false,
        }
    }

    fn place(x: u32, y: u32, width: u32, height: u32) -> Placement2D {
        Placement2D { name: "p".to_string(), x, y, width, height, rotated: false }
    }

    #[test]
    fn zero_kerf_has_zero_area() {
        let s = sheet(10, 10, 0);
        let placements = vec![place(0, 0, 5, 10), place(5, 0, 5, 10)];
        assert_eq!(kerf_area_for_layout(&s, &placements), 0);
    }

    #[test]
    fn single_placement_has_zero_kerf() {
        let s = sheet(10, 10, 2);
        let placements = vec![place(0, 0, 10, 10)];
        assert_eq!(kerf_area_for_layout(&s, &placements), 0);
    }

    #[test]
    fn horizontally_adjacent_pair_consumes_one_kerf_line() {
        // Two 4x10 placements with a kerf=2 gap between them in a 10x10
        // sheet. Left placement at x=0..4, right placement at x=6..10.
        // Kerf rectangle spans x=4..6, y=0..10 → area 2 * 10 = 20.
        let s = sheet(10, 10, 2);
        let placements = vec![place(0, 0, 4, 10), place(6, 0, 4, 10)];
        assert_eq!(kerf_area_for_layout(&s, &placements), 20);
    }

    #[test]
    fn vertically_adjacent_pair_consumes_one_kerf_line() {
        // Top 10x4, bottom 10x4 with a kerf=1 gap in a 10x10 sheet.
        let s = sheet(10, 10, 1);
        let placements = vec![place(0, 0, 10, 4), place(0, 5, 10, 4)];
        assert_eq!(kerf_area_for_layout(&s, &placements), 10);
    }

    #[test]
    fn partial_overlap_uses_overlap_length_not_full_edge() {
        // Left placement 4x10 at (0,0). Right placement 4x6 at (6, 2).
        // Shared x-gap is at x=4..6. Overlap along y: max(0,2)..min(10,8) = 2..8 → 6.
        // Kerf area = 2 * 6 = 12.
        let s = sheet(10, 10, 2);
        let placements = vec![place(0, 0, 4, 10), place(6, 2, 4, 6)];
        assert_eq!(kerf_area_for_layout(&s, &placements), 12);
    }

    #[test]
    fn non_adjacent_pair_contributes_nothing() {
        // Two placements with a larger-than-kerf gap. No shared edge, so
        // no kerf line.
        let s = sheet(20, 10, 2);
        let placements = vec![place(0, 0, 4, 10), place(10, 0, 4, 10)];
        assert_eq!(kerf_area_for_layout(&s, &placements), 0);
    }

    #[test]
    fn boundary_flush_placement_does_not_count_against_sheet_edge() {
        // A single placement flush against the left edge contributes no
        // kerf (D3: factory edge is not a cut).
        let s = sheet(10, 10, 2);
        let placements = vec![place(0, 0, 4, 10)];
        assert_eq!(kerf_area_for_layout(&s, &placements), 0);
    }

    #[test]
    fn three_placements_share_two_kerf_lines() {
        // Three 2x10 placements at x=0, x=4, x=8 with kerf=2 in a 10x10
        // sheet. Two kerf lines (x=2..4 and x=6..8), each 2 * 10 = 20,
        // total 40.
        let s = sheet(10, 10, 2);
        let placements = vec![place(0, 0, 2, 10), place(4, 0, 2, 10), place(8, 0, 2, 10)];
        assert_eq!(kerf_area_for_layout(&s, &placements), 40);
    }

    #[test]
    fn crossing_bands_charge_only_physical_waste() {
        let placements =
            [place(0, 0, 4, 4), place(6, 0, 4, 4), place(0, 6, 4, 4), place(6, 6, 4, 4)];
        // Two 2x10 strips intersect in 2x2. An extra empty margin must
        // not hide double counting by merely clipping to total waste.
        assert_eq!(kerf_area_for_layout(&sheet(14, 14, 2), &placements), 36);
        assert_eq!(kerf_area_for_layout(&sheet(10, 10, 2), &placements), 36);
        let mut relieved = sheet(9, 9, 2);
        relieved.edge_kerf_relief = true;
        assert_eq!(kerf_area_for_layout(&relieved, &placements), 32);
    }

    #[test]
    fn relief_discards_empty_spans_but_retains_the_cut_to_the_trailing_part() {
        let mut stock = sheet(10, 10, 2);
        stock.edge_kerf_relief = true;
        for (middle_width, trailing_x, expected) in [(3, 11, 30), (2, 10, 32)] {
            let parts = [
                place(0, 0, 4, 4),
                place(6, 0, middle_width, 4),
                place(trailing_x, 0, 1, 4),
                place(0, 6, 10, 4),
            ];
            // At x=11 the last cut removes only x=9..10. The horizontal
            // band spans x=0..9, giving 2*4 + 1*4 + 9*2 = 30.
            assert_eq!(kerf_area_for_layout(&stock, &parts), expected);
            let transposed = parts.map(|p| place(p.y, p.x, p.height, p.width));
            assert_eq!(kerf_area_for_layout(&stock, &transposed), expected);
        }
    }

    #[test]
    fn shelf_solver_charges_only_the_on_sheet_portion_of_relief_cuts() {
        use crate::two_d::{RectDemand2D, TwoDAlgorithm, TwoDOptions, TwoDProblem, solve_2d};

        let mut stock = sheet(10, 10, 2);
        stock.edge_kerf_relief = true;
        let demands = [10, 5, 4]
            .into_iter()
            .map(|width| RectDemand2D {
                name: width.to_string(),
                width,
                height: 4,
                quantity: 1,
                can_rotate: false,
            })
            .collect();
        let result = solve_2d(
            TwoDProblem { sheets: vec![stock], demands },
            TwoDOptions {
                algorithm: TwoDAlgorithm::FirstFitDecreasingHeight,
                ..Default::default()
            },
        )
        .expect("shelf packing with relief");
        assert_eq!(result.sheet_count, 1);
        assert!(result.unplaced.is_empty());
        // The 4x4 part starts on-sheet at x=7 (< 10) and overhangs by 1 to x=11.
        // The horizontal kerf at y=4..6 is clipped to x=0..10 (area 20) and the
        // vertical kerf at x=5..7, y=6..10 has area 8, for total kerf area 28.
        assert!(result.layouts[0].placements.iter().any(|p| p.x == 7 && p.x + p.width == 11));
        assert_eq!(result.layouts[0].kerf_area, 28);
        assert_eq!(result.total_kerf_area, 28);
    }

    #[test]
    fn t_intersection_counts_each_shared_edge_once() {
        // T-intersection: one full-width placement on top, two half-width
        // placements below it. Kerf=1 in a 10x10 sheet.
        //
        //   top: x=0..10, y=0..4
        //   bottom_left:  x=0..4, y=5..10
        //   bottom_right: x=5..10, y=5..10
        //
        // Horizontal kerf line at y=4..5: spans full width 10 → area 10.
        // Vertical kerf line at x=4..5, y=5..10: height 5 → area 5.
        // Total = 15.
        let s = sheet(10, 10, 1);
        let placements = vec![place(0, 0, 10, 4), place(0, 5, 4, 5), place(5, 5, 5, 5)];
        assert_eq!(kerf_area_for_layout(&s, &placements), 15);
    }
}
