//! Kerf-area accounting for finished 2D layouts.
//!
//! Given a sheet and its placements, computes the total area consumed by
//! kerf lines. Algorithms produce placements that satisfy the edge-gap
//! constraint (placements are separated by at least `kerf` along every
//! shared edge), so the accounting scans gaps between adjacent placements
//! and measures the union of their cut bands on unused sheet material.

use super::geometry::CutAxis;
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
    if sheet.kerf == 0 || placements.len() < 2 {
        return 0;
    }

    let mut regions = cut_bands(sheet, placements);
    if regions.is_empty() {
        return 0;
    }

    // A convex hull can bridge a different part. Measuring |cuts ∪ parts|
    // minus the disjoint parts excludes these bridges as well as crossings.
    regions.reserve(placements.len());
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

#[derive(Clone, Copy)]
struct SpanHull {
    lo: u32,
    hi: u32,
}

struct Edge {
    start: u32,
    span: SpanHull,
    after: bool,
}

fn cut_bands(sheet: &Sheet2D, placements: &[Placement2D]) -> Vec<Rect> {
    let mut edges = Vec::with_capacity(2 * placements.len());
    let mut bands = Vec::new();
    for axis in [CutAxis::Vertical, CutAxis::Horizontal] {
        edges.clear();
        for p in placements {
            let right = p.x.saturating_add(p.width).min(sheet.width);
            let bottom = p.y.saturating_add(p.height).min(sheet.height);
            let (near, far, span) = match axis {
                CutAxis::Vertical => (p.x, right, SpanHull { lo: p.y, hi: bottom }),
                CutAxis::Horizontal => (p.y, bottom, SpanHull { lo: p.x, hi: right }),
            };
            // A part beyond a relieved edge can have an empty projection on
            // one axis and still mark a cut on the other.
            if span.lo >= span.hi {
                continue;
            }
            // Key both sides by the start of the gap. Checked subtraction
            // matches exactly the pairs where far + kerf fits and equals near.
            edges.push(Edge { start: far, span, after: false });
            if let Some(start) = near.checked_sub(sheet.kerf) {
                edges.push(Edge { start, span, after: true });
            }
        }

        edges.sort_unstable_by_key(|e| e.start);
        for group in edges.chunk_by(|a, b| a.start == b.start) {
            if group.len() < 2 {
                continue;
            }
            // An absent side leaves its upper endpoint at zero, so the
            // intersection is empty even for several edges on the same side.
            let mut hulls = [SpanHull { lo: u32::MAX, hi: 0 }; 2];
            for edge in group {
                let hull = &mut hulls[usize::from(edge.after)];
                hull.lo = hull.lo.min(edge.span.lo);
                hull.hi = hull.hi.max(edge.span.hi);
            }
            let [before, after] = hulls;
            let lo = before.lo.max(after.lo);
            let length = before.hi.min(after.hi).saturating_sub(lo);
            if length == 0 {
                continue;
            }
            let start = group[0].start;
            bands.push(match axis {
                CutAxis::Vertical => Rect {
                    x: start,
                    y: lo,
                    width: sheet.kerf.min(sheet.width.saturating_sub(start)),
                    height: length,
                },
                CutAxis::Horizontal => Rect {
                    x: lo,
                    y: start,
                    width: length,
                    height: sheet.kerf.min(sheet.height.saturating_sub(start)),
                },
            });
        }
    }
    bands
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
    fn repeated_edges_keep_band_order_and_exclude_bridged_parts() {
        let stock = sheet(12, 14, 2);
        let mut parts = [
            place(0, 0, 2, 2),
            place(4, 0, 3, 2),
            place(9, 0, 3, 2),
            place(0, 4, 12, 4),
            place(0, 12, 2, 2),
            place(4, 12, 3, 2),
            place(9, 12, 3, 2),
        ];
        let expected = [
            Rect { x: 2, y: 0, width: 2, height: 14 },
            Rect { x: 7, y: 0, width: 2, height: 14 },
            Rect { x: 0, y: 2, width: 12, height: 2 },
        ];
        for _ in 0..parts.len() {
            assert_eq!(cut_bands(&stock, &parts), expected);
            // The two vertical hulls bridge four occupied rows each.
            // The horizontal strip adds 24 minus two 2x2 crossings.
            assert_eq!(kerf_area_for_layout(&stock, &parts), 2 * 2 * (14 - 4) + 24 - 8);
            parts.rotate_left(1);
        }
    }

    #[test]
    fn checked_gap_keys_do_not_wrap_at_coordinate_limits() {
        let max = u32::MAX;
        let stock = sheet(max, 10, 3);
        // The final right edge at MAX-1 must not match the left edge at 1.
        let parts = [place(1, 0, 2, 10), place(max - 12, 1, 4, 8), place(max - 5, 2, 4, 5)];
        assert_eq!(cut_bands(&stock, &parts), [Rect { x: max - 8, y: 2, width: 3, height: 5 }]);
        assert_eq!(kerf_area_for_layout(&stock, &parts), 15);

        // A gap ending exactly at MAX still matches a relieved trailing part.
        let mut relieved = stock;
        relieved.edge_kerf_relief = true;
        let parts = [place(max - 7, 1, 4, 4), place(max, 2, 2, 3)];
        assert_eq!(kerf_area_for_layout(&relieved, &parts), 9);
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
