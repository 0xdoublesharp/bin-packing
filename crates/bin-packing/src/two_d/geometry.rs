//! Geometry checks and guillotine decomposition independent of machine operations.

use super::model::{Placement2D, Rect, SheetLayout2D, union_area};
use crate::{BinPackingError, Result};
use serde::{Deserialize, Serialize};

/// Axis along which a cut is made.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CutAxis {
    /// Vertical cut: the blade runs along the Y axis, separating regions by X.
    Vertical,
    /// Horizontal cut: the blade runs along the X axis, separating regions by Y.
    Horizontal,
}

impl SheetLayout2D {
    /// Verify geometry and return the effective extent including trailing relief.
    /// Serialized layouts omit stock kerf. This checks only the minimum clearance
    /// implied by overhang. It does not certify conformance to a particular stock.
    ///
    /// # Errors
    /// Rejects degenerate rectangles, overflow, overlap and impossible relief.
    pub fn checked_extent(&self) -> Result<(u32, u32)> {
        let name = &self.sheet_name;
        // Serialized layouts can bypass the solver. Validate endpoints before
        // doing coordinate arithmetic. Legacy edge relief can
        // extend the region but cannot increase an individual part's dimensions.
        if self.width == 0 || self.height == 0 {
            return Err(BinPackingError::InvalidInput(format!("empty sheet {name}")));
        }
        let mut region_w = self.width;
        let mut region_h = self.height;
        for p in &self.placements {
            let invalid = || {
                BinPackingError::InvalidInput(format!(
                    "invalid placement dimensions or endpoint on sheet {name} for `{}`",
                    p.name
                ))
            };
            if p.width == 0
                || p.height == 0
                || p.width > self.width
                || p.height > self.height
                || p.x >= self.width
                || p.y >= self.height
            {
                return Err(invalid());
            }
            region_w = region_w.max(p.x.checked_add(p.width).ok_or_else(invalid)?);
            region_h = region_h.max(p.y.checked_add(p.height).ok_or_else(invalid)?);
        }

        // A legacy layout omits kerf. Any overhang sets a minimum possible
        // kerf, which must fit the sheet and separate every pair of parts.
        let gap = (region_w - self.width).max(region_h - self.height);
        if (gap > 0 && self.placements.len() <= 1)
            || u64::from(gap) * 2 >= u64::from(self.width.min(self.height))
            || region_w.checked_add(gap).is_none()
            || region_h.checked_add(gap).is_none()
        {
            return Err(BinPackingError::InvalidInput(format!(
                "impossible edge relief on sheet {name}"
            )));
        }
        if self.placements.len() > 1 {
            let footprints: Vec<_> = self
                .placements
                .iter()
                .map(|p| Rect {
                    x: p.x,
                    y: p.y,
                    width: p.width.saturating_add(gap),
                    height: p.height.saturating_add(gap),
                })
                .collect();
            let total: u128 = footprints.iter().map(|r| u128::from(r.area())).sum();
            if u128::from(union_area(&footprints)) != total {
                return Err(BinPackingError::InvalidInput(format!(
                    "overlapping parts or missing kerf on sheet {name}"
                )));
            }
        }

        Ok((region_w, region_h))
    }
}

/// Return the preorder guillotine tree, or `None` when the rectangles
/// cannot be separated by through-cuts. An empty region is a leaf.
///
/// # Errors
/// Rejects zero dimensions, overflowing coordinates and parts outside the
/// supplied region. Overlapping placements cannot produce a tree.
pub fn slicing_tree(
    placements: &[Placement2D],
    width: u32,
    height: u32,
) -> Result<Option<Vec<CutTreeNode>>> {
    if width == 0
        || height == 0
        || placements.iter().any(|p| {
            p.width == 0
                || p.height == 0
                || u64::from(p.x) + u64::from(p.width) > u64::from(width)
                || u64::from(p.y) + u64::from(p.height) > u64::from(height)
        })
    {
        return Err(BinPackingError::InvalidSolution {
            reason: "invalid slicing region or placement".into(),
        });
    }
    Ok(reconstruct_cut_tree(placements, width, height, 0))
}

/// Nodes in preorder. An explicit work stack keeps both construction and
/// destruction safe for long strips, where every cut removes one piece.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum CutTreeNode {
    /// An empty region or an exact part.
    Leaf,
    /// A complete separation of a subregion.
    Split {
        /// Direction of the dividing line.
        axis: CutAxis,
        /// Absolute sheet coordinate of the split.
        position: u32,
    },
}

/// Test slicing on the full, kerf-padded footprints before the solver
/// removes their trailing margins to emit physical part dimensions.
pub(super) fn is_slicing(placements: &[Placement2D], width: u32, height: u32) -> bool {
    reconstruct_cut_tree(placements, width, height, 0).is_some()
}

/// Partition footprints in place. Only disjoint child slices stay
/// live, so scratch space is O(n). Each region takes O(k log k) worst case
/// for k parts. A row of n strips needs one sort and O(n) split work.
fn reconstruct_cut_tree(
    placements: &[Placement2D],
    width: u32,
    height: u32,
    kerf: u32,
) -> Option<Vec<CutTreeNode>> {
    // Pad physical parts on their high sides only. Extending the enclosing
    // region by the same distance preserves exact factory-edge fits.
    let mut parts: Vec<_> = placements
        .iter()
        .map(|p| Rect { x: p.x, y: p.y, width: p.width + kerf, height: p.height + kerf })
        .collect();
    let region = Rect { x: 0, y: 0, width: width + kerf, height: height + kerf };
    let mut pending = vec![(region, parts.as_mut_slice(), None)];
    let mut nodes = Vec::new();
    while let Some((region, inside, sorted)) = pending.pop() {
        if inside.is_empty()
            || (inside.len() == 1
                && inside[0].width == region.width
                && inside[0].height == region.height)
        {
            nodes.push(CutTreeNode::Leaf);
            continue;
        }
        let (axis, position, pivot) = first_cut(inside, region, CutAxis::Vertical, sorted)
            .or_else(|| first_cut(inside, region, CutAxis::Horizontal, Some(CutAxis::Vertical)))?;
        let (mut first, mut second) = (region, region);
        match axis {
            CutAxis::Vertical => {
                first.width = position - region.x;
                second.x = position;
                second.width -= first.width;
            }
            CutAxis::Horizontal => {
                first.height = position - region.y;
                second.y = position;
                second.height -= first.height;
            }
        }
        let (left, right) = inside.split_at_mut(pivot);
        nodes.push(CutTreeNode::Split { axis, position });
        pending.push((second, right, Some(axis)));
        pending.push((first, left, Some(axis)));
    }
    Some(nodes)
}

/// Find the earliest clear cut. Every edge strictly inside the first
/// connected run of overlapping projections crosses at least one part.
/// Touching endpoints are separable. A leading waste strip comes first.
fn first_cut(
    parts: &mut [Rect],
    region: Rect,
    axis: CutAxis,
    sorted: Option<CutAxis>,
) -> Option<(CutAxis, u32, usize)> {
    let (start, length) = match axis {
        CutAxis::Vertical => (region.x, region.width),
        CutAxis::Horizontal => (region.y, region.height),
    };
    let span = |p: &Rect| match axis {
        CutAxis::Vertical => (p.x, p.width),
        CutAxis::Horizontal => (p.y, p.height),
    };
    if sorted != Some(axis) {
        parts.sort_unstable_by_key(|p| span(p).0);
    }
    let (low, extent) = span(parts.first()?);
    if low > start {
        return Some((axis, low, 0));
    }
    let mut edge = low.saturating_add(extent);
    let mut pivot = 1;
    for part in &parts[1..] {
        let (low, extent) = span(part);
        if low >= edge {
            break;
        }
        edge = edge.max(low.saturating_add(extent));
        pivot += 1;
    }
    (edge < start.saturating_add(length)).then_some((axis, edge, pivot))
}

#[cfg(test)]
pub(super) fn assert_slicing(solution: &super::TwoDSolution) {
    for layout in &solution.layouts {
        let (w, h) = layout.checked_extent().expect("valid placement extent");
        assert!(is_slicing(&layout.placements, w, h));
    }
}

/// An externally supplied sheet with explicit stock and demand identity.
/// Placement labels are ignored. The source problem supplies all names and costs.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IndexedLayout2D {
    /// Source stock type.
    pub stock_index: usize,
    /// Source demand index and positioned rectangle for each part.
    pub placements: Vec<(usize, Placement2D)>,
}

/// Recompute ordinary material metrics for external layouts strictly inside
/// physical stock bounds (without edge-relief overhang). Unplaced rows are
/// grouped, so a large unfilled order is never expanded.
/// The output is sorted by used area then stock name as in the ordinary solver.
/// Each sheet is checked in O(n²) time, including pairwise clearances.
/// Guillotine compatibility checks geometric separation of blade-width
/// footprints and necessary trim clearances. A machine schedule still
/// needs a feasible order of cuts on the resulting workpieces.
///
/// # Errors
/// Rejects invalid input, inventory or demand overruns, illegal rotations,
/// out-of-stock placements, missing gaps and unrepresentable aggregate costs.
pub fn evaluate_layouts(
    problem: &super::TwoDProblem,
    layouts: Vec<IndexedLayout2D>,
    min_usable_side: u32,
) -> Result<super::TwoDSolution> {
    problem.validate_source(true)?;
    let invalid = |reason: &str| BinPackingError::InvalidSolution { reason: reason.into() };
    let mut remaining: Vec<_> = problem.demands.iter().map(|d| d.quantity).collect();
    let mut used = vec![0; problem.sheets.len()];
    let mut verified = Vec::with_capacity(layouts.len());
    let mut slicing = true;
    for layout in layouts {
        let index = layout.stock_index;
        let stock = problem.sheets.get(index).ok_or_else(|| invalid("unknown stock row"))?;
        used[index] += 1;
        if stock.quantity.is_some_and(|limit| used[index] > limit) {
            return Err(invalid("stock inventory exceeded"));
        }
        let mut parts: Vec<Placement2D> = Vec::with_capacity(layout.placements.len());
        for (row, mut p) in layout.placements {
            let demand = problem.demands.get(row).ok_or_else(|| invalid("unknown demand row"))?;
            remaining[row] =
                remaining[row].checked_sub(1).ok_or_else(|| invalid("excess demand copies"))?;
            let size = if p.rotated {
                (demand.height, demand.width)
            } else {
                (demand.width, demand.height)
            };
            if (p.width, p.height) != size
                || (p.rotated && !demand.can_rotate)
                || u64::from(p.x) + u64::from(p.width) > u64::from(stock.width)
                || u64::from(p.y) + u64::from(p.height) > u64::from(stock.height)
            {
                return Err(invalid("invalid dimensions, orientation or placement"));
            }
            let k = stock.kerf;
            let trimmable = |margin| stock.edge_kerf_relief || margin == 0 || margin >= k;
            slicing &= [p.x, p.y, stock.width - p.x - p.width, stock.height - p.y - p.height]
                .into_iter()
                .all(trimmable);
            for q in &parts {
                // A separating band consumes one kerf. Any material still
                // between the parts must admit at least one more trim.
                let gaps = [
                    q.x.checked_sub(p.x + p.width),
                    p.x.checked_sub(q.x + q.width),
                    q.y.checked_sub(p.y + p.height),
                    p.y.checked_sub(q.y + q.height),
                ];
                let mut margins = gaps.into_iter().flatten().filter_map(|gap| gap.checked_sub(k));
                let Some(first) = margins.next() else {
                    return Err(invalid("overlapping placements or insufficient clearance"));
                };
                slicing &= trimmable(first) || margins.any(trimmable);
            }
            p.name.clone_from(&demand.name);
            parts.push(p);
        }
        if slicing {
            slicing = reconstruct_cut_tree(&parts, stock.width, stock.height, stock.kerf).is_some();
        }
        verified.push((index, parts));
    }
    let mut solution = super::TwoDSolution::from_layouts(
        "external",
        slicing,
        &problem.sheets,
        verified,
        Vec::new(),
        super::SolverMetrics2D { iterations: 0, explored_states: 0, notes: Vec::new() },
        min_usable_side,
    )?;
    solution.unplaced = problem
        .demands
        .iter()
        .zip(remaining)
        .filter(|&(_, n)| n != 0)
        .map(|(d, quantity)| super::RectDemand2D { quantity, ..d.clone() })
        .collect();
    solution.unplaced.sort_by_key(|d| std::cmp::Reverse(u64::from(d.width) * u64::from(d.height)));
    Ok(solution)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::two_d::{RectDemand2D, Sheet2D, TwoDProblem};

    fn part(x: u32) -> Placement2D {
        Placement2D { name: "label".into(), x, y: 0, width: 4, height: 4, rotated: false }
    }

    #[test]
    fn tree_rejects_overflow_and_distinguishes_overlap_from_a_split() {
        assert!(slicing_tree(&[part(u32::MAX)], u32::MAX, 4).is_err());
        assert!(matches!(slicing_tree(&[part(0), part(3)], 8, 4), Ok(None)));
        assert_eq!(
            slicing_tree(&[part(0), part(4)], 8, 4).expect("valid geometry"),
            Some(vec![
                CutTreeNode::Split { axis: CutAxis::Vertical, position: 4 },
                CutTreeNode::Leaf,
                CutTreeNode::Leaf,
            ])
        );
    }

    #[test]
    fn deserialized_extents_reject_bad_parts_overlap_and_unrepresentable_relief() {
        let layout = |width, height, placements| SheetLayout2D {
            width,
            height,
            placements,
            sheet_name: "sheet".into(),
            cost: 1.,
            used_area: 0,
            waste_area: 0,
            kerf_area: 0,
            largest_usable_drop_area: 0,
            sum_sq_usable_drop_areas: 0,
        };
        for (w, h, p) in [
            (0, 8, part(0)),
            (8, 0, part(0)),
            (3, 8, part(0)),
            (8, 3, part(0)),
            (8, 8, Placement2D { width: 0, ..part(0) }),
            (8, 8, Placement2D { height: 0, ..part(0) }),
            (8, 8, part(8)),
            (8, 8, Placement2D { y: 8, ..part(0) }),
            (8, 8, part(5)),
        ] {
            assert!(layout(w, h, vec![p.clone()]).checked_extent().is_err());
            assert!(slicing_tree(&[p], w, h).is_err());
        }
        assert!(
            layout(u32::MAX, 8, vec![part(0), Placement2D { y: 5, ..part(0) }])
                .checked_extent()
                .is_err()
        );
        assert!(layout(8, u32::MAX, vec![part(0), part(5)]).checked_extent().is_err());
        // A two-unit overhang would require a blade at least half the short side.
        assert!(layout(8, 4, vec![part(0), part(6)]).checked_extent().is_err());
        assert!(
            layout(8, 8, vec![part(0), Placement2D { x: 8, width: 1, ..part(0) }])
                .checked_extent()
                .is_err()
        );
        assert!(
            layout(8, 8, vec![part(0), Placement2D { y: 8, height: 1, ..part(0) }])
                .checked_extent()
                .is_err()
        );
        assert_eq!(
            layout(8, 8, vec![part(0), part(5)]).checked_extent().expect("one unit of relief"),
            (9, 8)
        );
        for overlap in [part(3), Placement2D { y: 5, ..part(0) }] {
            let mut p = part(0);
            if overlap.y > 0 {
                p.y = 1;
            }
            assert!(layout(8, 8, vec![p, overlap]).checked_extent().is_err());
        }
    }

    #[test]
    fn external_geometry_enforces_inventory_and_recomputes_material_metrics() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "s".into(),
                width: 9,
                height: 4,
                cost: 2.,
                quantity: Some(1),
                kerf: 1,
                edge_kerf_relief: false,
            }],
            demands: vec![RectDemand2D {
                name: "a".into(),
                width: 4,
                height: 4,
                quantity: 3,
                can_rotate: false,
            }],
        };
        let layout =
            IndexedLayout2D { stock_index: 0, placements: vec![(0, part(0)), (0, part(5))] };
        let run = |layouts| evaluate_layouts(&problem, layouts, 1);
        let result = run(vec![layout.clone()]).expect("valid partial order");
        assert_eq!(result.layouts[0].placements[0].name, "a");
        assert_eq!(result.total_waste_area, 4);
        assert_eq!(result.total_cost, 2.);
        assert_eq!(result.unplaced[0].quantity, 1);
        assert!(run(vec![layout.clone(), layout.clone()]).is_err());
        for (row, p) in [
            (0, part(4)),
            (1, part(5)),
            (0, part(6)),
            (0, Placement2D { width: 3, ..part(5) }),
            (0, Placement2D { y: 1, ..part(5) }),
            (0, Placement2D { rotated: true, ..part(5) }),
        ] {
            assert!(
                run(vec![IndexedLayout2D {
                    stock_index: 0,
                    placements: vec![(0, part(0)), (row, p)]
                }])
                .is_err()
            );
        }
    }

    #[test]
    fn external_slicing_requires_room_for_a_whole_kerf_between_groups() {
        // Each pair clears a two-unit blade, but the only vertical corridor
        // between the left and right groups is one unit wide.
        let placements: Vec<_> = [(0, 0, 4, 4), (6, 0, 4, 6), (5, 8, 5, 4), (0, 6, 3, 6)]
            .into_iter()
            .enumerate()
            .map(|(i, (x, y, width, height))| (i, Placement2D { x, y, width, height, ..part(x) }))
            .collect();
        for edge_kerf_relief in [false, true] {
            for kerf in 0..=2 {
                let problem = TwoDProblem {
                    sheets: vec![Sheet2D {
                        name: "s".into(),
                        width: 10,
                        height: 12,
                        cost: 1.,
                        quantity: Some(1),
                        kerf,
                        edge_kerf_relief,
                    }],
                    demands: placements
                        .iter()
                        .map(|(i, p)| RectDemand2D {
                            name: i.to_string(),
                            width: p.width,
                            height: p.height,
                            quantity: 1,
                            can_rotate: false,
                        })
                        .collect(),
                };
                let layouts =
                    vec![IndexedLayout2D { stock_index: 0, placements: placements.clone() }];
                let result = evaluate_layouts(&problem, layouts, 1).expect("legal clearances");
                assert_eq!(result.guillotine, kerf <= 1);
                assert_eq!(result.layouts[0].placements[0].width, 4);
                assert_eq!(result.total_waste_area, 42);
            }
        }
    }

    #[test]
    fn partial_layouts_rank_missing_copies_across_grouped_rows() {
        let demand = |name: &str, width, quantity| RectDemand2D {
            name: name.into(),
            width,
            height: 4,
            quantity,
            can_rotate: false,
        };
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "s".into(),
                width: 16,
                height: 4,
                cost: 1.,
                quantity: Some(1),
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![demand("a", 4, 4), demand("b", 8, 1), demand("c", 8, 1)],
        };
        let layout = |placements| {
            evaluate_layouts(&problem, vec![IndexedLayout2D { stock_index: 0, placements }], 1)
                .expect("valid partial layout")
        };
        let four = layout((0..4).map(|i| (0, part(i * 4))).collect());
        let two = layout(vec![
            (1, Placement2D { width: 8, ..part(0) }),
            (2, Placement2D { width: 8, ..part(8) }),
        ]);
        assert_eq!(two.unplaced[0].quantity, 4);
        assert!(four.is_better_than(&two));
        assert!(!two.is_better_than(&four));
    }
}
