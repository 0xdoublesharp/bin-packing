//! Directional clearances for rectangular stock. Neighbours share the wider
//! facing clearance. The physical stock kerf remains a separate lower bound.
use super::{
    IndexedSolution2D, Placement2D, Sheet2D, TwoDProblem,
    candidates::{index_names, restore_indices},
    geometry::{IndexedLayout2D, evaluate_layouts},
};
use crate::{BinPackingError, Result};
use serde::{Deserialize, Serialize};

/// Minimum part-to-part distances on the four edges of an unrotated part.
/// The fields rotate clockwise with the part. Sheet borders are not inflated.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Clearance2D {
    /// Distance to a neighbour on the left.
    pub left: u32,
    /// Distance to a neighbour on the right.
    pub right: u32,
    /// Distance above.
    pub top: u32,
    /// Distance below.
    pub bottom: u32,
}
impl Clearance2D {
    /// Same clearance on all sides.
    pub const fn uniform(gap: u32) -> Self {
        Self { left: gap, right: gap, top: gap, bottom: gap }
    }
    fn turn(self, rotated: bool) -> Self {
        if rotated {
            Self { left: self.bottom, right: self.top, top: self.left, bottom: self.right }
        } else {
            self
        }
    }
}

/// Verify a pair independently of its construction, using widened end points.
pub fn separated(
    a: &Placement2D,
    ca: Clearance2D,
    b: &Placement2D,
    cb: Clearance2D,
    kerf: u32,
) -> bool {
    let ca = ca.turn(a.rotated);
    let cb = cb.turn(b.rotated);
    let before = |x: u32, w: u32, gap: u32, y: u32| {
        u64::from(x) + u64::from(w) + u64::from(gap.max(kerf)) <= u64::from(y)
    };
    before(a.x, a.width, ca.right.max(cb.left), b.x)
        || before(b.x, b.width, cb.right.max(ca.left), a.x)
        || before(a.y, a.height, ca.bottom.max(cb.top), b.y)
        || before(b.y, b.height, cb.bottom.max(ca.top), a.y)
}

// For each candidate row, project incompatible neighbours on the x axis.
// Sweep their sorted forbidden intervals rather than testing every (x,y) pair.
fn place(
    stock: &Sheet2D,
    previous: &[(usize, Placement2D)],
    gaps: &[Clearance2D],
    row: usize,
    mut p: Placement2D,
    budget: &mut usize,
) -> Option<Placement2D> {
    let max_x = stock.width.checked_sub(p.width)?;
    let max_y = stock.height.checked_sub(p.height)?;
    let gap = gaps[row].turn(p.rotated);
    let others: Vec<_> = previous.iter().map(|(id, q)| (q, gaps[*id].turn(q.rotated))).collect();
    let mut rows = vec![0];
    for &(q, c) in &others {
        let y = q.y.saturating_add(q.height).saturating_add(stock.kerf.max(c.bottom).max(gap.top));
        if y <= max_y {
            rows.push(y);
        }
    }
    rows.sort_unstable();
    rows.dedup();
    let mut blocked = Vec::new();
    for y in rows {
        if *budget <= others.len() {
            *budget = 0;
            return None;
        }
        *budget -= 1 + others.len();
        blocked.clear();
        for &(q, c) in &others {
            if y.saturating_add(p.height).saturating_add(stock.kerf.max(gap.bottom).max(c.top))
                <= q.y
                || q.y
                    .saturating_add(q.height)
                    .saturating_add(stock.kerf.max(c.bottom).max(gap.top))
                    <= y
            {
                continue;
            }
            let lo =
                q.x.saturating_add(1)
                    .saturating_sub(p.width)
                    .saturating_sub(stock.kerf.max(c.left).max(gap.right));
            let hi =
                q.x.saturating_add(q.width).saturating_add(stock.kerf.max(c.right).max(gap.left));
            blocked.push((lo, hi));
        }
        blocked.sort_unstable();
        let mut x = 0;
        for &(lo, hi) in &blocked {
            if x < lo {
                break;
            }
            x = x.max(hi);
        }
        if x <= max_x {
            p.x = x;
            p.y = y;
            return Some(p);
        }
    }
    None
}

/// Bounded bottom-left construction with one clearance per source row.
/// Returns only complete orders. A miss or exhausted sweep budget returns
/// None and does not prove infeasibility. Material accounting uses stock kerf.
///
/// # Errors
/// Rejects invalid orders, more than 512 parts, 64 rows, 32 stock types,
/// misaligned clearance tables and invalid or unrepresentable layouts.
pub fn solve_2d_spaced(
    problem: &TwoDProblem,
    gaps: &[Clearance2D],
    min_usable_side: u32,
) -> Result<Option<IndexedSolution2D>> {
    sweep(problem, gaps, min_usable_side, 4_000_000)
}

fn sweep(
    problem: &TwoDProblem,
    gaps: &[Clearance2D],
    min_usable_side: u32,
    mut budget: usize,
) -> Result<Option<IndexedSolution2D>> {
    problem.validate_source(true)?;
    if gaps.len() != problem.demands.len()
        || gaps.len() > 64
        || problem.sheets.len() > 32
        || problem.demands.iter().map(|d| d.quantity).sum::<usize>() > 512
    {
        return Err(BinPackingError::InvalidConstraint {
            field: "clearances".into(),
            reason: "expected one per demand, at most 64 rows, 512 parts and 32 stocks".into(),
        });
    }
    let mut rows: Vec<_> = problem
        .demands
        .iter()
        .enumerate()
        .flat_map(|(i, d)| std::iter::repeat_n(i, d.quantity))
        .collect();
    rows.sort_by_key(|&i| {
        let d = &problem.demands[i];
        let g = gaps[i];
        std::cmp::Reverse((
            d.width.max(d.height),
            g.left.max(g.right).max(g.top).max(g.bottom),
            u64::from(d.width) * u64::from(d.height),
        ))
    });
    let mut layouts: Vec<IndexedLayout2D> = Vec::new();
    let mut stock_order: Vec<_> = (0..problem.sheets.len()).collect();
    stock_order.sort_by(|&i, &j| problem.sheets[i].cost.total_cmp(&problem.sheets[j].cost));
    let mut used = vec![0; problem.sheets.len()];
    for row in rows {
        let d = &problem.demands[row];
        let mut best = None;
        for index in 0..layouts.len() + stock_order.len() {
            let (id, placed) = if let Some(layout) = layouts.get(index) {
                (layout.stock_index, layout.placements.as_slice())
            } else {
                (stock_order[index - layouts.len()], &[][..])
            };
            let stock = &problem.sheets[id];
            if placed.is_empty() && stock.quantity.is_some_and(|limit| used[id] >= limit) {
                continue;
            }
            for rotated in [false, true] {
                if budget == 0 {
                    return Ok(None);
                }
                if rotated
                    && (!d.can_rotate || d.width == d.height && gaps[row].turn(true) == gaps[row])
                {
                    continue;
                }
                let (width, height) =
                    if rotated { (d.height, d.width) } else { (d.width, d.height) };
                let p = Placement2D { x: 0, y: 0, width, height, name: String::new(), rotated };
                if let Some(p) = place(stock, placed, gaps, row, p, &mut budget)
                    && best.as_ref().is_none_or(|(_, _, b): &(usize, usize, Placement2D)| {
                        (p.y, p.x, p.height) < (b.y, b.x, b.height)
                    })
                {
                    best = Some((index, id, p));
                }
            }
            if best.is_some() {
                break;
            }
        }
        let Some((index, id, p)) = best else { return Ok(None) };
        if index >= layouts.len() {
            used[id] += 1;
            layouts.push(IndexedLayout2D { stock_index: id, placements: Vec::new() });
        }
        let selected = index.min(layouts.len() - 1);
        let layout = &mut layouts[selected];
        if layout
            .placements
            .iter()
            .any(|(other, q)| !separated(&p, gaps[row], q, gaps[*other], problem.sheets[id].kerf))
        {
            return Err(BinPackingError::InvalidSolution {
                reason: "directional clearance".into(),
            });
        }
        layout.placements.push((row, p));
    }
    let mut s = evaluate_layouts(&index_names(problem), layouts, min_usable_side)?;
    s.algorithm = "spaced".into();
    restore_indices(problem, s).map(Some)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::two_d::{CandidateOptions2D, RectDemand2D, solve_2d_clearance_candidates};

    #[test]
    fn clockwise_rotation_changes_the_facing_edges() {
        let a = Placement2D { x: 0, y: 0, width: 4, height: 3, rotated: true, name: "a".into() };
        let mut b = Placement2D { x: 8, y: 0, rotated: false, ..a.clone() };
        let ga = Clearance2D { top: 4, right: 7, left: 8, bottom: 9 };
        let gb = Clearance2D::uniform(3);
        assert!(separated(&a, ga, &b, gb, 2));
        assert!(separated(&b, gb, &a, ga, 2));
        assert!(!separated(&a, ga, &b, gb, 5));
        b.x -= 1;
        assert!(!separated(&a, ga, &b, gb, 0));
        b.x = u32::MAX;
        assert!(!separated(&a, Clearance2D::uniform(u32::MAX), &b, gb, 0));
    }

    #[test]
    fn directional_sweep_finds_the_first_legal_grid_position() {
        let stock = Sheet2D {
            name: "s".into(),
            width: 11,
            height: 12,
            kerf: 1,
            quantity: Some(1),
            cost: 1.,
            edge_kerf_relief: false,
        };
        let gaps = [Clearance2D { left: 2, right: 3, top: 1, bottom: 0 }, Clearance2D::uniform(1)];
        let part =
            |x, y, rotated| Placement2D { name: "p".into(), x, y, width: 2, height: 2, rotated };
        for (x, y) in [(0, 0), (6, 0), (3, 4), (6, 9)] {
            for rotated in [true, false] {
                let blockers = vec![(0, part(x, y, !rotated)), (1, part(0, 9, false))];
                let expected =
                    (0..=10).flat_map(|y| (0..=9).map(move |x| part(x, y, rotated))).find(|p| {
                        blockers.iter().all(|(i, q)| separated(p, gaps[0], q, gaps[*i], stock.kerf))
                    });
                let mut budget = 200;
                assert_eq!(
                    place(&stock, &blockers, &gaps, 0, part(0, 0, rotated), &mut budget),
                    expected
                );
                let mut short = blockers.len();
                assert!(
                    place(&stock, &blockers, &gaps, 0, part(0, 0, rotated), &mut short).is_none()
                );
                assert_eq!(short, 0);
            }
        }
        for side in [2, 4] {
            let order = TwoDProblem {
                sheets: vec![stock.clone()],
                demands: vec![
                    RectDemand2D {
                        name: "p".into(),
                        width: 2,
                        height: side,
                        quantity: 4,
                        can_rotate: true,
                    },
                    RectDemand2D {
                        name: "q".into(),
                        width: 2,
                        height: 2,
                        quantity: 2,
                        can_rotate: true,
                    },
                ],
            };
            assert!(sweep(&order, &gaps, 0, 1).expect("input").is_none());
            let packed = solve_2d_spaced(&order, &gaps, 0).expect("valid input").expect("fits");
            let parts = &packed.solution.layouts[0].placements;
            assert_eq!(parts.len(), 6);
            for (i, p) in parts.iter().enumerate() {
                let ids = &packed.demand_indices[0];
                for (j, q) in parts[..i].iter().enumerate() {
                    assert!(separated(p, gaps[ids[i]], q, gaps[ids[j]], stock.kerf));
                }
            }
        }
    }

    #[test]
    fn shared_gap_keeps_duplicate_rows_and_obeys_stock_and_trial_limits() {
        let part = RectDemand2D {
            name: "a".into(),
            width: 10,
            height: 12,
            can_rotate: false,
            quantity: 1,
        };
        let mut p = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "s".into(),
                width: 36,
                height: 12,
                kerf: 1,
                quantity: Some(1),
                cost: 1.,
                edge_kerf_relief: false,
            }],
            demands: vec![part.clone(), RectDemand2D { quantity: 2, ..part }],
        };
        let gaps = [Clearance2D::uniform(5), Clearance2D::default()];
        let run = |p: &TwoDProblem, n| {
            solve_2d_clearance_candidates(
                p,
                Default::default(),
                &CandidateOptions2D { max_solves: n, ..Default::default() },
                &gaps,
            )
            .expect("solve")
        };
        assert!(run(&p, 1).is_empty());
        let solutions = run(&p, 2);
        assert_eq!(solutions.len(), 1);
        let s = &solutions[0];
        assert_eq!(s.demand_indices, [vec![0, 1, 1]]);
        assert_eq!(s.copy_indices, [vec![0, 0, 1]]);
        assert_eq!(
            s.solution.layouts[0].placements.iter().map(|q| q.x).collect::<Vec<_>>(),
            [0, 15, 26]
        );
        p.sheets[0].height = 4;
        for d in &mut p.demands {
            d.height = 4;
        }
        assert_eq!(run(&p, 1).len(), 1);
        p.sheets[0].width -= 1;
        assert!(run(&p, 2).is_empty());
        assert!(solve_2d_spaced(&p, &[], 0).is_err());
    }
}
