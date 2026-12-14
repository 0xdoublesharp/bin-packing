//! Complete bounded search on the normalized integer grid.
//!
//! Completeness for continuous axis-aligned layouts follows by compaction.
//! For each pair, choose one separating axis and direction from a feasible
//! layout. On each axis the directed graph is acyclic: each edge advances by
//! the positive size of its source. Add an origin vertex and replace coordinates
//! by longest-path distances. The original coordinates bound these distances,
//! so containment survives; every chosen separation survives too. All edge
//! lengths are integer multiples of the common dimension GCD. Thus some feasible
//! layout has coordinates on our normalized grid, including when the original
//! layout used fractional coordinates. Orientations remain unchanged.
//!
//! Fixed item order loses no layouts because every orientation and legal x/y is
//! enumerated for every item. In particular, the first item is NOT forced to a
//! corner. Identical sheets with identical occupancy are interchangeable: any
//! continuation placing the next item on one can be relabeled onto the other.
//! Keeping one representative is therefore complete. Item identities are never
//! merged. The only other exclusion is an orientation larger than the sheet,
//! a necessary containment condition. Work is exponential but bounded globally
//! by attempted placements, including overlaps, with O(items * sheets * side)
//! live occupancy storage and O(items) recursive depth.

use super::super::{ItemInstance2D, TwoDProblem};

#[derive(Debug, Clone)]
pub(super) struct IndexedPlacement {
    pub(super) demand_index: usize,
    pub(super) instance_index: usize,
    pub(super) sheet_index: usize,
    pub(super) x: u32,
    pub(super) y: u32,
    pub(super) width: u32,
    pub(super) height: u32,
    pub(super) rotated: bool,
}

struct IndexedItem {
    demand_index: usize,
    instance_index: usize,
    item: ItemInstance2D,
}

pub(super) enum SearchResult {
    Found(Vec<IndexedPlacement>),
    Infeasible,
    Exhausted,
}

pub(super) fn search(
    problem: &TwoDProblem,
    scale: u32,
    sheet_count: usize,
    attempts: &mut usize,
    max_attempts: usize,
) -> SearchResult {
    let mut items = Vec::new();
    for (demand_index, demand) in problem.demands.iter().enumerate() {
        for instance_index in 0..demand.quantity {
            items.push(IndexedItem {
                demand_index,
                instance_index,
                item: ItemInstance2D {
                    name: String::new(),
                    width: demand.width / scale,
                    height: demand.height / scale,
                    can_rotate: demand.can_rotate,
                    fixed_rotation: None,
                },
            });
        }
    }
    items.sort_by_key(|indexed| {
        std::cmp::Reverse(u64::from(indexed.item.width) * u64::from(indexed.item.height))
    });
    let width = problem.sheets[0].width / scale;
    let height = problem.sheets[0].height / scale;
    let mut state = SearchState {
        items: &items,
        width,
        height,
        scale,
        rows: vec![vec![0_u32; height as usize]; sheet_count],
        placements: Vec::with_capacity(items.len()),
        attempts,
        max_attempts,
    };
    state.visit(0)
}

struct SearchState<'a> {
    items: &'a [IndexedItem],
    width: u32,
    height: u32,
    scale: u32,
    rows: Vec<Vec<u32>>,
    placements: Vec<IndexedPlacement>,
    attempts: &'a mut usize,
    max_attempts: usize,
}

impl SearchState<'_> {
    fn visit(&mut self, item_index: usize) -> SearchResult {
        let Some(indexed) = self.items.get(item_index) else {
            return SearchResult::Found(self.placements.clone());
        };
        // Build representatives before mutating occupancy. O(sheets² * side),
        // with at most 16 sheets, avoids invalidating an indexed iteration.
        let representatives = self
            .rows
            .iter()
            .enumerate()
            .filter_map(|(index, rows)| (!self.rows[..index].contains(rows)).then_some(index))
            .collect::<Vec<_>>();
        for (width, height, rotated) in indexed.item.orientations() {
            if width > self.width || height > self.height {
                continue;
            }
            for &sheet_index in &representatives {
                for y in 0..=self.height - height {
                    for x in 0..=self.width - width {
                        if *self.attempts == self.max_attempts {
                            return SearchResult::Exhausted;
                        }
                        *self.attempts += 1;
                        // Widen before shifting so a width of 32 is valid.
                        let mask = (((1_u64 << width) - 1) << x) as u32;
                        let start = y as usize;
                        let end = (y + height) as usize;
                        if self.rows[sheet_index][start..end].iter().any(|row| row & mask != 0) {
                            continue;
                        }
                        for row in &mut self.rows[sheet_index][start..end] {
                            *row |= mask;
                        }
                        self.placements.push(IndexedPlacement {
                            demand_index: indexed.demand_index,
                            instance_index: indexed.instance_index,
                            sheet_index,
                            x: x.saturating_mul(self.scale),
                            y: y.saturating_mul(self.scale),
                            width: width.saturating_mul(self.scale),
                            height: height.saturating_mul(self.scale),
                            rotated,
                        });
                        let result = self.visit(item_index + 1);
                        let removed = self.placements.pop();
                        debug_assert!(removed.is_some(), "every branch pushes a placement");
                        for row in &mut self.rows[sheet_index][start..end] {
                            *row &= !mask;
                        }
                        match result {
                            SearchResult::Infeasible => {}
                            other => return other,
                        }
                    }
                }
            }
        }
        SearchResult::Infeasible
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn backtracking_restores_state_even_without_debug_assertions() {
        let items = [0, 1].map(|instance_index| IndexedItem {
            demand_index: 0,
            instance_index,
            item: ItemInstance2D {
                name: String::new(),
                width: 2,
                height: 2,
                can_rotate: false,
                fixed_rotation: None,
            },
        });
        let mut attempts = 0;
        let mut state = SearchState {
            items: &items,
            width: 3,
            height: 3,
            scale: 1,
            rows: vec![vec![0; 3]],
            placements: Vec::new(),
            attempts: &mut attempts,
            max_attempts: 20,
        };
        assert!(matches!(state.visit(0), SearchResult::Infeasible));
        assert!(state.placements.is_empty());
        assert!(state.rows.iter().flatten().all(|&row| row == 0));
        assert_eq!(attempts, 20);
    }

    #[test]
    fn full_width_32_masks_detect_overlap_and_restore_backtracking() {
        let items = [0, 1].map(|instance_index| IndexedItem {
            demand_index: 0,
            instance_index,
            item: ItemInstance2D {
                name: String::new(),
                width: 32,
                height: 1,
                can_rotate: false,
                fixed_rotation: None,
            },
        });
        let problem = TwoDProblem {
            sheets: vec![crate::two_d::Sheet2D {
                name: "stock".into(),
                width: 32,
                height: 2,
                cost: 1.0,
                quantity: None,
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![crate::two_d::RectDemand2D {
                name: "strip".into(),
                width: 32,
                height: 1,
                quantity: 2,
                can_rotate: false,
            }],
        };
        for max_attempts in [2, 3] {
            let mut attempts = 0;
            let mut state = SearchState {
                items: &items,
                width: 32,
                height: 2,
                scale: 1,
                rows: vec![vec![0; 2]],
                placements: Vec::new(),
                attempts: &mut attempts,
                max_attempts,
            };
            let result = state.visit(0);
            assert!(state.placements.is_empty());
            assert!(state.rows.iter().flatten().all(|&row| row == 0));
            assert_eq!(attempts, max_attempts);
            if max_attempts == 2 {
                assert!(matches!(result, SearchResult::Exhausted));
            } else {
                let placements = match result {
                    SearchResult::Found(placements) => Some(placements),
                    _ => None,
                }
                .expect("three attempts should place both full-width strips");
                assert!(super::super::check::check_candidate(&problem, &placements, 1));
                assert_eq!(placements.len(), 2);
                let mut occupied = [false; 64];
                for (index, placement) in placements.iter().enumerate() {
                    assert_eq!(
                        (placement.x, placement.y, placement.width, placement.height),
                        (0, index as u32, 32, 1)
                    );
                    assert!(!placement.rotated);
                    for cell in &mut occupied[index * 32..(index + 1) * 32] {
                        assert!(!*cell);
                        *cell = true;
                    }
                }
                assert!(occupied.into_iter().all(|cell| cell));
            }
        }
    }

    #[test]
    fn impossible_orientations_do_not_consume_the_attempt_budget() {
        for (width, height) in [(3, 2), (2, 3)] {
            let items = [IndexedItem {
                demand_index: 0,
                instance_index: 0,
                item: ItemInstance2D {
                    name: String::new(),
                    width,
                    height,
                    can_rotate: true,
                    fixed_rotation: None,
                },
            }];
            let mut attempts = 0;
            let mut state = SearchState {
                items: &items,
                width: 2,
                height: 2,
                scale: 1,
                rows: vec![vec![0; 2]],
                placements: vec![],
                attempts: &mut attempts,
                max_attempts: 1,
            };
            assert!(matches!(state.visit(0), SearchResult::Infeasible));
            assert_eq!(attempts, 0);
        }
    }
}
