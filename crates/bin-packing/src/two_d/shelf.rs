use std::cmp::Ordering;

use crate::Result;

use super::model::{
    ItemInstance2D, Placement2D, SolverMetrics2D, TwoDOptions, TwoDProblem, TwoDSolution,
    projected_fresh_sheet_fit_count,
};

#[derive(Debug, Clone)]
struct SheetState {
    stock_index: usize,
    shelves: Vec<Shelf>,
    placements: Vec<Placement2D>,
    max_rem_w: u32,
    max_shelf_h: u32,
    rem_h: u32,
}

#[derive(Debug, Clone, Copy)]
struct Shelf {
    y: u32,
    height: u32,
    used_width: u32,
}

#[derive(Debug, Clone, Copy)]
struct ExistingShelfCandidate {
    sheet_index: usize,
    shelf_index: usize,
    width: u32,
    height: u32,
    rotated: bool,
    remaining_width: u32,
}

#[derive(Debug, Clone, Copy)]
struct NewShelfCandidate {
    sheet_index: usize,
    width: u32,
    height: u32,
    rotated: bool,
    remaining_width: u32,
    y: u32,
}

#[derive(Debug, Clone, Copy)]
struct NewSheetCandidate {
    stock_index: usize,
    width: u32,
    height: u32,
    rotated: bool,
    projected_fit_count: usize,
    waste: u64,
    cost: f64,
}

#[expect(
    clippy::enum_variant_names,
    reason = "Use the conventional next-fit, first-fit and best-fit names"
)]
#[derive(Debug, Clone, Copy)]
enum ShelfStrategy {
    NextFit,
    FirstFit,
    BestFit,
}

pub(super) fn solve_nfdh(problem: &TwoDProblem, options: &TwoDOptions) -> Result<TwoDSolution> {
    solve_shelf(problem, options, ShelfStrategy::NextFit, "next_fit_decreasing_height")
}

pub(super) fn solve_ffdh(problem: &TwoDProblem, options: &TwoDOptions) -> Result<TwoDSolution> {
    solve_shelf(problem, options, ShelfStrategy::FirstFit, "first_fit_decreasing_height")
}

pub(super) fn solve_bfdh(problem: &TwoDProblem, options: &TwoDOptions) -> Result<TwoDSolution> {
    solve_shelf(problem, options, ShelfStrategy::BestFit, "best_fit_decreasing_height")
}

fn solve_shelf(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    strategy: ShelfStrategy,
    algorithm: &str,
) -> Result<TwoDSolution> {
    let mut items = problem.expanded_items();
    sort_items_descending(&mut items);

    let mut sheets = Vec::<SheetState>::new();
    let mut usage_counts = vec![0_usize; problem.sheets.len()];
    let mut unplaced = Vec::new();
    let mut explored_states = 0_usize;
    let mut first_possible_sheet = 0usize;
    let mut previous_geom = None;

    for (item_index, item) in items.iter().enumerate() {
        explored_states = explored_states.saturating_add(1);
        let geom = (item.width, item.height, item.can_rotate, item.fixed_rotation);
        if previous_geom != Some(geom) {
            first_possible_sheet = 0;
            previous_geom = Some(geom);
        }

        if let Some(candidate) =
            choose_existing_shelf(problem, &sheets, first_possible_sheet, item, strategy)
        {
            let sheet_def = &problem.sheets[sheets[candidate.sheet_index].stock_index];
            place_on_existing_shelf(&mut sheets[candidate.sheet_index], sheet_def, item, candidate);
            continue;
        }

        if let Some(candidate) =
            choose_new_shelf(problem, &sheets, first_possible_sheet, item, strategy)
        {
            let sheet_def = &problem.sheets[sheets[candidate.sheet_index].stock_index];
            place_on_new_shelf(&mut sheets[candidate.sheet_index], sheet_def, item, candidate);
            continue;
        }

        first_possible_sheet = sheets.len();
        if let Some(candidate) =
            choose_new_sheet(problem, item, &usage_counts, &items[item_index + 1..])
        {
            open_new_sheet(problem, &mut sheets, item, candidate);
            usage_counts[candidate.stock_index] =
                usage_counts[candidate.stock_index].saturating_add(1);
        } else {
            unplaced.push(item.clone());
        }
    }

    // Shelf layouts are two-stage horizontal/vertical strip cuts. Verify
    // shelf bounds and kerf gaps directly in O(N log S) time without cloning
    // or running quadratic general slicing-tree reconstruction.
    let guillotine = sheets.iter().all(|sheet| {
        let stock = &problem.sheets[sheet.stock_index];
        sheet_shelves_are_guillotine(sheet, stock)
    });
    let layouts =
        sheets.into_iter().map(|sheet| (sheet.stock_index, sheet.placements)).collect::<Vec<_>>();

    TwoDSolution::from_layouts(
        algorithm,
        guillotine,
        &problem.sheets,
        layouts,
        unplaced,
        SolverMetrics2D {
            iterations: 1,
            explored_states,
            notes: vec!["decreasing-height shelf packing heuristic".to_string()],
        },
        options.min_usable_side,
    )
}

fn sheet_shelves_are_guillotine(sheet: &SheetState, stock: &super::model::Sheet2D) -> bool {
    let (eff_w, eff_h) = super::model::effective_bounds(stock);
    let kerf = u64::from(stock.kerf);
    let mut min_next_y = 0;
    for shelf in &sheet.shelves {
        let end_y = u64::from(shelf.y) + u64::from(shelf.height);
        if shelf.height == 0
            || shelf.y >= stock.height
            || u64::from(shelf.y) < min_next_y
            || end_y > u64::from(eff_h)
        {
            return false;
        }
        min_next_y = end_y + kerf;
    }
    let mut next_x = vec![0; sheet.shelves.len()];
    for p in &sheet.placements {
        if p.width == 0 || p.height == 0 {
            return false;
        }
        let Ok(si) = sheet.shelves.binary_search_by_key(&p.y, |s| s.y) else {
            return false;
        };
        if p.height > sheet.shelves[si].height {
            return false;
        }
        let end_x = u64::from(p.x) + u64::from(p.width);
        if p.x >= stock.width || u64::from(p.x) < next_x[si] || end_x > u64::from(eff_w) {
            return false;
        }
        next_x[si] = end_x + kerf;
    }
    true
}

fn choose_existing_shelf(
    problem: &TwoDProblem,
    sheets: &[SheetState],
    first_possible_sheet: usize,
    item: &ItemInstance2D,
    strategy: ShelfStrategy,
) -> Option<ExistingShelfCandidate> {
    let min_side = item.width.min(item.height);
    match strategy {
        ShelfStrategy::NextFit => sheets.last().and_then(|sheet| {
            if sheet.max_rem_w < min_side || sheet.max_shelf_h < min_side {
                return None;
            }
            let sheet_index = sheets.len().saturating_sub(1);
            let sheet_def = &problem.sheets[sheet.stock_index];
            sheet.shelves.last().and_then(|shelf| {
                let shelf_index = sheet.shelves.len().saturating_sub(1);
                existing_shelf_candidate(sheet_index, shelf_index, sheet_def, shelf, item)
            })
        }),
        ShelfStrategy::FirstFit => {
            for (sheet_index, sheet) in sheets.iter().enumerate().skip(first_possible_sheet) {
                if sheet.max_rem_w < min_side || sheet.max_shelf_h < min_side {
                    continue;
                }
                let sheet_def = &problem.sheets[sheet.stock_index];
                for (shelf_index, shelf) in sheet.shelves.iter().enumerate() {
                    if let Some(candidate) =
                        existing_shelf_candidate(sheet_index, shelf_index, sheet_def, shelf, item)
                    {
                        return Some(candidate);
                    }
                }
            }
            None
        }
        ShelfStrategy::BestFit => {
            let mut best: Option<ExistingShelfCandidate> = None;
            for (sheet_index, sheet) in sheets.iter().enumerate().skip(first_possible_sheet) {
                if sheet.max_rem_w < min_side || sheet.max_shelf_h < min_side {
                    continue;
                }
                let sheet_def = &problem.sheets[sheet.stock_index];
                for (shelf_index, shelf) in sheet.shelves.iter().enumerate() {
                    if shelf.height < min_side {
                        continue;
                    }
                    if let Some(cand) =
                        existing_shelf_candidate(sheet_index, shelf_index, sheet_def, shelf, item)
                        && best
                            .as_ref()
                            .is_none_or(|b| compare_existing_candidates(&cand, b).is_lt())
                    {
                        best = Some(cand);
                        if cand.remaining_width == 0 && cand.height == min_side {
                            return best;
                        }
                    }
                }
            }
            best
        }
    }
}

fn existing_shelf_candidate(
    sheet_index: usize,
    shelf_index: usize,
    sheet_def: &super::model::Sheet2D,
    shelf: &Shelf,
    item: &ItemInstance2D,
) -> Option<ExistingShelfCandidate> {
    let (eff_w, _) = crate::two_d::model::effective_bounds(sheet_def);
    // Both constructors place the first item when they open a shelf.
    let x = shelf.used_width.saturating_add(sheet_def.kerf);
    if x >= sheet_def.width {
        return None;
    }
    item.orientations_on(sheet_def)
        .filter(|(width, height, _)| *height <= shelf.height && x.saturating_add(*width) <= eff_w)
        .map(|(width, height, rotated)| ExistingShelfCandidate {
            sheet_index,
            shelf_index,
            width,
            height,
            rotated,
            remaining_width: eff_w.saturating_sub(x.saturating_add(width)),
        })
        .min_by(compare_existing_candidates)
}

fn choose_new_shelf(
    problem: &TwoDProblem,
    sheets: &[SheetState],
    first_possible_sheet: usize,
    item: &ItemInstance2D,
    strategy: ShelfStrategy,
) -> Option<NewShelfCandidate> {
    let min_side = item.width.min(item.height);
    match strategy {
        ShelfStrategy::NextFit => sheets.last().and_then(|sheet| {
            if sheet.rem_h < min_side {
                return None;
            }
            new_shelf_candidate(problem, sheets.len().saturating_sub(1), sheet, item)
        }),
        ShelfStrategy::FirstFit => {
            for (sheet_index, sheet) in sheets.iter().enumerate().skip(first_possible_sheet) {
                if sheet.rem_h < min_side {
                    continue;
                }
                if let Some(candidate) = new_shelf_candidate(problem, sheet_index, sheet, item) {
                    return Some(candidate);
                }
            }
            None
        }
        ShelfStrategy::BestFit => sheets
            .iter()
            .enumerate()
            .skip(first_possible_sheet)
            .filter(|(_, sheet)| sheet.rem_h >= min_side)
            .filter_map(|(sheet_index, sheet)| {
                new_shelf_candidate(problem, sheet_index, sheet, item)
            })
            .min_by(compare_new_shelf_candidates),
    }
}

fn new_shelf_candidate(
    problem: &TwoDProblem,
    sheet_index: usize,
    sheet: &SheetState,
    item: &ItemInstance2D,
) -> Option<NewShelfCandidate> {
    let sheet_def = &problem.sheets[sheet.stock_index];
    let y = sheet_height(sheet).saturating_add(sheet_def.kerf);
    if y >= sheet_def.height {
        return None;
    }

    let (eff_w, eff_h) = crate::two_d::model::effective_bounds(sheet_def);
    item.orientations_on(sheet_def)
        .filter(|(_, height, _)| y.saturating_add(*height) <= eff_h)
        .map(|(width, height, rotated)| NewShelfCandidate {
            sheet_index,
            width,
            height,
            rotated,
            remaining_width: eff_w.saturating_sub(width),
            y,
        })
        .min_by(compare_new_shelf_candidates)
}

fn choose_new_sheet(
    problem: &TwoDProblem,
    item: &ItemInstance2D,
    usage_counts: &[usize],
    remaining_items: &[ItemInstance2D],
) -> Option<NewSheetCandidate> {
    problem
        .sheets
        .iter()
        .enumerate()
        .filter(|(stock_index, sheet)| {
            sheet.quantity.map(|quantity| usage_counts[*stock_index] < quantity).unwrap_or(true)
        })
        .flat_map(|(stock_index, sheet)| {
            let (eff_w, eff_h) = crate::two_d::model::effective_bounds(sheet);
            item.orientations_on(sheet).map(move |(width, height, rotated)| NewSheetCandidate {
                stock_index,
                width,
                height,
                rotated,
                projected_fit_count: projected_fresh_sheet_fit_count(
                    problem,
                    sheet,
                    width,
                    height,
                    remaining_items,
                ),
                waste: u64::from(eff_w) * u64::from(eff_h) - u64::from(width) * u64::from(height),
                cost: sheet.cost,
            })
        })
        .min_by(compare_new_sheet_candidates)
}

fn shelf_rem_w(used_width: u32, stock: &super::model::Sheet2D) -> u32 {
    let next_x = used_width.saturating_add(stock.kerf);
    if next_x >= stock.width {
        0
    } else {
        let (eff_w, _) = super::model::effective_bounds(stock);
        eff_w.saturating_sub(next_x)
    }
}

fn sheet_rem_h(end_y: u32, stock: &super::model::Sheet2D) -> u32 {
    let next_y = end_y.saturating_add(stock.kerf);
    if next_y >= stock.height {
        0
    } else {
        let (_, eff_h) = super::model::effective_bounds(stock);
        eff_h.saturating_sub(next_y)
    }
}

fn recompute_max_rem_w(sheet: &mut SheetState, stock: &super::model::Sheet2D) {
    sheet.max_rem_w =
        sheet.shelves.iter().map(|s| shelf_rem_w(s.used_width, stock)).max().unwrap_or(0);
}

fn place_on_existing_shelf(
    sheet: &mut SheetState,
    stock: &super::model::Sheet2D,
    item: &ItemInstance2D,
    candidate: ExistingShelfCandidate,
) {
    let shelf = &mut sheet.shelves[candidate.shelf_index];
    let x = shelf.used_width.saturating_add(stock.kerf);
    shelf.used_width = x.saturating_add(candidate.width);
    let y = shelf.y;

    sheet.placements.push(Placement2D {
        name: item.name.clone(),
        x,
        y,
        width: candidate.width,
        height: candidate.height,
        rotated: candidate.rotated,
    });
    recompute_max_rem_w(sheet, stock);
}

fn place_on_new_shelf(
    sheet: &mut SheetState,
    stock: &super::model::Sheet2D,
    item: &ItemInstance2D,
    candidate: NewShelfCandidate,
) {
    sheet.shelves.push(Shelf {
        y: candidate.y,
        height: candidate.height,
        used_width: candidate.width,
    });
    sheet.max_shelf_h = sheet.max_shelf_h.max(candidate.height);
    sheet.max_rem_w = sheet.max_rem_w.max(shelf_rem_w(candidate.width, stock));
    let end_y = candidate.y.saturating_add(candidate.height);
    sheet.rem_h = sheet_rem_h(end_y, stock);
    sheet.placements.push(Placement2D {
        name: item.name.clone(),
        x: 0,
        y: candidate.y,
        width: candidate.width,
        height: candidate.height,
        rotated: candidate.rotated,
    });
}

fn open_new_sheet(
    problem: &TwoDProblem,
    sheets: &mut Vec<SheetState>,
    item: &ItemInstance2D,
    candidate: NewSheetCandidate,
) {
    let stock = &problem.sheets[candidate.stock_index];
    sheets.push(SheetState {
        stock_index: candidate.stock_index,
        shelves: vec![Shelf { y: 0, height: candidate.height, used_width: candidate.width }],
        placements: vec![Placement2D {
            name: item.name.clone(),
            x: 0,
            y: 0,
            width: candidate.width,
            height: candidate.height,
            rotated: candidate.rotated,
        }],
        max_rem_w: shelf_rem_w(candidate.width, stock),
        max_shelf_h: candidate.height,
        rem_h: sheet_rem_h(candidate.height, stock),
    });
}

fn compare_existing_candidates(
    left: &ExistingShelfCandidate,
    right: &ExistingShelfCandidate,
) -> Ordering {
    left.remaining_width
        .cmp(&right.remaining_width)
        .then_with(|| left.height.cmp(&right.height))
        .then_with(|| left.sheet_index.cmp(&right.sheet_index))
        .then_with(|| left.shelf_index.cmp(&right.shelf_index))
}

fn compare_new_shelf_candidates(left: &NewShelfCandidate, right: &NewShelfCandidate) -> Ordering {
    left.remaining_width
        .cmp(&right.remaining_width)
        .then_with(|| left.height.cmp(&right.height))
        .then_with(|| left.y.cmp(&right.y))
        .then_with(|| left.sheet_index.cmp(&right.sheet_index))
}

fn compare_new_sheet_candidates(left: &NewSheetCandidate, right: &NewSheetCandidate) -> Ordering {
    right
        .projected_fit_count
        .cmp(&left.projected_fit_count)
        .then_with(|| left.waste.cmp(&right.waste))
        .then_with(|| left.cost.total_cmp(&right.cost))
        .then_with(|| left.stock_index.cmp(&right.stock_index))
}

fn sheet_height(sheet: &SheetState) -> u32 {
    sheet.shelves.last().map(|shelf| shelf.y.saturating_add(shelf.height)).unwrap_or(0)
}

fn sort_items_descending(items: &mut [ItemInstance2D]) {
    items.sort_by(|left, right| {
        right
            .height
            .cmp(&left.height)
            .then_with(|| {
                // Widen to u64 — u32 * u32 can overflow at MAX_DIMENSION.
                let left_area = u64::from(left.width) * u64::from(left.height);
                let right_area = u64::from(right.width) * u64::from(right.height);
                right_area.cmp(&left_area)
            })
            .then_with(|| right.width.cmp(&left.width))
    });
}

#[cfg(test)]
mod tests {
    use crate::two_d::{RectDemand2D, Sheet2D, TwoDOptions, TwoDProblem};

    use super::{
        ItemInstance2D, Placement2D, SheetState, Shelf, ShelfStrategy, choose_existing_shelf,
        choose_new_shelf, new_shelf_candidate, sheet_shelves_are_guillotine, solve_bfdh,
        solve_ffdh, solve_nfdh,
    };

    #[test]
    fn shelf_certificate_rejects_bad_strips_and_parts_independently() {
        let stock = Sheet2D {
            name: "sheet".into(),
            width: 11,
            height: 11,
            kerf: 1,
            cost: 1.,
            quantity: None,
            edge_kerf_relief: false,
        };
        let part =
            |x, y| Placement2D { name: "part".into(), x, y, width: 5, height: 5, rotated: false };
        let sheet = SheetState {
            stock_index: 0,
            shelves: [0, 6].map(|y| Shelf { y, height: 5, used_width: 11 }).to_vec(),
            placements: vec![part(0, 0), part(0, 6), part(6, 0), part(6, 6)],
            max_rem_w: 0,
            max_shelf_h: 5,
            rem_h: 0,
        };
        assert!(sheet_shelves_are_guillotine(&sheet, &stock));
        for (y, height) in [(6, 0), (11, 1), (5, 5), (6, u32::MAX)] {
            let mut bad = sheet.clone();
            bad.shelves[1] = Shelf { y, height, used_width: 11 };
            assert!(!sheet_shelves_are_guillotine(&bad, &stock));
        }
        for (x, y, width, height) in [
            (6, 6, 0, 5),
            (6, 6, 5, 0),
            (6, 5, 5, 5),
            (6, 6, 5, 6),
            (11, 6, 1, 5),
            (5, 6, 5, 5),
            (6, 6, u32::MAX, 5),
        ] {
            let mut bad = sheet.clone();
            bad.placements[3] = Placement2D { width, height, ..part(x, y) };
            assert!(!sheet_shelves_are_guillotine(&bad, &stock));
        }
    }

    #[test]
    fn ffdh_and_bfdh_choose_different_shelves() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".to_string(),
                width: 10,
                height: 8,
                cost: 1.0,
                quantity: None,
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![
                RectDemand2D {
                    name: "A".to_string(),
                    width: 6,
                    height: 4,
                    quantity: 1,
                    can_rotate: false,
                },
                RectDemand2D {
                    name: "B".to_string(),
                    width: 8,
                    height: 3,
                    quantity: 1,
                    can_rotate: false,
                },
                RectDemand2D {
                    name: "C".to_string(),
                    width: 2,
                    height: 3,
                    quantity: 1,
                    can_rotate: false,
                },
            ],
        };

        let ffdh = solve_ffdh(&problem, &TwoDOptions::default()).expect("ffdh");
        let bfdh = solve_bfdh(&problem, &TwoDOptions::default()).expect("bfdh");

        let ffdh_c = ffdh.layouts[0]
            .placements
            .iter()
            .find(|placement| placement.name == "C")
            .expect("ffdh placement");
        let bfdh_c = bfdh.layouts[0]
            .placements
            .iter()
            .find(|placement| placement.name == "C")
            .expect("bfdh placement");

        assert_eq!(ffdh.sheet_count, 1);
        assert_eq!(bfdh.sheet_count, 1);
        assert_eq!(ffdh_c.y, 0);
        assert_eq!(bfdh_c.y, 4);
    }

    #[test]
    fn shelf_algorithms_mark_items_unplaced_when_sheet_inventory_runs_out() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".to_string(),
                width: 6,
                height: 4,
                cost: 1.0,
                quantity: Some(1),
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![
                RectDemand2D {
                    name: "A".to_string(),
                    width: 6,
                    height: 2,
                    quantity: 2,
                    can_rotate: false,
                },
                RectDemand2D {
                    name: "B".to_string(),
                    width: 6,
                    height: 2,
                    quantity: 1,
                    can_rotate: false,
                },
            ],
        };

        let nfdh = solve_nfdh(&problem, &TwoDOptions::default()).expect("nfdh");
        let ffdh = solve_ffdh(&problem, &TwoDOptions::default()).expect("ffdh");
        let bfdh = solve_bfdh(&problem, &TwoDOptions::default()).expect("bfdh");

        assert_eq!(nfdh.sheet_count, 1);
        assert_eq!(ffdh.sheet_count, 1);
        assert_eq!(bfdh.sheet_count, 1);
        assert_eq!(nfdh.unplaced.len(), 1);
        assert_eq!(ffdh.unplaced.len(), 1);
        assert_eq!(bfdh.unplaced.len(), 1);
    }

    #[test]
    fn shelf_edge_relief_packs_two_pieces_on_one_sheet_with_overrun() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "s".into(),
                width: 48,
                height: 10,
                cost: 1.0,
                quantity: None,
                kerf: 1,
                edge_kerf_relief: true,
            }],
            demands: vec![RectDemand2D {
                name: "p".into(),
                width: 24,
                height: 10,
                quantity: 2,
                can_rotate: false,
            }],
        };

        let solution = solve_nfdh(&problem, &TwoDOptions::default()).expect("shelf should solve");

        assert_eq!(solution.sheet_count, 1);
        let sheet = &solution.layouts[0];
        assert_eq!(sheet.placements.len(), 2);
        let max_right =
            sheet.placements.iter().map(|p| p.x + p.width).max().expect("placements nonempty");
        assert_eq!(max_right, 49);
    }

    #[test]
    fn tall_single_column_shelf_validates_in_linear_time() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "strip".into(),
                width: 1,
                height: 4096,
                cost: 1.0,
                quantity: None,
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![RectDemand2D {
                name: "unit".into(),
                width: 1,
                height: 1,
                quantity: 4096,
                can_rotate: false,
            }],
        };
        let sol = solve_ffdh(&problem, &TwoDOptions::default()).expect("4096-row shelf");
        assert!(sol.guillotine && sol.unplaced.is_empty());
        assert_eq!((sol.sheet_count, sol.layouts[0].placements.len()), (1, 4096));
    }

    #[test]
    fn short_shelves_with_enough_width_cannot_take_taller_squares() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "s".into(),
                width: 8,
                height: 5,
                quantity: None,
                cost: 1.,
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![],
        };
        let sheets = [SheetState {
            stock_index: 0,
            shelves: vec![Shelf { y: 0, height: 1, used_width: 3 }],
            placements: vec![],
            max_rem_w: 5,
            max_shelf_h: 1,
            rem_h: 4,
        }];
        let item = ItemInstance2D {
            name: "part".into(),
            width: 2,
            height: 2,
            can_rotate: false,
            fixed_rotation: None,
        };
        for strategy in [ShelfStrategy::NextFit, ShelfStrategy::FirstFit, ShelfStrategy::BestFit] {
            assert!(choose_existing_shelf(&problem, &sheets, 0, &item, strategy).is_none());
            assert!(choose_new_shelf(&problem, &sheets, 0, &item, strategy).is_some());
        }
        let full_height = SheetState {
            stock_index: 0,
            shelves: vec![Shelf { y: 0, height: 5, used_width: 3 }],
            placements: vec![],
            max_rem_w: 5,
            max_shelf_h: 5,
            rem_h: 0,
        };
        assert!(new_shelf_candidate(&problem, 0, &full_height, &item).is_none());
    }
}
