use std::cmp::Ordering;

mod rotation_tree;
pub(super) use rotation_tree::{ImprovementSearch, winning_mask, winning_mask_improving};

use rand::{RngCore, SeedableRng, rngs::SmallRng};

use crate::Result;

use super::model::{
    FreeBounds, ItemInstance2D, Placement2D, Rect, Sheet2D, SolverMetrics2D, TwoDOptions,
    TwoDProblem, TwoDSolution, projected_fresh_sheet_fit_count,
};

fn min_side_for(sheet: &Sheet2D) -> u32 {
    if sheet.edge_kerf_relief { sheet.kerf } else { 0 }
}

#[derive(Debug, Clone)]
struct SheetState {
    stock_index: usize,
    free_rects: Vec<Rect>,
    bounds: FreeBounds,
    placements: Vec<Placement2D>,
}

#[derive(Debug, Clone, Copy)]
struct PlacementCandidate {
    sheet_index: usize,
    free_index: usize,
    x: u32,
    y: u32,
    width: u32,
    height: u32,
    rotated: bool,
    area_waste: u64,
    short_side_fit: u32,
    long_side_fit: u32,
    bottom: u32,
    left: u32,
    contact_score: u32,
}

#[derive(Debug, Clone, Copy)]
struct NewSheetCandidate {
    stock_index: usize,
    width: u32,
    height: u32,
    rotated: bool,
    projected_fit_count: usize,
    cost: f64,
    area_waste: u64,
    short_side_fit: u32,
    long_side_fit: u32,
    bottom: u32,
    left: u32,
    contact_score: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum MaxRectsStrategy {
    BestAreaFit,
    BestShortSideFit,
    BestLongSideFit,
    BottomLeft,
    ContactPoint,
    DemandAware,
}

pub(super) fn solve_maxrects(problem: &TwoDProblem, options: &TwoDOptions) -> Result<TwoDSolution> {
    solve_with_strategy(problem, options, MaxRectsStrategy::BestAreaFit, "max_rects")
}

pub(super) fn solve_maxrects_bssf(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Result<TwoDSolution> {
    solve_with_strategy(
        problem,
        options,
        MaxRectsStrategy::BestShortSideFit,
        "max_rects_best_short_side_fit",
    )
}

pub(super) fn solve_maxrects_blsf(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Result<TwoDSolution> {
    solve_with_strategy(
        problem,
        options,
        MaxRectsStrategy::BestLongSideFit,
        "max_rects_best_long_side_fit",
    )
}

pub(super) fn solve_maxrects_bottom_left(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Result<TwoDSolution> {
    solve_with_strategy(problem, options, MaxRectsStrategy::BottomLeft, "max_rects_bottom_left")
}

pub(super) fn solve_maxrects_contact_point(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Result<TwoDSolution> {
    solve_with_strategy(problem, options, MaxRectsStrategy::ContactPoint, "max_rects_contact_point")
}

/// Returns `true` iff `solve_multistart` has at least one geometric tie between
/// distinct oriented shapes/permissions that randomized restarts could vary.
pub(super) fn has_multistart_geometric_ties(problem: &TwoDProblem) -> bool {
    let mut keys: Vec<(u64, u32, u32, u32, bool)> = problem
        .demands
        .iter()
        .map(|d| {
            (
                u64::from(d.width) * u64::from(d.height),
                d.width.max(d.height),
                d.width,
                d.height,
                d.can_rotate,
            )
        })
        .collect();
    keys.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));
    keys.windows(2).any(|pair| {
        let (a, b) = (pair[0], pair[1]);
        a.0 == b.0 && a.1 == b.1 && (a.2 != b.2 || a.3 != b.3 || a.4 != b.4)
    })
}

pub(super) fn solve_multistart(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Result<TwoDSolution> {
    let mut items = problem.expanded_items();
    sort_items_descending(&mut items);

    let mut best =
        pack_with_order(problem, options, &items, "multi_start", 1, MaxRectsStrategy::BestAreaFit)?;
    // A random key only breaks ties in (area, longest side). For positive
    // rectangles those two values determine the unordered side pair. If
    // every tie has the same oriented dimensions and permissions, every
    // permutation follows exactly the same geometric decisions. The
    // deterministic first candidate already wins all such ranking ties.
    if !items.windows(2).any(|pair| {
        let (a, b) = (&pair[0], &pair[1]);
        (a.width == b.height && a.height == b.width && a.width != a.height)
            || (a.width == b.width && a.height == b.height && a.can_rotate != b.can_rotate)
    }) {
        best.metrics.notes.push("no geometric ties for multistart to vary".into());
        return Ok(best);
    }
    let base_seed = options.seed.unwrap_or(0x4D41_5852_4543_5453);

    let runs = options.multistart_runs.max(1);
    let candidates = crate::parallel::ordered_runs(runs, |run| {
        let mut rng = SmallRng::seed_from_u64(crate::parallel::iteration_seed(base_seed, run));
        let trial_items = multistart_ordered_items(&items, &mut rng);
        pack_with_order(
            problem,
            options,
            &trial_items,
            "multi_start",
            run + 2,
            MaxRectsStrategy::BestAreaFit,
        )
    });

    for candidate in candidates.flatten() {
        if candidate.is_better_than(&best) {
            best = candidate;
        }
    }

    best.metrics
        .notes
        .push("multistart randomizes tie ordering among similarly ranked items".to_string());
    best.metrics.notes.push("multistart kept the best candidate".to_string());
    Ok(best)
}

fn solve_with_strategy(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    strategy: MaxRectsStrategy,
    algorithm: &str,
) -> Result<TwoDSolution> {
    let mut items = problem.expanded_items();
    sort_items_descending(&mut items);
    pack_with_order(problem, options, &items, algorithm, 1, strategy)
}

fn multistart_ordered_items(items: &[ItemInstance2D], rng: &mut SmallRng) -> Vec<ItemInstance2D> {
    let mut keyed_items = items
        .iter()
        .cloned()
        .enumerate()
        .map(|(index, item)| (item, rng.next_u64(), index))
        .collect::<Vec<_>>();

    keyed_items.sort_by(|left, right| {
        // Widen to u64 — u32 * u32 can overflow at MAX_DIMENSION = 1 << 30.
        let left_area = u64::from(left.0.width) * u64::from(left.0.height);
        let right_area = u64::from(right.0.width) * u64::from(right.0.height);

        right_area
            .cmp(&left_area)
            .then_with(|| right.0.width.max(right.0.height).cmp(&left.0.width.max(left.0.height)))
            .then_with(|| left.1.cmp(&right.1))
            .then_with(|| left.2.cmp(&right.2))
    });

    keyed_items.into_iter().map(|(item, _, _)| item).collect()
}

#[derive(Clone, Copy)]
struct RawPlacement {
    item: usize,
    x: u32,
    y: u32,
    width: u32,
    height: u32,
    rotated: bool,
}

struct FastSheet {
    stock_index: usize,
    can_swar: bool,
    free_rects: Vec<Rect>,
    free_keys: Vec<u128>,
    placements: Vec<RawPlacement>,
    placed_rects: Vec<Rect>,
}

struct CarveScratch {
    rects: Vec<Rect>,
    keys: Vec<u128>,
    fragments: Vec<usize>,
}

impl CarveScratch {
    fn new() -> Self {
        Self {
            rects: Vec::with_capacity(64),
            keys: Vec::with_capacity(64),
            fragments: Vec::with_capacity(64),
        }
    }
}

struct FastPackResult {
    algorithm: &'static str,
    iterations: usize,
    opportunity_evaluations: usize,
    strategy: MaxRectsStrategy,
    sheets: Vec<FastSheet>,
    unplaced: Vec<usize>,
    total_waste_area: u64,
    total_cost: f64,
}

impl FastPackResult {
    #[inline]
    fn primary_key(&self) -> (usize, usize, u64, super::model::OrderedFloat) {
        (
            self.unplaced.len(),
            self.sheets.len(),
            self.total_waste_area,
            super::model::OrderedFloat(self.total_cost),
        )
    }

    fn into_solution(
        self,
        problem: &TwoDProblem,
        items: &[ItemInstance2D],
        min_usable_side: u32,
    ) -> Result<TwoDSolution> {
        let layouts = self
            .sheets
            .into_iter()
            .map(|sheet| {
                let placements = sheet
                    .placements
                    .into_iter()
                    .map(|p| Placement2D {
                        name: items[p.item].name.clone(),
                        x: p.x,
                        y: p.y,
                        width: p.width,
                        height: p.height,
                        rotated: p.rotated,
                    })
                    .collect();
                (sheet.stock_index, placements)
            })
            .collect();
        let unplaced = self.unplaced.into_iter().map(|i| items[i].clone()).collect();
        TwoDSolution::from_layouts(
            self.algorithm,
            false,
            &problem.sheets,
            layouts,
            unplaced,
            SolverMetrics2D {
                iterations: self.iterations,
                explored_states: self.opportunity_evaluations,
                notes: vec![self.strategy.note().to_string()],
            },
            min_usable_side,
        )
    }
}

#[inline]
fn fast_contact_score(
    stock: &Sheet2D,
    placed_rects: &[Rect],
    x: u32,
    y: u32,
    width: u32,
    height: u32,
) -> u32 {
    let mut score = 0u32;
    let right = x.saturating_add(width);
    let bottom = y.saturating_add(height);
    if x == 0 || right == stock.width {
        score = score.saturating_add(height);
    }
    if y == 0 || bottom == stock.height {
        score = score.saturating_add(width);
    }
    for r in placed_rects {
        let rr = r.x.saturating_add(r.width);
        let rb = r.y.saturating_add(r.height);
        if r.x == right || rr == x {
            score = score.saturating_add(overlap_len(y, bottom, r.y, rb));
        }
        if r.y == bottom || rb == y {
            score = score.saturating_add(overlap_len(x, right, r.x, rr));
        }
    }
    score
}

#[inline]
fn carve_fast_in_place(
    sheet: &mut FastSheet,
    placed: Rect,
    sheet_width: u32,
    sheet_height: u32,
    sheet_kerf: u32,
    min_side: u32,
    scratch: &mut CarveScratch,
) -> FreeBounds {
    let inflated_left = placed.x.saturating_sub(sheet_kerf);
    let inflated_top = placed.y.saturating_sub(sheet_kerf);
    let inflated_right =
        placed.x.saturating_add(placed.width).saturating_add(sheet_kerf).min(sheet_width);
    let inflated_bottom =
        placed.y.saturating_add(placed.height).saturating_add(sheet_kerf).min(sheet_height);
    let carved = Rect {
        x: inflated_left,
        y: inflated_top,
        width: inflated_right - inflated_left,
        height: inflated_bottom - inflated_top,
    };

    if let [last] = sheet.free_rects.as_slice()
        && carved.contains(*last)
    {
        sheet.free_rects.clear();
        sheet.free_keys.clear();
        return FreeBounds::default();
    }

    let can_swar = sheet.can_swar && carved.width > 0 && carved.height > 0;
    let dual = if can_swar { pack_rect_overlap_dual(carved) } else { 0 };
    scratch.rects.clear();
    scratch.keys.clear();
    scratch.fragments.clear();

    let multi = sheet.free_rects.len() > 1;
    for (idx, &free_rect) in sheet.free_rects.iter().enumerate() {
        let hits = if can_swar {
            swar_contains(sheet.free_keys[idx], dual)
        } else {
            free_rect.intersects(carved)
        };
        if !hits {
            scratch.rects.push(free_rect);
            if sheet.can_swar {
                scratch.keys.push(sheet.free_keys[idx]);
            }
            continue;
        }
        let start = scratch.rects.len();
        split_free_rect(free_rect, carved, &mut scratch.rects, min_side);
        if sheet.can_swar {
            for &r in &scratch.rects[start..] {
                scratch.keys.push(pack_rect_swar(r));
            }
        }
        if multi {
            scratch.fragments.extend(start..scratch.rects.len());
        }
    }

    if !scratch.fragments.is_empty() {
        let rects = &scratch.rects;
        let keys = &scratch.keys;
        if sheet.can_swar {
            scratch.fragments.retain(|&index| {
                let rect = rects[index];
                if rect.width == 0 || rect.height == 0 {
                    return true;
                }
                let k = keys[index];
                keys[..index].iter().any(|&rk| swar_contains(rk, k))
                    || keys[index + 1..].iter().any(|&rk| rk != k && swar_contains(rk, k))
            });
        } else {
            scratch.fragments.retain(|&index| {
                let rect = rects[index];
                if rect.width == 0 || rect.height == 0 {
                    return true;
                }
                rects[..index].iter().any(|r| r.contains(rect))
                    || rects[index + 1..].iter().any(|r| r.contains(rect) && *r != rect)
            });
        }
        if !scratch.fragments.is_empty() {
            let mut rem_idx = 0usize;
            let mut write = 0usize;
            let len = scratch.rects.len();
            for read in 0..len {
                if rem_idx < scratch.fragments.len() && scratch.fragments[rem_idx] == read {
                    rem_idx += 1;
                    continue;
                }
                scratch.rects[write] = scratch.rects[read];
                if sheet.can_swar {
                    scratch.keys[write] = scratch.keys[read];
                }
                write += 1;
            }
            scratch.rects.truncate(write);
            if sheet.can_swar {
                scratch.keys.truncate(write);
            }
        }
    }

    std::mem::swap(&mut sheet.free_rects, &mut scratch.rects);
    std::mem::swap(&mut sheet.free_keys, &mut scratch.keys);
    FreeBounds::of(&sheet.free_rects)
}

fn choose_existing_fast(
    problem: &TwoDProblem,
    sheets: &[FastSheet],
    envs: &[FreeBounds],
    first_possible_sheet: usize,
    item: &ItemInstance2D,
    strategy: MaxRectsStrategy,
) -> Option<PlacementCandidate> {
    let early_exact = matches!(
        strategy,
        MaxRectsStrategy::BestAreaFit
            | MaxRectsStrategy::BestShortSideFit
            | MaxRectsStrategy::BestLongSideFit
    );
    let mut best: Option<PlacementCandidate> = None;
    for sheet_index in first_possible_sheet..sheets.len() {
        if !envs[sheet_index].permits(item) {
            continue;
        }
        let sheet = &sheets[sheet_index];
        let stock = &problem.sheets[sheet.stock_index];
        let mut orients = [(0u32, 0u32, false); 2];
        let mut oc = 0usize;
        for o in item.orientations_on(stock) {
            orients[oc] = o;
            oc += 1;
        }
        if oc == 0 {
            continue;
        }
        for (free_index, &free) in sheet.free_rects.iter().enumerate() {
            for &(width, height, rotated) in &orients[..oc] {
                if !free.fits(width, height) {
                    continue;
                }
                let area_waste = free.area().saturating_sub(u64::from(width) * u64::from(height));
                let dw = free.width - width;
                let dh = free.height - height;
                let short_side_fit = dw.min(dh);
                let long_side_fit = dw.max(dh);
                let contact = if strategy == MaxRectsStrategy::ContactPoint {
                    fast_contact_score(stock, &sheet.placed_rects, free.x, free.y, width, height)
                } else {
                    0
                };
                let cand = PlacementCandidate {
                    sheet_index,
                    free_index,
                    x: free.x,
                    y: free.y,
                    width,
                    height,
                    rotated,
                    area_waste,
                    short_side_fit,
                    long_side_fit,
                    bottom: free.y.saturating_add(height),
                    left: free.x,
                    contact_score: contact,
                };
                if best.as_ref().is_none_or(|b| compare_candidates(strategy, &cand, b).is_lt()) {
                    best = Some(cand);
                    if early_exact && area_waste == 0 && short_side_fit == 0 && long_side_fit == 0 {
                        return best;
                    }
                }
            }
        }
    }
    best
}

fn pack_fast_raw(
    problem: &TwoDProblem,
    items: &[ItemInstance2D],
    algorithm: &'static str,
    iterations: usize,
    strategy: MaxRectsStrategy,
    limit_sheets: Option<usize>,
) -> Option<FastPackResult> {
    let mut sheets: Vec<FastSheet> = Vec::new();
    let mut envs: Vec<FreeBounds> = Vec::new();
    let mut usage_counts = vec![0usize; problem.sheets.len()];
    let mut unplaced = Vec::new();
    let mut scratch = CarveScratch::new();
    let mut first_possible_sheet = 0usize;
    let mut previous = None;
    let mut total_sheet_area = 0u64;
    let mut total_used_area = 0u64;
    let mut total_cost = 0.0f64;
    let mut opportunity_evaluations = 0usize;

    let mut min_rem_side = vec![0u32; items.len()];
    let mut cur_min = u32::MAX;
    for idx in (0..items.len()).rev() {
        min_rem_side[idx] = if cur_min == u32::MAX { 0 } else { cur_min };
        cur_min = cur_min.min(items[idx].width.min(items[idx].height));
    }

    for (item_index, item) in items.iter().enumerate() {
        let geometry = (item.width, item.height, item.can_rotate, item.fixed_rotation);
        if previous != Some(geometry) {
            first_possible_sheet = 0;
            previous = Some(geometry);
        }
        if let Some(candidate) =
            choose_existing_fast(problem, &sheets, &envs, first_possible_sheet, item, strategy)
        {
            let si = candidate.sheet_index;
            let stock = &problem.sheets[sheets[si].stock_index];
            let (eff_w, eff_h) = crate::two_d::model::effective_bounds(stock);
            let placed = Rect {
                x: candidate.x,
                y: candidate.y,
                width: candidate.width,
                height: candidate.height,
            };
            sheets[si].placements.push(RawPlacement {
                item: item_index,
                x: placed.x,
                y: placed.y,
                width: placed.width,
                height: placed.height,
                rotated: candidate.rotated,
            });
            if strategy == MaxRectsStrategy::ContactPoint {
                sheets[si].placed_rects.push(placed);
            }
            total_used_area = total_used_area.saturating_add(placed.on_sheet_area(stock));
            envs[si] = carve_fast_in_place(
                &mut sheets[si],
                placed,
                eff_w,
                eff_h,
                stock.kerf,
                min_side_for(stock).max(min_rem_side[item_index]),
                &mut scratch,
            );
            continue;
        }

        if limit_sheets.is_some_and(|lim| sheets.len() >= lim) {
            return None;
        }
        first_possible_sheet = sheets.len();
        if let Some(candidate) = choose_new_sheet(
            problem,
            item,
            &usage_counts,
            strategy,
            &items[item_index + 1..],
            &mut opportunity_evaluations,
        ) {
            let stock = &problem.sheets[candidate.stock_index];
            let (eff_w, eff_h) = crate::two_d::model::effective_bounds(stock);
            let can_swar = eff_w <= SWAR_LANE_MAX && eff_h <= SWAR_LANE_MAX;
            let init_rect = Rect { x: 0, y: 0, width: eff_w, height: eff_h };
            let mut state = FastSheet {
                stock_index: candidate.stock_index,
                can_swar,
                free_rects: vec![init_rect],
                free_keys: if can_swar { vec![pack_rect_swar(init_rect)] } else { Vec::new() },
                placements: Vec::new(),
                placed_rects: Vec::new(),
            };
            let placed = Rect { x: 0, y: 0, width: candidate.width, height: candidate.height };
            state.placements.push(RawPlacement {
                item: item_index,
                x: 0,
                y: 0,
                width: placed.width,
                height: placed.height,
                rotated: candidate.rotated,
            });
            if strategy == MaxRectsStrategy::ContactPoint {
                state.placed_rects.push(placed);
            }
            let env = carve_fast_in_place(
                &mut state,
                placed,
                eff_w,
                eff_h,
                stock.kerf,
                min_side_for(stock).max(min_rem_side[item_index]),
                &mut scratch,
            );
            sheets.push(state);
            envs.push(env);
            usage_counts[candidate.stock_index] =
                usage_counts[candidate.stock_index].saturating_add(1);
            total_sheet_area =
                total_sheet_area.saturating_add(u64::from(stock.width) * u64::from(stock.height));
            total_used_area = total_used_area.saturating_add(placed.on_sheet_area(stock));
            total_cost += stock.cost;
        } else {
            unplaced.push(item_index);
        }
    }

    Some(FastPackResult {
        algorithm,
        iterations,
        opportunity_evaluations,
        strategy,
        sheets,
        unplaced,
        total_waste_area: total_sheet_area.saturating_sub(total_used_area),
        total_cost,
    })
}

/// Fast early-aborting multistart used by `solve_auto` when ties exist:
/// skips materialization and drop metrics unless a run strictly improves sheet count.
pub(super) fn solve_multistart_for_auto(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    incumbent_sheets: usize,
    lower_bound: usize,
) -> Option<TwoDSolution> {
    if incumbent_sheets <= lower_bound.max(1) {
        return None;
    }
    let mut items = problem.expanded_items();
    sort_items_descending(&mut items);
    let base_seed = options.seed.unwrap_or(0x4D41_5852_4543_5453);
    let runs = options.multistart_runs.max(1);
    let mut best_sheets = incumbent_sheets;
    let mut best_raw: Option<(usize, Vec<ItemInstance2D>, FastPackResult)> = None;
    for run in 0..runs {
        let mut rng = SmallRng::seed_from_u64(crate::parallel::iteration_seed(base_seed, run));
        let trial_items = multistart_ordered_items(&items, &mut rng);
        if let Some(raw) = pack_fast_raw(
            problem,
            &trial_items,
            "multi_start",
            run + 2,
            MaxRectsStrategy::BestAreaFit,
            Some(best_sheets),
        ) && raw.unplaced.is_empty()
            && raw.sheets.len() < best_sheets
        {
            best_sheets = raw.sheets.len();
            best_raw = Some((run, trial_items, raw));
            if best_sheets <= lower_bound.max(1) {
                break;
            }
        }
    }
    let (_, trial_items, raw) = best_raw?;
    let mut sol = raw.into_solution(problem, &trial_items, options.min_usable_side).ok()?;
    sol.metrics
        .notes
        .push("multistart randomizes tie ordering among similarly ranked items".to_string());
    sol.metrics.notes.push("multistart kept the best candidate".to_string());
    Some(sol)
}

/// Fast early-aborting sheet count check for sampled `rotation_search_for_auto`.
pub(super) fn pack_count_only(
    problem: &TwoDProblem,
    items: &[ItemInstance2D],
    limit_sheets: usize,
) -> Option<usize> {
    let raw = pack_fast_raw(
        problem,
        items,
        "rotation_search",
        1,
        MaxRectsStrategy::BestAreaFit,
        Some(limit_sheets),
    )?;
    raw.unplaced.is_empty().then_some(raw.sheets.len())
}

/// Run the four core MaxRects strategies (BAF, BSSF, BLSF, ContactPoint) sharing
/// a single item expansion/sort and computing `usable_drop_metrics` ONLY for
/// candidates that tie or beat the best `(unplaced, sheets, waste, cost)`.
pub(super) fn solve_fast_maxrects_ensemble(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Result<TwoDSolution> {
    let mut items = problem.expanded_items();
    sort_items_descending(&mut items);

    let specs = [
        (MaxRectsStrategy::BestAreaFit, "max_rects"),
        (MaxRectsStrategy::BestShortSideFit, "max_rects_best_short_side_fit"),
        (MaxRectsStrategy::BestLongSideFit, "max_rects_best_long_side_fit"),
        (MaxRectsStrategy::ContactPoint, "max_rects_contact_point"),
    ];
    let mut raws: Vec<FastPackResult> = Vec::with_capacity(specs.len());
    for (strategy, name) in specs {
        if let Some(raw) = pack_fast_raw(problem, &items, name, 1, strategy, None) {
            raws.push(raw);
        }
    }
    let best_key = raws.iter().map(FastPackResult::primary_key).min();
    let mut best: Option<TwoDSolution> = None;
    let mut last_err = None;
    for raw in raws {
        if best_key.is_some_and(|bk| raw.primary_key() > bk) {
            continue;
        }
        match raw.into_solution(problem, &items, options.min_usable_side) {
            Ok(sol) => {
                if best.as_ref().is_none_or(|b| sol.is_better_than(b)) {
                    best = Some(sol);
                }
            }
            Err(e) => last_err = Some(e),
        }
    }
    match best {
        Some(sol) => Ok(sol),
        None => Err(last_err.unwrap_or_else(|| {
            crate::BinPackingError::Unsupported("maxrects ensemble produced no solution".into())
        })),
    }
}

pub(super) fn pack_with_order(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    items: &[ItemInstance2D],
    algorithm: &str,
    iterations: usize,
    strategy: MaxRectsStrategy,
) -> Result<TwoDSolution> {
    if strategy != MaxRectsStrategy::DemandAware
        && let Some(raw) = pack_fast_raw(problem, items, "", iterations, strategy, None)
    {
        let mut sol = raw.into_solution(problem, items, options.min_usable_side)?;
        sol.algorithm = algorithm.to_string();
        return Ok(sol);
    }
    let mut sheets = Vec::<SheetState>::new();
    let mut usage_counts = vec![0_usize; problem.sheets.len()];
    let mut unplaced = Vec::new();
    let mut opportunity_evaluations = 0usize;
    let mut first_possible_sheet = 0;
    let mut previous = None;

    for (item_index, item) in items.iter().enumerate() {
        // A failed search rules out every current sheet for all consecutive
        // copies with the same geometry and permissions. Those sheets stay
        // unchanged until the run ends. Names and demand scores cannot make
        // an infeasible orientation fit.
        let geometry = (item.width, item.height, item.can_rotate, item.fixed_rotation);
        if previous != Some(geometry) {
            first_possible_sheet = 0;
            previous = Some(geometry);
        }
        if let Some(candidate) = choose_existing_candidate(
            problem,
            &sheets,
            first_possible_sheet,
            item,
            strategy,
            &items[item_index + 1..],
            &mut opportunity_evaluations,
        ) {
            let stock_index = sheets[candidate.sheet_index].stock_index;
            let sheet_def = &problem.sheets[stock_index];
            let (eff_w, eff_h) = crate::two_d::model::effective_bounds(sheet_def);
            place_candidate(
                &mut sheets[candidate.sheet_index],
                eff_w,
                eff_h,
                sheet_def.kerf,
                min_side_for(sheet_def),
                item,
                candidate,
            );
            continue;
        }

        first_possible_sheet = sheets.len();
        if let Some(candidate) = choose_new_sheet(
            problem,
            item,
            &usage_counts,
            strategy,
            &items[item_index + 1..],
            &mut opportunity_evaluations,
        ) {
            let stock = &problem.sheets[candidate.stock_index];
            let (eff_w, eff_h) = crate::two_d::model::effective_bounds(stock);
            let mut state = SheetState {
                stock_index: candidate.stock_index,
                bounds: FreeBounds::default(),
                free_rects: vec![Rect { x: 0, y: 0, width: eff_w, height: eff_h }],
                placements: Vec::new(),
            };

            place_candidate(
                &mut state,
                eff_w,
                eff_h,
                stock.kerf,
                min_side_for(stock),
                item,
                PlacementCandidate {
                    sheet_index: 0,
                    free_index: 0,
                    x: 0,
                    y: 0,
                    width: candidate.width,
                    height: candidate.height,
                    rotated: candidate.rotated,
                    area_waste: candidate.area_waste,
                    short_side_fit: candidate.short_side_fit,
                    long_side_fit: candidate.long_side_fit,
                    bottom: candidate.bottom,
                    left: candidate.left,
                    contact_score: candidate.contact_score,
                },
            );

            sheets.push(state);
            usage_counts[candidate.stock_index] =
                usage_counts[candidate.stock_index].saturating_add(1);
        } else {
            unplaced.push(item.clone());
        }
    }

    let layouts =
        sheets.into_iter().map(|sheet| (sheet.stock_index, sheet.placements)).collect::<Vec<_>>();

    TwoDSolution::from_layouts(
        algorithm.to_string(),
        false,
        &problem.sheets,
        layouts,
        unplaced,
        SolverMetrics2D {
            iterations,
            explored_states: opportunity_evaluations,
            notes: vec![strategy.note().to_string()],
        },
        options.min_usable_side,
    )
}

fn choose_existing_candidate(
    problem: &TwoDProblem,
    sheets: &[SheetState],
    first_possible_sheet: usize,
    item: &ItemInstance2D,
    strategy: MaxRectsStrategy,
    remaining_items: &[ItemInstance2D],
    opportunity_evaluations: &mut usize,
) -> Option<PlacementCandidate> {
    let candidates = sheets
        .iter()
        .enumerate()
        .skip(first_possible_sheet)
        .filter(|(_, sheet)| sheet.bounds.permits(item))
        .flat_map(|(sheet_index, sheet)| {
            sheet.free_rects.iter().enumerate().flat_map(move |(free_index, free)| {
                item.orientations_on(&problem.sheets[sheet.stock_index])
                    .filter(move |(width, height, _)| free.fits(*width, *height))
                    .map(move |(width, height, rotated)| {
                        build_candidate(
                            strategy,
                            problem,
                            sheet,
                            sheet_index,
                            free_index,
                            Oriented { width, height, rotated },
                        )
                    })
            })
        });
    if strategy != MaxRectsStrategy::DemandAware {
        return candidates.min_by(|left, right| compare_candidates(strategy, left, right));
    }
    let shortlist = bounded_shortlist(candidates, |a, b| {
        compare_candidates(MaxRectsStrategy::BestAreaFit, a, b)
    });
    shortlist.into_iter().min_by_key(|candidate| {
        *opportunity_evaluations += 1;
        let sheet = &sheets[candidate.sheet_index];
        let stock = &problem.sheets[sheet.stock_index];
        let (width, height) = super::model::effective_bounds(stock);
        let after = carved_free_rects(
            &sheet.free_rects,
            Rect {
                x: candidate.x,
                y: candidate.y,
                width: candidate.width,
                height: candidate.height,
            },
            width,
            height,
            stock.kerf,
            min_side_for(stock),
        );
        opportunity_loss(&sheet.free_rects, &after, remaining_items, stock)
    })
}

fn choose_new_sheet(
    problem: &TwoDProblem,
    item: &ItemInstance2D,
    usage_counts: &[usize],
    strategy: MaxRectsStrategy,
    remaining_items: &[ItemInstance2D],
    opportunity_evaluations: &mut usize,
) -> Option<NewSheetCandidate> {
    let mut raw: Vec<(usize, u32, u32, bool)> = Vec::with_capacity(problem.sheets.len() * 2);
    for (stock_index, sheet) in problem.sheets.iter().enumerate() {
        if sheet.quantity.map(|quantity| usage_counts[stock_index] < quantity).unwrap_or(true) {
            for (width, height, rotated) in item.orientations_on(sheet) {
                raw.push((stock_index, width, height, rotated));
            }
        }
    }
    if raw.is_empty() {
        return None;
    }
    let need_projection = raw.len() > 1;
    let candidates = raw.into_iter().map(|(stock_index, width, height, rotated)| {
        let sheet = &problem.sheets[stock_index];
        let (eff_w, eff_h) = crate::two_d::model::effective_bounds(sheet);
        NewSheetCandidate {
            stock_index,
            width,
            height,
            rotated,
            projected_fit_count: if need_projection {
                projected_fresh_sheet_fit_count(problem, sheet, width, height, remaining_items)
            } else {
                0
            },
            cost: sheet.cost,
            area_waste: u64::from(eff_w) * u64::from(eff_h) - u64::from(width) * u64::from(height),
            short_side_fit: eff_w.saturating_sub(width).min(eff_h.saturating_sub(height)),
            long_side_fit: eff_w.saturating_sub(width).max(eff_h.saturating_sub(height)),
            bottom: height,
            left: 0,
            contact_score: width.saturating_add(height),
        }
    });
    if strategy != MaxRectsStrategy::DemandAware {
        return candidates
            .min_by(|left, right| compare_new_sheet_candidates(strategy, left, right));
    }
    let shortlist = bounded_shortlist(candidates, |a, b| {
        compare_new_sheet_candidates(MaxRectsStrategy::BestAreaFit, a, b)
    });
    shortlist.into_iter().min_by_key(|candidate| {
        *opportunity_evaluations += 1;
        let stock = &problem.sheets[candidate.stock_index];
        let (width, height) = super::model::effective_bounds(stock);
        let before = [Rect { x: 0, y: 0, width, height }];
        let after = carved_free_rects(
            &before,
            Rect { x: 0, y: 0, width: candidate.width, height: candidate.height },
            width,
            height,
            stock.kerf,
            min_side_for(stock),
        );
        opportunity_loss(&before, &after, remaining_items, stock)
    })
}

// Keep at most 16 geometric candidates before demand scoring. Stable sorting
// preserves deterministic geometry/enumeration ties. Memory is O(16).
fn bounded_shortlist<T>(
    candidates: impl Iterator<Item = T>,
    compare: impl Fn(&T, &T) -> Ordering,
) -> Vec<T> {
    let mut retained = Vec::new();
    for candidate in candidates {
        retained.push(candidate);
        retained.sort_by(&compare);
        retained.truncate(16);
    }
    retained
}

// A single-rectangle grid is a feasible capacity estimate. Taking the maximum
// instead of summing maximal rectangles never double-counts their overlap. It
// can underestimate separated cavities and mixed orientations, so it is only
// a heuristic. Kerf separates adjacent grid cells; the edge has no extra kerf.
fn cavity_capacity(rects: &[Rect], item: &ItemInstance2D, stock: &Sheet2D) -> u64 {
    let kerf = stock.kerf;
    rects
        .iter()
        .flat_map(|r| {
            item.orientations_on(stock).map(move |(w, h, _)| {
                ((u64::from(r.width) + u64::from(kerf)) / (u64::from(w) + u64::from(kerf)))
                    .saturating_mul(
                        (u64::from(r.height) + u64::from(kerf)) / (u64::from(h) + u64::from(kerf)),
                    )
            })
        })
        .max()
        .unwrap_or(0)
}

// O(R^2 + R F) for R remaining pieces and F free rectangles. The public opt-in
// boundary caps R at 128. Repeated instances contribute repeated opportunity.
fn opportunity_loss(
    before: &[Rect],
    after: &[Rect],
    remaining: &[ItemInstance2D],
    stock: &Sheet2D,
) -> (usize, u64) {
    let mut lost_last = 0usize;
    let mut capacity_loss = 0u64;
    for (index, item) in remaining.iter().enumerate() {
        if remaining[..index].iter().any(|p| p.name == item.name) {
            continue;
        }
        let quantity = remaining.iter().filter(|p| p.name == item.name).count();
        let old = cavity_capacity(before, item, stock).min(quantity as u64);
        let new = cavity_capacity(after, item, stock).min(quantity as u64);
        lost_last += if old > 0 && new == 0 { quantity } else { 0 };
        capacity_loss = capacity_loss.saturating_add(old.saturating_sub(new));
    }
    (lost_last, capacity_loss)
}

#[derive(Debug, Clone, Copy)]
struct Oriented {
    width: u32,
    height: u32,
    rotated: bool,
}

fn build_candidate(
    strategy: MaxRectsStrategy,
    problem: &TwoDProblem,
    sheet: &SheetState,
    sheet_index: usize,
    free_index: usize,
    oriented: Oriented,
) -> PlacementCandidate {
    let free = sheet.free_rects[free_index];
    let Oriented { width, height, rotated } = oriented;
    let x = free.x;
    let y = free.y;
    PlacementCandidate {
        sheet_index,
        free_index,
        x,
        y,
        width,
        height,
        rotated,
        area_waste: free.area().saturating_sub(u64::from(width) * u64::from(height)),
        short_side_fit: free.width.saturating_sub(width).min(free.height.saturating_sub(height)),
        long_side_fit: free.width.saturating_sub(width).max(free.height.saturating_sub(height)),
        bottom: y.saturating_add(height),
        left: x,
        // Only the contact strategy uses this O(placements) scan.
        contact_score: if strategy == MaxRectsStrategy::ContactPoint {
            contact_score(problem, sheet, x, y, width, height)
        } else {
            0
        },
    }
}

fn place_candidate(
    sheet: &mut SheetState,
    sheet_width: u32,
    sheet_height: u32,
    sheet_kerf: u32,
    min_side: u32,
    item: &ItemInstance2D,
    candidate: PlacementCandidate,
) {
    // `candidate.x`/`candidate.y` are always equal to the chosen free rect's top-left
    // corner by construction — both `build_candidate` and the new-sheet path pin
    // placements to `(free.x, free.y)`.
    let placed =
        Rect { x: candidate.x, y: candidate.y, width: candidate.width, height: candidate.height };

    sheet.placements.push(Placement2D {
        name: item.name.clone(),
        x: placed.x,
        y: placed.y,
        width: placed.width,
        height: placed.height,
        rotated: candidate.rotated,
    });

    sheet.free_rects = carved_free_rects(
        &sheet.free_rects,
        placed,
        sheet_width,
        sheet_height,
        sheet_kerf,
        min_side,
    );
    sheet.bounds = FreeBounds::of(&sheet.free_rects);
}

// O(F + S * F) for F input rectangles and S split fragments (at most 4F).
// Unchanged rectangles were already maximal. No fragment can contain one,
// because then its parent would also have contained it before the cut.
fn carved_free_rects(
    free_rects: &[Rect],
    placed: Rect,
    sheet_width: u32,
    sheet_height: u32,
    sheet_kerf: u32,
    min_side: u32,
) -> Vec<Rect> {
    // The "kerf-inflated" footprint that carves out of free space. It extends
    // by `kerf` on all four sides of the placed rect, clipped to the sheet
    // boundary — the factory edge is not a cut (D3). Inflating on every side
    // (not just right and bottom) is necessary because MaxRects may place
    // items in non-bottom-left order, so a free region can exist to the
    // left of or above an already-placed item; that region must also be
    // kerf-shrunken against the placement.
    let inflated_left = placed.x.saturating_sub(sheet_kerf);
    let inflated_top = placed.y.saturating_sub(sheet_kerf);
    let inflated_right =
        placed.x.saturating_add(placed.width).saturating_add(sheet_kerf).min(sheet_width);
    let inflated_bottom =
        placed.y.saturating_add(placed.height).saturating_add(sheet_kerf).min(sheet_height);
    let carved = Rect {
        x: inflated_left,
        y: inflated_top,
        width: inflated_right - inflated_left,
        height: inflated_bottom - inflated_top,
    };

    // A final exact fill leaves no free storage to allocate or retain.
    if let [last] = free_rects
        && carved.contains(*last)
    {
        return Vec::new();
    }
    let mut result = Vec::with_capacity(free_rects.len() + 2);
    let mut fragments = Vec::new();
    for &free_rect in free_rects {
        if !free_rect.intersects(carved) {
            result.push(free_rect);
            continue;
        }

        let start = result.len();
        split_free_rect(free_rect, carved, &mut result, min_side);
        // The children of a single parent never contain each other.
        if free_rects.len() > 1 {
            fragments.extend(start..result.len());
        }
    }

    prune_contained_rects(&mut result, fragments);
    result
}

fn push_free_rect(target: &mut Vec<Rect>, rect: Rect, min_side: u32) {
    // The strict split comparisons already guarantee positive dimensions.
    if rect.width >= min_side && rect.height >= min_side {
        target.push(rect);
    }
}

fn split_free_rect(free: Rect, used: Rect, target: &mut Vec<Rect>, min_side: u32) {
    let free_right = free.x + free.width;
    let free_bottom = free.y + free.height;
    let used_right = used.x + used.width;
    let used_bottom = used.y + used.height;
    let overlap_left = free.x.max(used.x);
    let overlap_top = free.y.max(used.y);
    let overlap_right = free_right.min(used_right);
    let overlap_bottom = free_bottom.min(used_bottom);

    if overlap_left > free.x {
        push_free_rect(
            target,
            Rect { x: free.x, y: free.y, width: overlap_left - free.x, height: free.height },
            min_side,
        );
    }

    if overlap_right < free_right {
        push_free_rect(
            target,
            Rect {
                x: overlap_right,
                y: free.y,
                width: free_right - overlap_right,
                height: free.height,
            },
            min_side,
        );
    }

    if overlap_top > free.y {
        push_free_rect(
            target,
            Rect { x: free.x, y: free.y, width: free.width, height: overlap_top - free.y },
            min_side,
        );
    }

    if overlap_bottom < free_bottom {
        push_free_rect(
            target,
            Rect {
                x: free.x,
                y: overlap_bottom,
                width: free.width,
                height: free_bottom - overlap_bottom,
            },
            min_side,
        );
    }
}

/// Upper bound for 4-lane 32-bit SWAR `u128` coordinate packing.
/// Every validated 2D coordinate (`<= 1 << 30`, plus kerf) fits in `0..=LANE_MAX`,
/// leaving bit 31 of each 32-bit lane free as a borrow-preventing guard bit.
pub(super) const SWAR_LANE_MAX: u32 = (1u32 << 31) - 1;
const SWAR_GUARD: u128 = 0x8000_0000_8000_0000_8000_0000_8000_0000;

/// Pack `[right, bottom, LANE_MAX - x, LANE_MAX - y]` into four 32-bit lanes of a `u128`.
/// Valid whenever `r.x + r.width <= SWAR_LANE_MAX` and `r.y + r.height <= SWAR_LANE_MAX`.
#[inline(always)]
pub(super) fn pack_rect_swar(r: Rect) -> u128 {
    let right = u128::from(r.x + r.width);
    let bottom = u128::from(r.y + r.height);
    let inv_x = u128::from(SWAR_LANE_MAX - r.x);
    let inv_y = u128::from(SWAR_LANE_MAX - r.y);
    right | (bottom << 32) | (inv_x << 64) | (inv_y << 96)
}

/// Branchless 4-lane SWAR test: returns `true` iff `outer.contains(inner)`.
///
/// Since every lane lies in `[0, 2^31 - 1]`, `(a_k + 2^31) - b_k` lies in
/// `[1, 2^32 - 1]` (never borrows across lanes), with bit 31 set iff `a_k >= b_k`.
#[inline(always)]
pub(super) fn swar_contains(outer: u128, inner: u128) -> bool {
    (((outer | SWAR_GUARD) - inner) & SWAR_GUARD) == SWAR_GUARD
}

/// Pack the intersection dual `[x + 1, y + 1, LANE_MAX - right + 1, LANE_MAX - bottom + 1]`
/// for a positive-area rectangle so `swar_contains(pack_rect_swar(a), dual)` iff `a.intersects(b)`.
#[inline(always)]
pub(super) fn pack_rect_overlap_dual(b: Rect) -> u128 {
    let x1 = u128::from(b.x + 1);
    let y1 = u128::from(b.y + 1);
    let inv_r = u128::from(SWAR_LANE_MAX - (b.x + b.width) + 1);
    let inv_b = u128::from(SWAR_LANE_MAX - (b.y + b.height) + 1);
    x1 | (y1 << 32) | (inv_r << 64) | (inv_b << 96)
}

// `fragments` lists the indices to check in increasing order. Reuse that
// buffer for deletions and retain the original free-index tie order.
fn prune_contained_rects(rects: &mut Vec<Rect>, mut fragments: Vec<usize>) {
    // Drop a rect if some *other* rect strictly contains it, OR if an earlier
    // rect in the list is equal to it (deduplication). The earlier-index
    // tie-break is load-bearing: without it, two identical rects would each
    // see the other as a container and both would be dropped, silently losing
    // that region of free space.
    if fragments.is_empty() {
        return;
    }
    let can_swar = rects.iter().all(|r| {
        r.x.saturating_add(r.width) <= SWAR_LANE_MAX
            && r.y.saturating_add(r.height) <= SWAR_LANE_MAX
    });
    if can_swar && rects.len() <= 64 {
        let mut keys = [0u128; 64];
        for (dst, &r) in keys.iter_mut().zip(rects.iter()) {
            *dst = pack_rect_swar(r);
        }
        let keys = &keys[..rects.len()];
        fragments.retain(|&index| {
            let rect = rects[index];
            if rect.width == 0 || rect.height == 0 {
                return true;
            }
            let k = keys[index];
            keys[..index].iter().any(|&rk| swar_contains(rk, k))
                || keys[index + 1..].iter().any(|&rk| rk != k && swar_contains(rk, k))
        });
    } else if can_swar {
        fragments.retain(|&index| {
            let rect = rects[index];
            if rect.width == 0 || rect.height == 0 {
                return true;
            }
            let k = pack_rect_swar(rect);
            rects[..index].iter().any(|&r| swar_contains(pack_rect_swar(r), k))
                || rects[index + 1..]
                    .iter()
                    .any(|&r| r != rect && swar_contains(pack_rect_swar(r), k))
        });
    } else {
        fragments.retain(|&index| {
            let rect = rects[index];
            if rect.width == 0 || rect.height == 0 {
                return true;
            }
            rects[..index].iter().any(|r| r.contains(rect))
                || rects[index + 1..].iter().any(|r| r.contains(rect) && *r != rect)
        });
    }
    if fragments.is_empty() {
        return;
    }

    let mut removals = fragments.into_iter().peekable();
    let mut index = 0;
    rects.retain(|_| {
        let keep = removals.next_if_eq(&index).is_none();
        index += 1;
        keep
    });
}

fn contact_score(
    problem: &TwoDProblem,
    sheet: &SheetState,
    x: u32,
    y: u32,
    width: u32,
    height: u32,
) -> u32 {
    let sheet_def = &problem.sheets[sheet.stock_index];
    let mut score = 0_u32;

    if x == 0 || x.saturating_add(width) == sheet_def.width {
        score = score.saturating_add(height);
    }
    if y == 0 || y.saturating_add(height) == sheet_def.height {
        score = score.saturating_add(width);
    }

    for placement in &sheet.placements {
        if placement.x == x.saturating_add(width)
            || placement.x.saturating_add(placement.width) == x
        {
            score = score.saturating_add(overlap_len(
                y,
                y.saturating_add(height),
                placement.y,
                placement.y.saturating_add(placement.height),
            ));
        }
        if placement.y == y.saturating_add(height)
            || placement.y.saturating_add(placement.height) == y
        {
            score = score.saturating_add(overlap_len(
                x,
                x.saturating_add(width),
                placement.x,
                placement.x.saturating_add(placement.width),
            ));
        }
    }

    score
}

fn overlap_len(start_a: u32, end_a: u32, start_b: u32, end_b: u32) -> u32 {
    end_a.min(end_b).saturating_sub(start_a.max(start_b))
}

#[derive(Debug, Clone, Copy)]
struct CandidateMetrics {
    area_waste: u64,
    short_side_fit: u32,
    long_side_fit: u32,
    bottom: u32,
    left: u32,
    contact_score: u32,
}

impl PlacementCandidate {
    fn metrics(&self) -> CandidateMetrics {
        CandidateMetrics {
            area_waste: self.area_waste,
            short_side_fit: self.short_side_fit,
            long_side_fit: self.long_side_fit,
            bottom: self.bottom,
            left: self.left,
            contact_score: self.contact_score,
        }
    }
}

impl NewSheetCandidate {
    fn metrics(&self) -> CandidateMetrics {
        CandidateMetrics {
            area_waste: self.area_waste,
            short_side_fit: self.short_side_fit,
            long_side_fit: self.long_side_fit,
            bottom: self.bottom,
            left: self.left,
            contact_score: self.contact_score,
        }
    }
}

fn compare_candidates(
    strategy: MaxRectsStrategy,
    left: &PlacementCandidate,
    right: &PlacementCandidate,
) -> Ordering {
    strategy
        .compare(left.metrics(), right.metrics())
        .then_with(|| left.sheet_index.cmp(&right.sheet_index))
        .then_with(|| left.free_index.cmp(&right.free_index))
}

fn compare_new_sheet_candidates(
    strategy: MaxRectsStrategy,
    left: &NewSheetCandidate,
    right: &NewSheetCandidate,
) -> Ordering {
    right
        .projected_fit_count
        .cmp(&left.projected_fit_count)
        .then_with(|| strategy.compare(left.metrics(), right.metrics()))
        .then_with(|| left.cost.total_cmp(&right.cost))
        .then_with(|| left.stock_index.cmp(&right.stock_index))
}

pub(super) fn sort_items_descending(items: &mut [ItemInstance2D]) {
    items.sort_by(|left, right| {
        // Widen to u64 — u32 * u32 can overflow at MAX_DIMENSION = 1 << 30.
        let left_area = u64::from(left.width) * u64::from(left.height);
        let right_area = u64::from(right.width) * u64::from(right.height);
        right_area
            .cmp(&left_area)
            .then_with(|| right.width.max(right.height).cmp(&left.width.max(left.height)))
    });
}

impl MaxRectsStrategy {
    fn compare(self, left: CandidateMetrics, right: CandidateMetrics) -> Ordering {
        match self {
            Self::BestAreaFit | Self::DemandAware => left
                .area_waste
                .cmp(&right.area_waste)
                .then_with(|| left.short_side_fit.cmp(&right.short_side_fit))
                .then_with(|| left.long_side_fit.cmp(&right.long_side_fit)),
            Self::BestShortSideFit => left
                .short_side_fit
                .cmp(&right.short_side_fit)
                .then_with(|| left.long_side_fit.cmp(&right.long_side_fit))
                .then_with(|| left.area_waste.cmp(&right.area_waste)),
            Self::BestLongSideFit => left
                .long_side_fit
                .cmp(&right.long_side_fit)
                .then_with(|| left.short_side_fit.cmp(&right.short_side_fit))
                .then_with(|| left.area_waste.cmp(&right.area_waste)),
            Self::BottomLeft => left
                .bottom
                .cmp(&right.bottom)
                .then_with(|| left.left.cmp(&right.left))
                .then_with(|| left.area_waste.cmp(&right.area_waste)),
            Self::ContactPoint => right
                .contact_score
                .cmp(&left.contact_score)
                .then_with(|| left.area_waste.cmp(&right.area_waste))
                .then_with(|| left.short_side_fit.cmp(&right.short_side_fit)),
        }
    }

    fn note(self) -> &'static str {
        match self {
            Self::BestAreaFit => "best-area-fit with free-rectangle splitting",
            Self::BestShortSideFit => "best-short-side-fit MaxRects with free-rectangle splitting",
            Self::BestLongSideFit => "best-long-side-fit MaxRects with free-rectangle splitting",
            Self::BottomLeft => "bottom-left MaxRects with free-rectangle splitting",
            Self::ContactPoint => "contact-point MaxRects with free-rectangle splitting",
            Self::DemandAware => "bounded remaining-demand opportunity loss over free geometry",
        }
    }
}

#[cfg(test)]
mod tests {
    use rand::{SeedableRng, rngs::SmallRng};

    use crate::two_d::{RectDemand2D, Sheet2D, TwoDOptions, TwoDProblem};

    use super::{
        CandidateMetrics, ItemInstance2D, MaxRectsStrategy, Rect, multistart_ordered_items,
        overlap_len, solve_maxrects, solve_maxrects_blsf, solve_maxrects_bottom_left,
        solve_maxrects_bssf, solve_maxrects_contact_point, solve_multistart,
    };

    #[test]
    fn maxrects_packs_simple_case_into_one_sheet() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".to_string(),
                width: 10,
                height: 10,
                cost: 1.0,
                quantity: None,
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![
                RectDemand2D {
                    name: "A".to_string(),
                    width: 5,
                    height: 5,
                    quantity: 2,
                    can_rotate: true,
                },
                RectDemand2D {
                    name: "B".to_string(),
                    width: 5,
                    height: 5,
                    quantity: 2,
                    can_rotate: true,
                },
            ],
        };

        let solution = solve_maxrects(&problem, &TwoDOptions::default()).expect("pack");
        assert_eq!(solution.sheet_count, 1);
        assert!(solution.unplaced.is_empty());
    }

    #[test]
    fn multistart_ordering_is_seeded_and_explores_tie_groups() {
        let items = vec![
            ItemInstance2D {
                fixed_rotation: None,
                name: "A".to_string(),
                width: 10,
                height: 10,
                can_rotate: true,
            },
            ItemInstance2D {
                fixed_rotation: None,
                name: "B".to_string(),
                width: 10,
                height: 10,
                can_rotate: true,
            },
            ItemInstance2D {
                fixed_rotation: None,
                name: "C".to_string(),
                width: 10,
                height: 10,
                can_rotate: true,
            },
            ItemInstance2D {
                fixed_rotation: None,
                name: "D".to_string(),
                width: 10,
                height: 10,
                can_rotate: true,
            },
        ];

        let mut first_rng = SmallRng::seed_from_u64(7);
        let mut repeat_rng = SmallRng::seed_from_u64(7);
        let mut different_rng = SmallRng::seed_from_u64(8);

        let first = multistart_ordered_items(&items, &mut first_rng);
        let repeated = multistart_ordered_items(&items, &mut repeat_rng);
        let different = multistart_ordered_items(&items, &mut different_rng);

        assert_eq!(first, repeated);
        assert_ne!(first, different);
    }

    #[test]
    fn maxrects_marks_items_unplaced_when_sheet_inventory_runs_out() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".to_string(),
                width: 6,
                height: 6,
                cost: 1.0,
                quantity: Some(1),
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![RectDemand2D {
                name: "panel".to_string(),
                width: 6,
                height: 6,
                quantity: 2,
                can_rotate: false,
            }],
        };

        let solution = solve_maxrects(&problem, &TwoDOptions::default()).expect("pack");
        assert_eq!(solution.sheet_count, 1);
        assert_eq!(solution.unplaced.len(), 1);
    }

    #[test]
    fn repeated_copies_revisit_earlier_sheets_when_rotation_changes() {
        // Two 7x3 parts leave a 3x7 slot on each sheet. The fifth part
        // fails, then both slots become usable when rotation is allowed.
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "s".into(),
                width: 10,
                height: 7,
                cost: 1.0,
                quantity: Some(2),
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: (0..7)
                .map(|i| RectDemand2D {
                    name: i.to_string(),
                    width: 7,
                    height: 3,
                    quantity: 1,
                    can_rotate: i >= 5,
                })
                .collect(),
        };
        let mut items = problem.expanded_items();
        for fixed in [false, true] {
            if fixed {
                for item in &mut items {
                    item.fixed_rotation = Some(item.can_rotate);
                    item.can_rotate = true;
                }
            }
            for strategy in [MaxRectsStrategy::BestAreaFit, MaxRectsStrategy::DemandAware] {
                let solution = super::pack_with_order(
                    &problem,
                    &TwoDOptions::default(),
                    &items,
                    "test",
                    1,
                    strategy,
                )
                .expect("pack with two sheets");
                assert_eq!(solution.unplaced.len(), 1);
                assert_eq!(solution.unplaced[0].name, "4");
                assert_eq!(solution.sheet_count, 2);
                for (i, layout) in solution.layouts.iter().enumerate() {
                    let p = &layout.placements[2];
                    assert_eq!(p.name, (i + 5).to_string());
                    assert_eq!((p.x, p.y, p.rotated), (7, 0, true));
                }
            }
        }
    }

    #[test]
    fn multistart_can_improve_on_the_initial_maxrects_layout() {
        let problem = TwoDProblem {
            sheets: vec![
                Sheet2D {
                    name: "s0".to_string(),
                    width: 25,
                    height: 21,
                    cost: 1.0,
                    quantity: None,
                    kerf: 0,
                    edge_kerf_relief: false,
                },
                Sheet2D {
                    name: "s1".to_string(),
                    width: 9,
                    height: 11,
                    cost: 2.0,
                    quantity: None,
                    kerf: 0,
                    edge_kerf_relief: false,
                },
                Sheet2D {
                    name: "s2".to_string(),
                    width: 23,
                    height: 15,
                    cost: 2.0,
                    quantity: None,
                    kerf: 0,
                    edge_kerf_relief: false,
                },
            ],
            demands: vec![
                RectDemand2D {
                    name: "d0".to_string(),
                    width: 12,
                    height: 9,
                    quantity: 2,
                    can_rotate: true,
                },
                RectDemand2D {
                    name: "d1".to_string(),
                    width: 13,
                    height: 20,
                    quantity: 2,
                    can_rotate: false,
                },
                RectDemand2D {
                    name: "d2".to_string(),
                    width: 20,
                    height: 11,
                    quantity: 1,
                    can_rotate: true,
                },
                RectDemand2D {
                    name: "d3".to_string(),
                    width: 12,
                    height: 9,
                    quantity: 2,
                    can_rotate: false,
                },
            ],
        };

        let options = TwoDOptions { seed: Some(11), ..TwoDOptions::default() };
        let baseline = solve_maxrects(&problem, &options).expect("baseline");
        let multistart = solve_multistart(&problem, &options).expect("multistart");

        assert!(multistart.is_better_than(&baseline));
    }

    #[test]
    fn multistart_uses_a_stable_default_seed() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".to_string(),
                width: 10,
                height: 10,
                cost: 1.0,
                quantity: None,
                kerf: 0,
                edge_kerf_relief: false,
            }],
            demands: vec![
                RectDemand2D {
                    name: "A".to_string(),
                    width: 5,
                    height: 5,
                    quantity: 2,
                    can_rotate: true,
                },
                RectDemand2D {
                    name: "B".to_string(),
                    width: 5,
                    height: 5,
                    quantity: 2,
                    can_rotate: true,
                },
            ],
        };

        let first = solve_multistart(&problem, &TwoDOptions::default()).expect("first");
        let second = solve_multistart(&problem, &TwoDOptions::default()).expect("second");

        assert_eq!(first.layouts, second.layouts);
        assert_eq!(first.total_waste_area, second.total_waste_area);
        assert_eq!(first.metrics.notes, second.metrics.notes);
    }

    #[test]
    fn explicit_maxrects_variants_are_available() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "sheet".to_string(),
                width: 10,
                height: 10,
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
                    width: 4,
                    height: 6,
                    quantity: 1,
                    can_rotate: false,
                },
            ],
        };

        let bssf = solve_maxrects_bssf(&problem, &TwoDOptions::default()).expect("bssf");
        let blsf = solve_maxrects_blsf(&problem, &TwoDOptions::default()).expect("blsf");
        let bottom_left =
            solve_maxrects_bottom_left(&problem, &TwoDOptions::default()).expect("bottom-left");
        let contact =
            solve_maxrects_contact_point(&problem, &TwoDOptions::default()).expect("contact");

        assert_eq!(bssf.algorithm, "max_rects_best_short_side_fit");
        assert_eq!(blsf.algorithm, "max_rects_best_long_side_fit");
        assert_eq!(bottom_left.algorithm, "max_rects_bottom_left");
        assert_eq!(contact.algorithm, "max_rects_contact_point");
        assert!(bssf.unplaced.is_empty());
        assert!(blsf.unplaced.is_empty());
        assert!(bottom_left.unplaced.is_empty());
        assert!(contact.unplaced.is_empty());
    }

    /// Differential ranking test for `MaxRectsStrategy::compare`. With two
    /// crafted metric sets that differ on each axis, every strategy should
    /// pick a different winner consistent with its documented priority.
    #[test]
    fn maxrects_strategy_compare_picks_per_strategy_primary_key() {
        use std::cmp::Ordering;

        // `left` is better on area_waste but worse on every side-fit and
        // contact metric. `right` is the opposite.
        let left = CandidateMetrics {
            area_waste: 10,
            short_side_fit: 50,
            long_side_fit: 50,
            bottom: 100,
            left: 100,
            contact_score: 1,
        };
        let right = CandidateMetrics {
            area_waste: 100,
            short_side_fit: 5,
            long_side_fit: 5,
            bottom: 10,
            left: 10,
            contact_score: 99,
        };

        // BestAreaFit ranks by area_waste first → left wins (smaller waste).
        assert_eq!(MaxRectsStrategy::BestAreaFit.compare(left, right), Ordering::Less);

        // BestShortSideFit ranks by short_side_fit first → right wins.
        assert_eq!(MaxRectsStrategy::BestShortSideFit.compare(left, right), Ordering::Greater);

        // BestLongSideFit ranks by long_side_fit first → right wins.
        assert_eq!(MaxRectsStrategy::BestLongSideFit.compare(left, right), Ordering::Greater);

        // BottomLeft ranks by bottom (then left) → right wins (lower y).
        assert_eq!(MaxRectsStrategy::BottomLeft.compare(left, right), Ordering::Greater);

        // ContactPoint inverts the comparison: higher contact_score wins, so
        // right (score 99) should beat left (score 1).
        assert_eq!(MaxRectsStrategy::ContactPoint.compare(left, right), Ordering::Greater);
    }

    /// `overlap_len` is the half-open interval overlap helper used by
    /// `contact_score`. Pin down every branch so a sign flip or a swap of
    /// `min`/`max` cannot slip through silently.
    #[test]
    fn overlap_len_half_open_interval_semantics() {
        // Fully overlapping intervals.
        assert_eq!(overlap_len(0, 10, 0, 10), 10);

        // A is fully inside B.
        assert_eq!(overlap_len(3, 7, 0, 10), 4);

        // Partial overlap on the right side of A.
        assert_eq!(overlap_len(0, 5, 3, 10), 2);

        // Partial overlap on the left side of A.
        assert_eq!(overlap_len(3, 10, 0, 5), 2);

        // Touching at a single point: [0, 5) and [5, 10) do not overlap.
        assert_eq!(overlap_len(0, 5, 5, 10), 0);
        assert_eq!(overlap_len(5, 10, 0, 5), 0);

        // Disjoint intervals with a gap.
        assert_eq!(overlap_len(0, 3, 7, 10), 0);
        assert_eq!(overlap_len(7, 10, 0, 3), 0);

        // Degenerate intervals (start == end) contribute no overlap even when
        // they sit inside another interval.
        assert_eq!(overlap_len(5, 5, 0, 10), 0);
        assert_eq!(overlap_len(0, 10, 5, 5), 0);
    }

    #[test]
    fn incremental_pruning_matches_full_ordered_scan_after_each_cut() {
        // Interior cuts exercise all four fragment directions. Check the
        // ordered list after every cut because free indices break ties.
        for min_side in [0, 2, 4] {
            let mut free = vec![Rect { x: 0, y: 0, width: 83, height: 71 }];
            for i in 0..64 {
                let cut = Rect {
                    x: (i * 19) % 73,
                    y: (i * 37) % 61,
                    width: 1 + i % 10,
                    height: 1 + i % 7,
                };
                let mut raw = Vec::new();
                for &r in &free {
                    if r.intersects(cut) {
                        super::split_free_rect(r, cut, &mut raw, min_side);
                    } else {
                        raw.push(r);
                    }
                }
                let mut expected = Vec::new();
                for (index, &r) in raw.iter().enumerate() {
                    if !raw
                        .iter()
                        .enumerate()
                        .any(|(j, &other)| other.contains(r) && (other != r || j < index))
                    {
                        expected.push(r);
                    }
                }
                free = super::carved_free_rects(&free, cut, 83, 71, 0, min_side);
                assert_eq!(free, expected, "cut {i} with minimum side {min_side}");
            }
        }
    }

    /// Regression test for a bug where `prune_contained_rects` would drop
    /// every copy of a duplicated free rectangle. `Rect::contains` uses `<=`
    /// and `>=` so two identical rects each "contain" the other; without the
    /// earlier-index tie-break, both were marked contained and removed,
    /// silently losing that region of free space.
    #[test]
    fn prune_contained_rects_keeps_first_of_each_duplicate() {
        fn prune_contained_rects(rects: &mut Vec<Rect>) {
            let indices = (0..rects.len()).collect();
            super::prune_contained_rects(rects, indices);
        }
        // Two identical rects — the fix must keep exactly one.
        let mut identical = vec![
            Rect { x: 0, y: 0, width: 10, height: 10 },
            Rect { x: 0, y: 0, width: 10, height: 10 },
        ];
        prune_contained_rects(&mut identical);
        assert_eq!(identical.len(), 1, "identical duplicates must collapse to one entry");
        assert_eq!(identical[0], Rect { x: 0, y: 0, width: 10, height: 10 });

        // Three identical rects — still collapse to one.
        let mut triple = vec![
            Rect { x: 4, y: 4, width: 6, height: 6 },
            Rect { x: 4, y: 4, width: 6, height: 6 },
            Rect { x: 4, y: 4, width: 6, height: 6 },
        ];
        prune_contained_rects(&mut triple);
        assert_eq!(triple.len(), 1);

        // Strict containment is still handled: the inner rect is dropped.
        let mut containment = vec![
            Rect { x: 0, y: 0, width: 10, height: 10 },
            Rect { x: 2, y: 2, width: 3, height: 3 },
        ];
        prune_contained_rects(&mut containment);
        assert_eq!(containment.len(), 1);
        assert_eq!(containment[0].width, 10);

        // Disjoint rects are both kept.
        let mut disjoint = vec![
            Rect { x: 0, y: 0, width: 5, height: 5 },
            Rect { x: 10, y: 0, width: 5, height: 5 },
        ];
        prune_contained_rects(&mut disjoint);
        assert_eq!(disjoint.len(), 2);

        // A mix of strict containment and a duplicate: the duplicate is kept
        // once, the strictly-contained rect is dropped.
        let mut mixed = vec![
            Rect { x: 0, y: 0, width: 10, height: 10 },
            Rect { x: 0, y: 0, width: 10, height: 10 },
            Rect { x: 3, y: 3, width: 2, height: 2 },
        ];
        prune_contained_rects(&mut mixed);
        assert_eq!(mixed.len(), 1);
        assert_eq!(mixed[0].width, 10);

        // Zero-dimension rects are always pruned.
        let mut zero_dim = vec![
            Rect { x: 0, y: 0, width: 10, height: 10 },
            Rect { x: 2, y: 2, width: 0, height: 5 },
            Rect { x: 2, y: 2, width: 5, height: 0 },
        ];
        prune_contained_rects(&mut zero_dim);
        assert_eq!(zero_dim.len(), 1);
        assert_eq!(zero_dim[0].width, 10);
    }

    #[test]
    fn maxrects_edge_relief_packs_two_pieces_on_one_sheet_with_overrun() {
        use crate::two_d::model::{RectDemand2D, Sheet2D, TwoDOptions, TwoDProblem};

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

        let solution =
            solve_maxrects(&problem, &TwoDOptions::default()).expect("maxrects should solve");

        assert_eq!(solution.sheet_count, 1);
        let sheet = &solution.layouts[0];
        assert_eq!(sheet.placements.len(), 2);
        let max_right =
            sheet.placements.iter().map(|p| p.x + p.width).max().expect("placements nonempty");
        assert_eq!(max_right, 49);
    }
}

#[cfg(test)]
mod demand_space_tests {
    use super::*;

    #[test]
    fn overlapping_maximal_spaces_are_not_added_as_independent_capacity() {
        let stock = Sheet2D {
            name: "stock".into(),
            width: 8,
            height: 8,
            cost: 1.0,
            quantity: None,
            kerf: 0,
            edge_kerf_relief: false,
        };
        let item = ItemInstance2D {
            name: "part".into(),
            width: 4,
            height: 4,
            can_rotate: false,
            fixed_rotation: None,
        };
        let spaces =
            [Rect { x: 0, y: 0, width: 8, height: 4 }, Rect { x: 0, y: 0, width: 4, height: 8 }];
        assert_eq!(cavity_capacity(&spaces, &item, &stock), 2);
        let kerfed = Sheet2D { kerf: 1, ..stock };
        assert_eq!(cavity_capacity(&spaces, &item, &kerfed), 1);
        // A single remaining piece does not gain capacity from unused extra slots.
        assert_eq!(
            opportunity_loss(
                &[Rect { x: 0, y: 0, width: 8, height: 8 }],
                &spaces,
                &[item],
                &kerfed
            ),
            (0, 0)
        );
    }
}
