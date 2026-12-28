use std::cmp::Ordering;

mod rotation_tree;
pub(super) use rotation_tree::{ImprovementSearch, winning_mask, winning_mask_improving};

use rand::{Rng, SeedableRng, rngs::SmallRng};

use crate::Result;
use crate::price::OrderedFloat;

use super::model::{
    FreeBounds, ItemInstance2D, Placement2D, Rect, Sheet2D, SolverMetrics2D, TwoDOptions,
    TwoDProblem, TwoDSolution, projected_fresh_sheet_fit_count,
};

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
    // Given positive dimensions, area and width already determine the height.
    let mut keys: Vec<(u64, u32, u32, bool)> = problem
        .demands
        .iter()
        .map(|d| {
            (u64::from(d.width) * u64::from(d.height), d.width.max(d.height), d.width, d.can_rotate)
        })
        .collect();
    keys.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));
    keys.windows(2).any(|pair| {
        let (a, b) = (pair[0], pair[1]);
        a.0 == b.0 && a.1 == b.1 && (a.2 != b.2 || a.3 != b.3)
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
    let mut keyed_items =
        items.iter().cloned().map(|item| (item, rng.next_u64())).collect::<Vec<_>>();

    // Stable sorting preserves the input order even on random-key collisions.
    keyed_items.sort_by(|left, right| {
        // Widen to u64 — u32 * u32 can overflow at MAX_DIMENSION = 1 << 30.
        let left_area = u64::from(left.0.width) * u64::from(left.0.height);
        let right_area = u64::from(right.0.width) * u64::from(right.0.height);

        right_area
            .cmp(&left_area)
            .then_with(|| right.0.width.max(right.0.height).cmp(&left.0.width.max(left.0.height)))
            .then_with(|| left.1.cmp(&right.1))
    });

    keyed_items.into_iter().map(|(item, _)| item).collect()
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
    fn primary_key(&self) -> (usize, usize, u64, OrderedFloat) {
        (
            self.unplaced.len(),
            self.sheets.len(),
            self.total_waste_area,
            OrderedFloat(self.total_cost),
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
    if x == 0 {
        score = score.saturating_add(height);
    }
    if right == stock.width {
        score = score.saturating_add(height);
    }
    if y == 0 {
        score = score.saturating_add(width);
    }
    if bottom == stock.height {
        score = score.saturating_add(width);
    }
    for r in placed_rects {
        let rr = r.x.saturating_add(r.width);
        let rb = r.y.saturating_add(r.height);
        if r.x == right.saturating_add(stock.kerf) || rr.saturating_add(stock.kerf) == x {
            score = score.saturating_add(overlap_len(y, bottom, r.y, rb));
        }
        if r.y == bottom.saturating_add(stock.kerf) || rb.saturating_add(stock.kerf) == y {
            score = score.saturating_add(overlap_len(x, right, r.x, rr));
        }
    }
    score
}

#[inline]
fn carve_fast_in_place(
    sheet: &mut FastSheet,
    placed: Rect,
    stock: &Sheet2D,
    min_side: u32,
    scratch: &mut CarveScratch,
) -> FreeBounds {
    let (eff_w, eff_h) = super::model::effective_bounds(stock);
    let inflated_left = placed.x.saturating_sub(stock.kerf);
    let inflated_top = placed.y.saturating_sub(stock.kerf);
    let inflated_right =
        placed.x.saturating_add(placed.width).saturating_add(stock.kerf).min(eff_w);
    let inflated_bottom =
        placed.y.saturating_add(placed.height).saturating_add(stock.kerf).min(eff_h);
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

    let dual = pack_rect_overlap_dual(carved);
    scratch.rects.clear();
    scratch.keys.clear();
    scratch.fragments.clear();

    let multi = sheet.free_rects.len() > 1;
    for (idx, &free_rect) in sheet.free_rects.iter().enumerate() {
        if !swar_contains(sheet.free_keys[idx], dual) {
            scratch.rects.push(free_rect);
            scratch.keys.push(sheet.free_keys[idx]);
            continue;
        }
        let start = scratch.rects.len();
        split_free_rect(free_rect, carved, &mut scratch.rects, stock.width, stock.height, min_side);
        scratch.keys.extend(scratch.rects[start..].iter().copied().map(pack_rect_swar));
        if multi {
            scratch.fragments.extend(start..scratch.rects.len());
        }
    }

    if !scratch.fragments.is_empty() {
        let keys = &scratch.keys;
        scratch.fragments.retain(|&index| contained(keys, index));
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
                scratch.keys[write] = scratch.keys[read];
                write += 1;
            }
            scratch.rects.truncate(write);
            scratch.keys.truncate(write);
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
                    // Both clearances are nonnegative, so a zero maximum is exact.
                    if early_exact && long_side_fit == 0 {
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
                stock,
                min_rem_side[item_index],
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
            let init_rect = Rect { x: 0, y: 0, width: eff_w, height: eff_h };
            let mut state = FastSheet {
                stock_index: candidate.stock_index,
                free_rects: vec![init_rect],
                free_keys: vec![pack_rect_swar(init_rect)],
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
                stock,
                min_rem_side[item_index],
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
    let raws: Vec<_> = specs
        .into_iter()
        .filter_map(|(strategy, name)| pack_fast_raw(problem, &items, name, 1, strategy, None))
        .collect();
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
    if strategy != MaxRectsStrategy::DemandAware {
        let raw =
            pack_fast_raw(problem, items, "", iterations, strategy, None).ok_or_else(|| {
                crate::BinPackingError::Unsupported(
                    "maxrects stopped without a sheet-count limit".into(),
                )
            })?;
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
            &items[item_index + 1..],
            &mut opportunity_evaluations,
        ) {
            let stock_index = sheets[candidate.sheet_index].stock_index;
            let sheet_def = &problem.sheets[stock_index];
            place_candidate(&mut sheets[candidate.sheet_index], sheet_def, item, candidate);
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
                stock,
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
                            sheet,
                            sheet_index,
                            free_index,
                            Oriented { width, height, rotated },
                        )
                    })
            })
        });
    let shortlist = bounded_shortlist(candidates, |a, b| {
        compare_candidates(MaxRectsStrategy::BestAreaFit, a, b)
    });
    shortlist.into_iter().min_by_key(|candidate| {
        *opportunity_evaluations += 1;
        let sheet = &sheets[candidate.sheet_index];
        let stock = &problem.sheets[sheet.stock_index];
        let after = carved_free_rects(
            &sheet.free_rects,
            Rect {
                x: candidate.x,
                y: candidate.y,
                width: candidate.width,
                height: candidate.height,
            },
            stock,
            0,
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
            stock,
            0,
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
        contact_score: 0,
    }
}

fn place_candidate(
    sheet: &mut SheetState,
    stock: &Sheet2D,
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

    sheet.free_rects = carved_free_rects(&sheet.free_rects, placed, stock, 0);
    sheet.bounds = FreeBounds::of(&sheet.free_rects);
}

// O(F + S * F) for F input rectangles and S split fragments (at most 4F).
// Unchanged rectangles were already maximal. No fragment can contain one,
// because then its parent would also have contained it before the cut.
fn carved_free_rects(
    free_rects: &[Rect],
    placed: Rect,
    stock: &Sheet2D,
    min_side: u32,
) -> Vec<Rect> {
    // The "kerf-inflated" footprint that carves out of free space. It extends
    // by `kerf` on all four sides of the placed rect, clipped to the sheet
    // boundary — the factory edge is not a cut (D3). Inflating on every side
    // (not just right and bottom) is necessary because MaxRects may place
    // items in non-bottom-left order, so a free region can exist to the
    // left of or above an already-placed item; that region must also be
    // kerf-shrunken against the placement.
    let (eff_w, eff_h) = super::model::effective_bounds(stock);
    let inflated_left = placed.x.saturating_sub(stock.kerf);
    let inflated_top = placed.y.saturating_sub(stock.kerf);
    let inflated_right =
        placed.x.saturating_add(placed.width).saturating_add(stock.kerf).min(eff_w);
    let inflated_bottom =
        placed.y.saturating_add(placed.height).saturating_add(stock.kerf).min(eff_h);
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
        split_free_rect(free_rect, carved, &mut result, stock.width, stock.height, min_side);
        // The children of a single parent never contain each other.
        if free_rects.len() > 1 {
            fragments.extend(start..result.len());
        }
    }

    prune_contained_rects(&mut result, fragments);
    result
}

fn push_free_rect(
    target: &mut Vec<Rect>,
    rect: Rect,
    phys_width: u32,
    phys_height: u32,
    min_side: u32,
) {
    // The strict split comparisons already guarantee positive dimensions.
    // Under edge kerf relief, cavities may extend up to kerf past the physical
    // edge, but no placement may originate outside the physical sheet.
    if rect.x < phys_width
        && rect.y < phys_height
        && rect.width >= min_side
        && rect.height >= min_side
    {
        target.push(rect);
    }
}

fn split_free_rect(
    free: Rect,
    used: Rect,
    target: &mut Vec<Rect>,
    phys_width: u32,
    phys_height: u32,
    min_side: u32,
) {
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
            phys_width,
            phys_height,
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
            phys_width,
            phys_height,
            min_side,
        );
    }

    if overlap_top > free.y {
        push_free_rect(
            target,
            Rect { x: free.x, y: free.y, width: free.width, height: overlap_top - free.y },
            phys_width,
            phys_height,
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
            phys_width,
            phys_height,
            min_side,
        );
    }
}

/// Upper bound for 4-lane 32-bit SWAR `u128` coordinate packing.
/// Every validated 2D coordinate (`<= 1 << 30`, plus kerf) fits in `0..=LANE_MAX`,
/// leaving bit 31 of each 32-bit lane free as a borrow-preventing guard bit.
pub(super) const SWAR_LANE_MAX: u32 = (1u32 << 31) - 1;
// Sheet validation caps each dimension and requires 2 * kerf < min(width, height).
// This also bounds every coordinate after padding or edge relief.
const _: () =
    assert!(super::model::MAX_DIMENSION + super::model::MAX_DIMENSION / 2 <= SWAR_LANE_MAX);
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
fn contained(keys: &[u128], index: usize) -> bool {
    let key = keys[index];
    keys[..index].iter().any(|&k| swar_contains(k, key))
        || keys[index + 1..].iter().any(|&k| k != key && swar_contains(k, key))
}

fn prune_contained_rects(rects: &mut Vec<Rect>, mut fragments: Vec<usize>) {
    // Drop a rect if some *other* rect strictly contains it, OR if an earlier
    // rect in the list is equal to it (deduplication). The earlier-index
    // tie-break is load-bearing: without it, two identical rects would each
    // see the other as a container and both would be dropped, silently losing
    // that region of free space.
    if fragments.is_empty() {
        return;
    }
    if rects.len() <= 64 {
        let mut keys = [0u128; 64];
        for (dst, &r) in keys.iter_mut().zip(rects.iter()) {
            *dst = pack_rect_swar(r);
        }
        fragments.retain(|&index| contained(&keys[..rects.len()], index));
    } else {
        let keys: Vec<_> = rects.iter().copied().map(pack_rect_swar).collect();
        fragments.retain(|&index| contained(&keys, index));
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
    fn multistart_distinguishes_tied_orientations_and_permissions() {
        let a =
            RectDemand2D { name: "a".into(), width: 6, height: 2, quantity: 1, can_rotate: false };
        for (width, height, can_rotate, tied) in [
            (6, 2, false, false),
            (6, 2, true, true),
            (2, 6, false, true),
            (4, 3, true, false),
            (6, 3, true, false),
        ] {
            let b = RectDemand2D { name: "b".into(), width, height, quantity: 1, can_rotate };
            let p = TwoDProblem {
                sheets: vec![Sheet2D {
                    name: "sheet".into(),
                    width: 6,
                    height: 6,
                    cost: 1.,
                    quantity: None,
                    edge_kerf_relief: false,
                    kerf: 0,
                }],
                demands: vec![a.clone(), b],
            };
            assert_eq!(super::has_multistart_geometric_ties(&p), tied);
            let options = TwoDOptions { multistart_runs: 1, ..Default::default() };
            let s = solve_multistart(&p, &options).expect("multistart");
            assert_eq!(s.metrics.notes.iter().any(|n| n.starts_with("no geometric ties")), !tied);
        }
    }

    #[test]
    fn capped_multistart_matches_all_six_tie_orders() {
        use super::{pack_with_order, solve_multistart_for_auto};
        use crate::two_d::bounded_search::validate_solution;
        let opts = TwoDOptions { seed: Some(7), multistart_runs: 64, ..Default::default() };
        let mut improvements = 0;
        for kerf in [0, 1] {
            for width in 4..=8 {
                for height in 4..=8 {
                    let p = TwoDProblem {
                        sheets: vec![Sheet2D {
                            name: "stock".into(),
                            width,
                            height,
                            cost: 1.,
                            quantity: None,
                            edge_kerf_relief: false,
                            kerf,
                        }],
                        demands: [(4, 2, false), (2, 4, false), (4, 2, true), (3, 2, false)]
                            .into_iter()
                            .enumerate()
                            .map(|(i, (width, height, can_rotate))| RectDemand2D {
                                name: i.to_string(),
                                width,
                                height,
                                quantity: 1,
                                can_rotate,
                            })
                            .collect(),
                    };
                    let items = p.expanded_items();
                    let pack = |[i, j, k]: [usize; 3]| {
                        let order = [i, j, k, 3].map(|idx| items[idx].clone());
                        let s = pack_with_order(
                            &p,
                            &opts,
                            &order,
                            "oracle",
                            1,
                            MaxRectsStrategy::BestAreaFit,
                        )
                        .expect("uncapped");
                        assert!(s.unplaced.is_empty());
                        s.sheet_count
                    };
                    let counts = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]
                        .map(pack);
                    let best = *counts.iter().min().expect("orders");
                    let initial = *counts.iter().max().expect("orders");
                    assert!(solve_multistart_for_auto(&p, &opts, best, 1).is_none());
                    let next = solve_multistart_for_auto(&p, &opts, initial, 1);
                    assert_eq!(
                        next.as_ref().map(|s| s.sheet_count),
                        (best < initial).then_some(best)
                    );
                    if let Some(s) = next {
                        improvements += 1;
                        assert!(s.unplaced.is_empty());
                        validate_solution(&p, &s)
                            .expect("assigned to the correct source after shuffling");
                    }
                }
            }
        }
        assert!(improvements > 0);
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
        // A one-sheet partial layout must never beat a two-sheet incumbent.
        let options = TwoDOptions { multistart_runs: 1, ..Default::default() };
        assert!(super::solve_multistart_for_auto(&problem, &options, 2, 1).is_none());
        assert!(super::pack_count_only(&problem, &problem.expanded_items(), 2).is_none());
    }

    #[test]
    fn existing_relief_cavity_cannot_accept_a_wider_stock_type() {
        let small = Sheet2D {
            name: "small".into(),
            width: 10,
            height: 10,
            cost: 1.,
            quantity: None,
            kerf: 1,
            edge_kerf_relief: true,
        };
        let wide = Sheet2D {
            name: "wide".into(),
            width: 11,
            height: 2,
            kerf: 0,
            edge_kerf_relief: false,
            ..small.clone()
        };
        let panel = RectDemand2D {
            name: "panel".into(),
            width: 9,
            height: 4,
            quantity: 1,
            can_rotate: false,
        };
        let strip = RectDemand2D { name: "strip".into(), width: 11, height: 2, ..panel.clone() };
        let p = TwoDProblem { sheets: vec![small, wide], demands: vec![panel, strip] };
        // The 11x6 free rectangle below the first placement includes a
        // trailing kerf. Its physical sheet is only ten units wide.
        let result = solve_maxrects(&p, &TwoDOptions::default()).expect("mixed stock");
        assert!(result.unplaced.is_empty());
        assert_eq!(result.sheet_count, 2);
        let layout = result.layouts.iter().find(|l| l.sheet_name == "wide").expect("wide stock");
        assert_eq!(layout.placements[0].name, "strip");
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
        let stock = Sheet2D {
            name: "s".into(),
            width: 83,
            height: 71,
            cost: 1.0,
            quantity: None,
            kerf: 0,
            edge_kerf_relief: false,
        };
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
                        super::split_free_rect(r, cut, &mut raw, 83, 71, min_side);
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
                free = super::carved_free_rects(&free, cut, &stock, min_side);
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
        let outer = Rect { x: 1, y: 1, width: 10, height: 10 };
        let inner = Rect { x: 2, y: 2, width: 3, height: 3 };
        let other = Rect { x: 11, ..outer };
        for mut rects in [
            vec![outer, outer],
            vec![inner, outer],
            vec![outer, inner],
            vec![outer, outer, inner],
            vec![outer; 64],
            vec![outer; 65],
        ] {
            let indices = (0..rects.len()).collect();
            super::prune_contained_rects(&mut rects, indices);
            assert_eq!(rects, [outer]);
        }
        let mut disjoint = vec![outer, other];
        super::prune_contained_rects(&mut disjoint, vec![0, 1]);
        assert_eq!(disjoint, [outer, other]);
        let mut both = vec![outer, other, outer, inner];
        super::prune_contained_rects(&mut both, vec![2, 3]);
        assert_eq!(both, [outer, other]);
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

    #[test]
    fn fast_contact_score_accounts_for_kerf_and_both_full_span_edges() {
        let stock = Sheet2D {
            name: "s".into(),
            width: 10,
            height: 8,
            cost: 1.0,
            quantity: None,
            kerf: 2,
            edge_kerf_relief: false,
        };
        // Full-span piece touches all four edges: 2 * height + 2 * width = 16 + 20 = 36.
        assert_eq!(super::fast_contact_score(&stock, &[], 0, 0, 10, 8), 36);
        // Placed neighbor at (0, 0, 4, 4); candidate separated by kerf=2 on both axes:
        // right neighbor at (6, 0, 4, 4) touches top (4), right (4), and left neighbor (4) = 12.
        let placed = [Rect { x: 0, y: 0, width: 4, height: 4 }];
        assert_eq!(super::fast_contact_score(&stock, &placed, 6, 0, 4, 4), 12);
        // Bottom neighbor at (0, 6, 4, 2) touches left (2), bottom (4), and top neighbor (4) = 10.
        assert_eq!(super::fast_contact_score(&stock, &placed, 0, 6, 4, 2), 10);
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
        // Filling a cavity loses the last opportunity for all copies of
        // the small part, but none for a part that never fit this cavity.
        let large = ItemInstance2D { name: "large".into(), width: 7, height: 7, ..item.clone() };
        let remaining = [item.clone(), item.clone(), large];
        assert_eq!(opportunity_loss(&spaces, &[], &remaining, &kerfed), (2, 1));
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
