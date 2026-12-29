use std::cmp::Ordering;
use std::rc::Rc;

use crate::Result;

use super::model::{
    FreeBounds, ItemInstance2D, Placement2D, Rect, SolverMetrics2D, TwoDOptions, TwoDProblem,
    TwoDSolution, projected_fresh_sheet_fit_count,
};

#[derive(Debug, Clone)]
struct SheetState {
    stock_index: usize,
    free_rects: Vec<Rect>,
    bounds: FreeBounds,
    placements: Vec<Placed>,
}

// Keep indices into the common item order. Names are copied only once,
// when materializing the chosen layout.
#[derive(Debug, Clone, Copy)]
struct Placed {
    item: usize,
    rect: Rect,
    rotated: bool,
}

#[derive(Debug, Clone, Default)]
struct BeamState {
    sheets: Vec<Rc<SheetState>>,
    usage_counts: Vec<usize>,
    unplaced: Vec<usize>,
    score: Score,
    first_possible_sheet: usize,
}

#[derive(Debug, Clone, Copy, Default)]
struct Score {
    unplaced: usize,
    sheets: usize,
    total_waste_area: u128,
    total_cost: f64,
    fragmentation: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SplitAxis {
    Horizontal,
    Vertical,
}

#[derive(Debug, Clone, Copy)]
struct Candidate {
    sheet_index: usize,
    stock_or_free_index: usize,
    width: u32,
    height: u32,
    rotated: bool,
    split_axis: SplitAxis,
    opens_new_sheet: bool,
    projected_fit_count: usize,
    waste: u64,
    short_side_fit: u32,
    long_side_fit: u32,
    incremental_cost: f64,
}

struct Split {
    sheet_index: usize,
    stock_or_free_index: usize,
    placed: Placed,
    children: [Option<Rect>; 2],
}

struct Proposal {
    parent: usize,
    sequence: usize,
    score: Score,
    split: Option<Split>,
}

impl Proposal {
    fn compare(&self, other: &Self) -> Ordering {
        let (left, right) = (&self.score, &other.score);
        left.unplaced
            .cmp(&right.unplaced)
            .then_with(|| left.sheets.cmp(&right.sheets))
            .then_with(|| left.total_waste_area.cmp(&right.total_waste_area))
            .then_with(|| left.total_cost.total_cmp(&right.total_cost))
            .then_with(|| left.fragmentation.cmp(&right.fragmentation))
            // Preserve the encounter order of the original stable beam sort.
            .then_with(|| self.sequence.cmp(&other.sequence))
    }

    fn apply(&self, child: &mut BeamState, item_index: usize) {
        child.score = self.score;
        let Some(split) = &self.split else {
            child.unplaced.push(item_index);
            return;
        };
        let index = split.stock_or_free_index;
        if split.sheet_index == child.sheets.len() {
            child.usage_counts[index] = child.usage_counts[index].saturating_add(1);
            let free_rects: Vec<_> = split.children.iter().flatten().copied().collect();
            child.sheets.push(Rc::new(SheetState {
                stock_index: index,
                bounds: FreeBounds::of(&free_rects),
                free_rects,
                placements: vec![split.placed],
            }));
        } else {
            // Siblings can share every untouched sheet. Free-list order breaks
            // ties on later items, so the consumed rectangle cannot be swapped.
            let sheet = Rc::make_mut(&mut child.sheets[split.sheet_index]);
            sheet.free_rects.remove(index);
            sheet.free_rects.extend(split.children.iter().flatten().copied());
            sheet.bounds = FreeBounds::of(&sheet.free_rects);
            sheet.placements.push(split.placed);
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SplitHeuristic {
    BeamBoth,
    ShorterLeftoverAxis,
    LongerLeftoverAxis,
    MinAreaSplit,
    MaxAreaSplit,
}

#[expect(clippy::enum_variant_names, reason = "Match the published scoring strategy names")]
#[derive(Debug, Clone, Copy)]
enum GuillotineStrategy {
    BestAreaFit,
    BestShortSideFit,
    BestLongSideFit,
}

pub(super) fn solve_guillotine(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Result<TwoDSolution> {
    solve_with_strategy(
        problem,
        options,
        GuillotineStrategy::BestAreaFit,
        SplitHeuristic::BeamBoth,
        "guillotine",
    )
}

pub(super) fn solve_guillotine_bssf(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Result<TwoDSolution> {
    solve_with_strategy(
        problem,
        options,
        GuillotineStrategy::BestShortSideFit,
        SplitHeuristic::BeamBoth,
        "guillotine_best_short_side_fit",
    )
}

pub(super) fn solve_guillotine_blsf(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Result<TwoDSolution> {
    solve_with_strategy(
        problem,
        options,
        GuillotineStrategy::BestLongSideFit,
        SplitHeuristic::BeamBoth,
        "guillotine_best_long_side_fit",
    )
}

pub(super) fn solve_guillotine_slas(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Result<TwoDSolution> {
    solve_with_strategy(
        problem,
        options,
        GuillotineStrategy::BestAreaFit,
        SplitHeuristic::ShorterLeftoverAxis,
        "guillotine_shorter_leftover_axis",
    )
}

pub(super) fn solve_guillotine_llas(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Result<TwoDSolution> {
    solve_with_strategy(
        problem,
        options,
        GuillotineStrategy::BestAreaFit,
        SplitHeuristic::LongerLeftoverAxis,
        "guillotine_longer_leftover_axis",
    )
}

pub(super) fn solve_guillotine_min_area_split(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Result<TwoDSolution> {
    solve_with_strategy(
        problem,
        options,
        GuillotineStrategy::BestAreaFit,
        SplitHeuristic::MinAreaSplit,
        "guillotine_min_area_split",
    )
}

pub(super) fn solve_guillotine_fast_llas(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Result<TwoDSolution> {
    let fast = TwoDOptions { beam_width: 1, ..options.clone() };
    solve_with_strategy(
        problem,
        &fast,
        GuillotineStrategy::BestAreaFit,
        SplitHeuristic::LongerLeftoverAxis,
        "guillotine_longer_leftover_axis",
    )
}

pub(super) fn solve_guillotine_fast_bssf(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Result<TwoDSolution> {
    let fast = TwoDOptions { beam_width: 1, ..options.clone() };
    solve_with_strategy(
        problem,
        &fast,
        GuillotineStrategy::BestShortSideFit,
        SplitHeuristic::BeamBoth,
        "guillotine_best_short_side_fit",
    )
}

pub(super) fn solve_guillotine_fast_max_area(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Result<TwoDSolution> {
    let fast = TwoDOptions { beam_width: 1, ..options.clone() };
    solve_with_strategy(
        problem,
        &fast,
        GuillotineStrategy::BestAreaFit,
        SplitHeuristic::MaxAreaSplit,
        "guillotine_max_area_split",
    )
}

pub(super) fn solve_guillotine_max_area_split(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Result<TwoDSolution> {
    solve_with_strategy(
        problem,
        options,
        GuillotineStrategy::BestAreaFit,
        SplitHeuristic::MaxAreaSplit,
        "guillotine_max_area_split",
    )
}

fn solve_with_strategy(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    strategy: GuillotineStrategy,
    split_heuristic: SplitHeuristic,
    algorithm: &str,
) -> Result<TwoDSolution> {
    let (beam, items, explored) = final_beam(problem, options, strategy, split_heuristic);
    let best = beam_winner(beam)?;
    materialize(problem, options, algorithm, best, &items, explored, strategy.note(split_heuristic))
}

// Every parent proposes a placement or an unplaced copy, even with
// exhausted stock. Keep an explicit error if that invariant ever breaks.
fn beam_winner(beam: Vec<BeamState>) -> Result<BeamState> {
    beam.into_iter().next().ok_or_else(|| crate::BinPackingError::InvalidSolution {
        reason: "empty guillotine beam".into(),
    })
}

// Expose the terminal alternatives before the ordinary solve drops all but
// its first state. This stays opt-in so ordinary jobs materialize one layout.
pub(super) fn finalists(problem: &TwoDProblem, options: &TwoDOptions) -> Result<Vec<TwoDSolution>> {
    let (beam, items, explored) =
        final_beam(problem, options, GuillotineStrategy::BestAreaFit, SplitHeuristic::BeamBoth);
    beam.into_iter()
        .map(|state| {
            materialize(
                problem,
                options,
                "guillotine",
                state,
                &items,
                explored,
                "guillotine finalist",
            )
        })
        .collect()
}

fn final_beam(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    strategy: GuillotineStrategy,
    split_heuristic: SplitHeuristic,
) -> (Vec<BeamState>, Vec<ItemInstance2D>, usize) {
    let mut items = problem.expanded_items();
    items.sort_by(|left, right| {
        let left_side = left.width.max(left.height);
        let right_side = right.width.max(right.height);
        right_side.cmp(&left_side).then_with(|| {
            // Widen to u64 — u32 * u32 can overflow at MAX_DIMENSION = 1 << 30.
            let left_area = u64::from(left.width) * u64::from(left.height);
            let right_area = u64::from(right.width) * u64::from(right.height);
            right_area.cmp(&left_area)
        })
    });

    let width = options.beam_width.max(1);
    let mut beam =
        vec![BeamState { usage_counts: vec![0; problem.sheets.len()], ..BeamState::default() }];
    let mut explored_states = 0_usize;
    let mut proposals = Vec::new();
    let mut uses = Vec::new();
    let mut parent_had_reuse = Vec::new();
    let cand_limit = if width == 1 && split_heuristic != SplitHeuristic::BeamBoth {
        1
    } else if width == 1 {
        2
    } else {
        CANDIDATE_LIMIT
    };
    let mut candidates = Vec::with_capacity(cand_limit);
    let mut previous_geom: Option<(u32, u32, bool, Option<bool>)> = None;
    let mut fresh_proj_cache: Vec<[Option<usize>; 2]> = vec![[None; 2]; problem.sheets.len()];
    let rule = (strategy, split_heuristic, cand_limit);
    for (item_index, item) in items.iter().enumerate() {
        let geom = (item.width, item.height, item.can_rotate, item.fixed_rotation);
        if previous_geom != Some(geom) {
            for state in &mut beam {
                state.first_possible_sheet = 0;
            }
            previous_geom = Some(geom);
        }
        fresh_proj_cache.fill([None; 2]);
        explored_states = explored_states.saturating_add(beam.len());
        proposals.clear();
        parent_had_reuse.clear();
        parent_had_reuse.resize(beam.len(), false);
        for (parent, state) in beam.iter().enumerate() {
            candidates.clear();
            let had_reuse = enumerate_candidates(
                problem,
                state,
                item,
                rule,
                &items[item_index + 1..],
                &mut fresh_proj_cache,
                &mut candidates,
            );
            parent_had_reuse[parent] = had_reuse;
            if candidates.is_empty() {
                let score = Score { unplaced: state.score.unplaced + 1, ..state.score };
                proposals.push(Proposal { parent, sequence: proposals.len(), score, split: None });
            }
            for &candidate in &candidates {
                let (score, split) = preview_split(problem, state, item_index, candidate);
                proposals.push(Proposal {
                    parent,
                    sequence: proposals.len(),
                    score,
                    split: Some(split),
                });
            }
        }

        // At most six proposals per parent. Partition in O(beam width),
        // then sort only the winners to preserve next round's parent order.
        if proposals.len() > width {
            proposals.select_nth_unstable_by(width, Proposal::compare);
            proposals.truncate(width);
        }
        proposals.sort_unstable_by(Proposal::compare);

        uses.clear();
        uses.resize(beam.len(), 0usize);
        for proposal in &proposals {
            uses[proposal.parent] += 1;
        }
        let mut next = Vec::with_capacity(proposals.len());
        for proposal in &proposals {
            let parent = proposal.parent;
            uses[parent] -= 1;
            let parent_sheets = beam[parent].sheets.len();
            let had_reuse = parent_had_reuse[parent];
            let mut child = if uses[parent] == 0 {
                std::mem::take(&mut beam[parent])
            } else {
                beam[parent].clone()
            };
            let opened_fresh =
                proposal.split.as_ref().is_some_and(|s| s.sheet_index == parent_sheets);
            proposal.apply(&mut child, item_index);
            if opened_fresh && !had_reuse {
                child.first_possible_sheet = parent_sheets;
            }
            next.push(child);
        }
        beam = next;
    }

    (beam, items, explored_states)
}

fn materialize(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    algorithm: &str,
    best: BeamState,
    items: &[ItemInstance2D],
    explored_states: usize,
    note: &str,
) -> Result<TwoDSolution> {
    let iterations = items.len();
    let layouts = best
        .sheets
        .into_iter()
        .map(|sheet| {
            let placements = sheet
                .placements
                .iter()
                .map(|p| Placement2D {
                    name: items[p.item].name.clone(),
                    x: p.rect.x,
                    y: p.rect.y,
                    width: p.rect.width,
                    height: p.rect.height,
                    rotated: p.rotated,
                })
                .collect();
            (sheet.stock_index, placements)
        })
        .collect::<Vec<_>>();

    TwoDSolution::from_layouts(
        algorithm,
        true,
        &problem.sheets,
        layouts,
        best.unplaced.into_iter().map(|index| items[index].clone()).collect(),
        SolverMetrics2D { iterations, explored_states, notes: vec![note.to_string()] },
        options.min_usable_side,
    )
}

const CANDIDATE_LIMIT: usize = 6;

fn enumerate_candidates(
    problem: &TwoDProblem,
    state: &BeamState,
    item: &ItemInstance2D,
    rule: (GuillotineStrategy, SplitHeuristic, usize),
    remaining_items: &[ItemInstance2D],
    fresh_proj_cache: &mut [[Option<usize>; 2]],
    candidates: &mut Vec<Candidate>,
) -> bool {
    let (strategy, split_heuristic, cand_limit) = rule;
    for (sheet_index, sheet) in state.sheets.iter().enumerate().skip(state.first_possible_sheet) {
        if !sheet.bounds.permits(item) {
            continue;
        }
        for (free_index, free_rect) in sheet.free_rects.iter().enumerate() {
            for (width, height, rotated) in item.orientations_on(&problem.sheets[sheet.stock_index])
            {
                if !free_rect.fits(width, height) {
                    continue;
                }

                let waste = free_rect.area() - u64::from(width) * u64::from(height);
                let short_side_fit = free_rect
                    .width
                    .saturating_sub(width)
                    .min(free_rect.height.saturating_sub(height));
                let long_side_fit = free_rect
                    .width
                    .saturating_sub(width)
                    .max(free_rect.height.saturating_sub(height));
                push_split_candidates(
                    candidates,
                    cand_limit,
                    strategy,
                    free_rect.width,
                    free_rect.height,
                    split_heuristic,
                    Candidate {
                        sheet_index,
                        stock_or_free_index: free_index,
                        width,
                        height,
                        rotated,
                        split_axis: SplitAxis::Horizontal,
                        opens_new_sheet: false,
                        projected_fit_count: 0,
                        waste,
                        short_side_fit,
                        long_side_fit,
                        incremental_cost: 0.0,
                    },
                );
            }
        }
    }

    let had_reuse = !candidates.is_empty();
    // Reuse precedes every fresh-sheet candidate in compare_candidates.
    if candidates.len() == cand_limit {
        return had_reuse;
    }
    let mut fresh_options: Vec<(usize, u32, u32, bool)> =
        Vec::with_capacity(problem.sheets.len() * 2);
    for (stock_index, stock) in problem.sheets.iter().enumerate() {
        if stock.quantity.map(|quantity| state.usage_counts[stock_index] < quantity).unwrap_or(true)
        {
            for (width, height, rotated) in item.orientations_on(stock) {
                fresh_options.push((stock_index, width, height, rotated));
            }
        }
    }
    let need_projection = fresh_options.len() > 1;
    for (stock_index, width, height, rotated) in fresh_options {
        let stock = &problem.sheets[stock_index];
        let (eff_w, eff_h) = crate::two_d::model::effective_bounds(stock);
        let waste = u64::from(eff_w) * u64::from(eff_h) - u64::from(width) * u64::from(height);
        let short_side_fit = eff_w.saturating_sub(width).min(eff_h.saturating_sub(height));
        let long_side_fit = eff_w.saturating_sub(width).max(eff_h.saturating_sub(height));
        let projected_fit_count = if need_projection {
            let slot = &mut fresh_proj_cache[stock_index][usize::from(rotated)];
            *slot.get_or_insert_with(|| {
                projected_fresh_sheet_fit_count(problem, stock, width, height, remaining_items)
            })
        } else {
            0
        };
        push_split_candidates(
            candidates,
            cand_limit,
            strategy,
            eff_w,
            eff_h,
            split_heuristic,
            Candidate {
                sheet_index: state.sheets.len(),
                stock_or_free_index: stock_index,
                width,
                height,
                rotated,
                split_axis: SplitAxis::Horizontal,
                opens_new_sheet: true,
                projected_fit_count,
                waste,
                short_side_fit,
                long_side_fit,
                incremental_cost: stock.cost,
            },
        );
    }
    had_reuse
}

// A stable six-best insertion costs constant space and time per offered
// candidate. Later ties must follow earlier ones, including horizontal
// before vertical when both split directions are enabled.
fn push_split_candidates(
    candidates: &mut Vec<Candidate>,
    cand_limit: usize,
    strategy: GuillotineStrategy,
    free_width: u32,
    free_height: u32,
    split_heuristic: SplitHeuristic,
    base: Candidate,
) {
    let mut offer = |split_axis| {
        let candidate = Candidate { split_axis, ..base };
        let pos = candidates
            .partition_point(|old| !compare_candidates(strategy, old, &candidate).is_gt());
        if pos < cand_limit {
            candidates.truncate(cand_limit - 1);
            candidates.insert(pos, candidate);
        }
    };
    match split_heuristic {
        SplitHeuristic::BeamBoth => {
            offer(SplitAxis::Horizontal);
            offer(SplitAxis::Vertical);
        }
        _ => offer(preferred_split_axis(
            free_width,
            free_height,
            base.width,
            base.height,
            split_heuristic,
        )),
    }
}

fn preferred_split_axis(
    free_width: u32,
    free_height: u32,
    used_width: u32,
    used_height: u32,
    split_heuristic: SplitHeuristic,
) -> SplitAxis {
    let remaining_width = free_width.saturating_sub(used_width);
    let remaining_height = free_height.saturating_sub(used_height);
    match split_heuristic {
        SplitHeuristic::BeamBoth => SplitAxis::Horizontal,
        SplitHeuristic::ShorterLeftoverAxis => {
            if remaining_width <= remaining_height {
                SplitAxis::Vertical
            } else {
                SplitAxis::Horizontal
            }
        }
        SplitHeuristic::LongerLeftoverAxis => {
            if remaining_width <= remaining_height {
                SplitAxis::Horizontal
            } else {
                SplitAxis::Vertical
            }
        }
        SplitHeuristic::MinAreaSplit => {
            let horizontal_max = child_area_max(
                free_width,
                free_height,
                used_width,
                used_height,
                SplitAxis::Horizontal,
            );
            let vertical_max = child_area_max(
                free_width,
                free_height,
                used_width,
                used_height,
                SplitAxis::Vertical,
            );
            if horizontal_max <= vertical_max { SplitAxis::Horizontal } else { SplitAxis::Vertical }
        }
        SplitHeuristic::MaxAreaSplit => {
            let horizontal_max = child_area_max(
                free_width,
                free_height,
                used_width,
                used_height,
                SplitAxis::Horizontal,
            );
            let vertical_max = child_area_max(
                free_width,
                free_height,
                used_width,
                used_height,
                SplitAxis::Vertical,
            );
            if horizontal_max >= vertical_max { SplitAxis::Horizontal } else { SplitAxis::Vertical }
        }
    }
}

fn child_area_max(
    free_width: u32,
    free_height: u32,
    used_width: u32,
    used_height: u32,
    split_axis: SplitAxis,
) -> u64 {
    let (first, second) = match split_axis {
        SplitAxis::Horizontal => (
            u64::from(free_width) * u64::from(free_height.saturating_sub(used_height)),
            u64::from(free_width.saturating_sub(used_width)) * u64::from(used_height),
        ),
        SplitAxis::Vertical => (
            u64::from(free_width.saturating_sub(used_width)) * u64::from(free_height),
            u64::from(used_width) * u64::from(free_height.saturating_sub(used_height)),
        ),
    };
    first.max(second)
}

// Compute both the score and the cut from the same two rectangles, without
// allocating a child state. A fresh sheet contributes its physical area but
// may have a larger effective root under edge kerf relief.
fn preview_split(
    problem: &TwoDProblem,
    state: &BeamState,
    item_index: usize,
    candidate: Candidate,
) -> (Score, Split) {
    let mut score = state.score;
    let index = candidate.stock_or_free_index;
    let (stock, free) = if candidate.opens_new_sheet {
        let stock = &problem.sheets[index];
        let (width, height) = super::model::effective_bounds(stock);
        score.sheets += 1;
        let stock_area = u128::from(stock.width) * u128::from(stock.height);
        score.total_waste_area = score.total_waste_area.saturating_add(stock_area);
        score.total_cost += stock.cost;
        score.fragmentation = score.fragmentation.saturating_add(1);
        (stock, Rect { x: 0, y: 0, width, height })
    } else {
        let sheet = &state.sheets[candidate.sheet_index];
        (&problem.sheets[sheet.stock_index], sheet.free_rects[index])
    };

    let rect = Rect { x: free.x, y: free.y, width: candidate.width, height: candidate.height };
    score.total_waste_area =
        score.total_waste_area.saturating_sub(u128::from(rect.on_sheet_area(stock)));
    // The internal cut consumes one kerf. A child on the far side of a
    // cut needs positive dimensions and must originate strictly on the
    // physical sheet even under edge kerf relief. Keep the full strip first
    // in either split.
    let x = rect.x.saturating_add(rect.width).saturating_add(stock.kerf);
    let y = rect.y.saturating_add(rect.height).saturating_add(stock.kerf);
    let bottom = Rect {
        x: free.x,
        y,
        width: free.width,
        height: free.y.saturating_add(free.height).saturating_sub(y),
    };
    let right = Rect {
        x,
        y: free.y,
        width: free.x.saturating_add(free.width).saturating_sub(x),
        height: free.height,
    };
    let children = match candidate.split_axis {
        SplitAxis::Horizontal => [bottom, Rect { height: rect.height, ..right }],
        SplitAxis::Vertical => [right, Rect { width: rect.width, ..bottom }],
    }
    .map(|r| (r.x < stock.width && r.y < stock.height && r.width > 0 && r.height > 0).then_some(r));
    // Replace one free rectangle with zero, one, or two live children.
    score.fragmentation = match children {
        [None, None] => score.fragmentation.saturating_sub(1),
        [Some(_), Some(_)] => score.fragmentation.saturating_add(1),
        _ => score.fragmentation,
    };
    let split = Split {
        sheet_index: candidate.sheet_index,
        stock_or_free_index: index,
        placed: Placed { item: item_index, rect, rotated: candidate.rotated },
        children,
    };
    (score, split)
}

fn compare_candidates(
    strategy: GuillotineStrategy,
    left: &Candidate,
    right: &Candidate,
) -> Ordering {
    // Conditioning the projection comparison on the pair being compared
    // can create a cycle between two fresh sheets and an existing one.
    // Prefer reuse, then compare projected fit across fresh candidates.
    left.opens_new_sheet
        .cmp(&right.opens_new_sheet)
        .then_with(|| right.projected_fit_count.cmp(&left.projected_fit_count))
        .then_with(|| {
            strategy.compare(
                left.waste,
                left.short_side_fit,
                left.long_side_fit,
                right.waste,
                right.short_side_fit,
                right.long_side_fit,
            )
        })
        .then_with(|| left.incremental_cost.total_cmp(&right.incremental_cost))
        .then_with(|| left.width.max(left.height).cmp(&right.width.max(right.height)))
        .then_with(|| left.sheet_index.cmp(&right.sheet_index))
        .then_with(|| left.stock_or_free_index.cmp(&right.stock_or_free_index))
}

impl GuillotineStrategy {
    fn compare(
        self,
        left_waste: u64,
        left_short_side_fit: u32,
        left_long_side_fit: u32,
        right_waste: u64,
        right_short_side_fit: u32,
        right_long_side_fit: u32,
    ) -> Ordering {
        match self {
            Self::BestAreaFit => left_waste
                .cmp(&right_waste)
                .then_with(|| left_short_side_fit.cmp(&right_short_side_fit))
                .then_with(|| left_long_side_fit.cmp(&right_long_side_fit)),
            Self::BestShortSideFit => left_short_side_fit
                .cmp(&right_short_side_fit)
                .then_with(|| left_long_side_fit.cmp(&right_long_side_fit))
                .then_with(|| left_waste.cmp(&right_waste)),
            Self::BestLongSideFit => left_long_side_fit
                .cmp(&right_long_side_fit)
                .then_with(|| left_short_side_fit.cmp(&right_short_side_fit))
                .then_with(|| left_waste.cmp(&right_waste)),
        }
    }

    fn note(self, split_heuristic: SplitHeuristic) -> &'static str {
        match (self, split_heuristic) {
            (Self::BestAreaFit, SplitHeuristic::BeamBoth) => {
                "beam search over guillotine split decisions"
            }
            (Self::BestAreaFit, SplitHeuristic::ShorterLeftoverAxis) => {
                "guillotine beam search with shorter-leftover-axis splitting"
            }
            (Self::BestAreaFit, SplitHeuristic::LongerLeftoverAxis) => {
                "guillotine beam search with longer-leftover-axis splitting"
            }
            (Self::BestAreaFit, SplitHeuristic::MinAreaSplit) => {
                "guillotine beam search with minimum-area split selection"
            }
            (Self::BestAreaFit, SplitHeuristic::MaxAreaSplit) => {
                "guillotine beam search with maximum-area split selection"
            }
            (Self::BestShortSideFit, _) => {
                "guillotine beam search with best-short-side-fit candidate ranking"
            }
            (Self::BestLongSideFit, _) => {
                "guillotine beam search with best-long-side-fit candidate ranking"
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::two_d::{RectDemand2D, Sheet2D, TwoDOptions, TwoDProblem};

    use super::{
        SplitAxis, SplitHeuristic, child_area_max, preferred_split_axis, solve_guillotine,
        solve_guillotine_blsf, solve_guillotine_bssf, solve_guillotine_llas,
        solve_guillotine_max_area_split, solve_guillotine_min_area_split, solve_guillotine_slas,
    };

    #[test]
    fn a_missing_beam_is_an_error_even_for_an_empty_order() {
        assert!(matches!(
            super::beam_winner(Vec::new()),
            Err(crate::BinPackingError::InvalidSolution { reason }) if reason == "empty guillotine beam"
        ));
        assert!(super::beam_winner(vec![Default::default()]).is_ok());
    }

    #[test]
    fn fresh_and_existing_candidates_have_a_transitive_order() {
        use super::{Candidate, GuillotineStrategy, compare_candidates};

        let existing = Candidate {
            sheet_index: 0,
            stock_or_free_index: 0,
            width: 2,
            height: 2,
            rotated: false,
            split_axis: SplitAxis::Horizontal,
            opens_new_sheet: false,
            projected_fit_count: 0,
            waste: 6,
            short_side_fit: 0,
            long_side_fit: 3,
            incremental_cost: 0.0,
        };
        let large = Candidate {
            opens_new_sheet: true,
            projected_fit_count: 3,
            waste: 12,
            long_side_fit: 6,
            sheet_index: 1,
            ..existing
        };
        let small = Candidate {
            projected_fit_count: 1,
            waste: 0,
            long_side_fit: 0,
            stock_or_free_index: 1,
            ..large
        };
        let precedes = |a, b| compare_candidates(GuillotineStrategy::BestAreaFit, a, b).is_lt();
        assert!(precedes(&existing, &large));
        assert!(precedes(&large, &small));
        assert!(precedes(&existing, &small));
    }

    #[test]
    fn beam_ties_keep_stock_and_split_order_across_the_cutoff() {
        let problem = TwoDProblem {
            sheets: ["first", "second", "third", "fourth"]
                .into_iter()
                .map(|name| Sheet2D {
                    name: name.to_string(),
                    width: 10,
                    height: 10,
                    cost: 0.5,
                    quantity: Some(1),
                    kerf: 0,
                    edge_kerf_relief: false,
                })
                .collect(),
            demands: [6, 4]
                .into_iter()
                .map(|side| RectDemand2D {
                    name: side.to_string(),
                    width: side,
                    height: side,
                    quantity: 1,
                    can_rotate: false,
                })
                .collect(),
        };
        for width in [0, 1, 3, 8, usize::MAX] {
            let options = TwoDOptions { beam_width: width, ..TwoDOptions::default() };
            let result = solve_guillotine(&problem, &options).expect("pack ties");
            assert_eq!(result.metrics.explored_states, 1 + width.clamp(1, 6));
            assert_eq!(result.sheet_count, 1);
            assert!(result.unplaced.is_empty());
            let layout = &result.layouts[0];
            assert_eq!(layout.sheet_name, "first");
            // Horizontal wins the initial tie. Its smaller remainder is
            // on the right. Vertical would put the second piece below.
            let p = &layout.placements[1];
            assert_eq!((p.x, p.y), (6, 0));
        }
    }

    #[test]
    fn clipped_fragments_and_exhausted_stock_keep_siblings_independent() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "stock".to_string(),
                width: 10,
                height: 10,
                cost: 2.5,
                quantity: Some(1),
                kerf: 2,
                edge_kerf_relief: true,
            }],
            demands: [("start", 6), ("end", 4), ("short", 4)]
                .into_iter()
                .map(|(name, width)| RectDemand2D {
                    name: name.to_string(),
                    width,
                    height: 10,
                    quantity: 1,
                    can_rotate: false,
                })
                .collect(),
        };
        for (width, explored) in [(1, 3), (3, 6), (usize::MAX, 7)] {
            let options = TwoDOptions { beam_width: width, ..TwoDOptions::default() };
            let result = solve_guillotine(&problem, &options).expect("pack up to cap");
            assert_eq!(result.metrics.explored_states, explored);
            assert_eq!(result.sheet_count, 1);
            assert_eq!(result.total_cost, 2.5);
            assert_eq!(result.total_waste_area, 20);
            let p = &result.layouts[0].placements[1];
            assert_eq!(p.name, "end");
            assert_eq!((p.x, p.width), (8, 4));
            assert_eq!(result.unplaced, problem.demands[2..]);
        }
    }

    #[test]
    fn guillotine_beam_search_finds_feasible_layout() {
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

        let solution = solve_guillotine(&problem, &TwoDOptions::default()).expect("pack");
        assert_eq!(solution.sheet_count, 1);
        assert!(solution.unplaced.is_empty());
    }

    #[test]
    fn guillotine_marks_items_unplaced_when_no_candidates_are_available() {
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

        let solution =
            solve_guillotine(&problem, &TwoDOptions { beam_width: 1, ..TwoDOptions::default() })
                .expect("pack");
        assert_eq!(solution.sheet_count, 1);
        assert_eq!(solution.unplaced.len(), 1);
    }

    #[test]
    fn guillotine_variants_are_available() {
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

        let bssf = solve_guillotine_bssf(&problem, &TwoDOptions::default()).expect("bssf");
        let blsf = solve_guillotine_blsf(&problem, &TwoDOptions::default()).expect("blsf");
        let slas = solve_guillotine_slas(&problem, &TwoDOptions::default()).expect("slas");
        let llas = solve_guillotine_llas(&problem, &TwoDOptions::default()).expect("llas");
        let min_area =
            solve_guillotine_min_area_split(&problem, &TwoDOptions::default()).expect("min_area");
        let max_area =
            solve_guillotine_max_area_split(&problem, &TwoDOptions::default()).expect("max_area");
        assert_eq!(bssf.algorithm, "guillotine_best_short_side_fit");
        assert_eq!(blsf.algorithm, "guillotine_best_long_side_fit");
        assert_eq!(slas.algorithm, "guillotine_shorter_leftover_axis");
        assert_eq!(llas.algorithm, "guillotine_longer_leftover_axis");
        assert_eq!(min_area.algorithm, "guillotine_min_area_split");
        assert_eq!(max_area.algorithm, "guillotine_max_area_split");
        assert!(bssf.unplaced.is_empty());
        assert!(blsf.unplaced.is_empty());
        assert!(slas.unplaced.is_empty());
        assert!(llas.unplaced.is_empty());
        assert!(min_area.unplaced.is_empty());
        assert!(max_area.unplaced.is_empty());
    }

    /// Place a 4x5 item into a 10x20 free rect and verify each split heuristic
    /// picks the documented axis. With these dimensions every heuristic produces a
    /// distinct decision, so this test catches sign-flip regressions in the rule
    /// table.
    #[test]
    fn preferred_split_axis_matches_jylanki_split_rules() {
        // free 10x20, used 4x5 -> remaining 6 wide, 15 tall
        let (fw, fh, uw, uh) = (10_u32, 20_u32, 4_u32, 5_u32);

        // BeamBoth never asks for a preferred axis (the caller emits both candidates),
        // but the function still has to return *something*; we lock in Horizontal as
        // the documented placeholder so a future change has to update the test.
        assert_eq!(
            preferred_split_axis(fw, fh, uw, uh, SplitHeuristic::BeamBoth),
            SplitAxis::Horizontal,
        );

        // SAS preserves the *shorter* leftover side as a solid slab. The 6-wide
        // residual column is shorter than the 15-tall residual row, so SAS splits
        // vertically (cut runs top-to-bottom, leaving the right slab full-height).
        assert_eq!(
            preferred_split_axis(fw, fh, uw, uh, SplitHeuristic::ShorterLeftoverAxis),
            SplitAxis::Vertical,
        );

        // LAS preserves the *longer* leftover side. Same residuals, opposite choice:
        // splits horizontally so the bottom strip stays full-width (10 wide x 15 tall).
        assert_eq!(
            preferred_split_axis(fw, fh, uw, uh, SplitHeuristic::LongerLeftoverAxis),
            SplitAxis::Horizontal,
        );

        // child_area_max for these dimensions:
        //   Horizontal: max(10*15, 6*5) = max(150, 30) = 150
        //   Vertical:   max(6*20, 4*15) = max(120, 60) = 120
        // MIN picks the axis with the smaller worst-case child -> Vertical (120).
        // MAX picks the axis with the larger  worst-case child -> Horizontal (150).
        assert_eq!(child_area_max(fw, fh, uw, uh, SplitAxis::Horizontal), 150);
        assert_eq!(child_area_max(fw, fh, uw, uh, SplitAxis::Vertical), 120);
        assert_eq!(
            preferred_split_axis(fw, fh, uw, uh, SplitHeuristic::MinAreaSplit),
            SplitAxis::Vertical,
        );
        assert_eq!(
            preferred_split_axis(fw, fh, uw, uh, SplitHeuristic::MaxAreaSplit),
            SplitAxis::Horizontal,
        );
    }

    #[test]
    fn guillotine_edge_relief_packs_two_pieces_on_one_sheet_with_overrun() {
        use crate::two_d::model::{RectDemand2D, Sheet2D, TwoDOptions, TwoDProblem};

        // Two 24-wide parts + 1 kerf = 49 > 48 sheet width. Without relief
        // they must go on separate sheets. With relief the second part's
        // trailing edge lands at 49 (one kerf past 48) on a single sheet.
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
            solve_guillotine(&problem, &TwoDOptions::default()).expect("guillotine should solve");

        assert_eq!(solution.sheet_count, 1, "both parts should land on one sheet");
        let sheet = &solution.layouts[0];
        assert_eq!(sheet.placements.len(), 2);

        // Part A flush at x=0, part B at x=25 (= 24 + kerf).
        let xs: Vec<u32> = sheet.placements.iter().map(|p| p.x).collect();
        assert!(xs.contains(&0));
        assert!(xs.contains(&25));

        // The trailing placement extends to x + width = 49 = sheet.width + kerf.
        let max_right =
            sheet.placements.iter().map(|p| p.x + p.width).max().expect("placements nonempty");
        assert_eq!(max_right, 49);
    }

    #[test]
    fn guillotine_edge_relief_off_rejects_two_piece_overrun() {
        use crate::two_d::model::{RectDemand2D, Sheet2D, TwoDOptions, TwoDProblem};

        // Same problem with edge relief OFF — the two parts do NOT fit on
        // one 48-wide sheet (would need 49). They either go on two sheets
        // or one is unplaced.
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "s".into(),
                width: 48,
                height: 10,
                cost: 1.0,
                quantity: None,
                kerf: 1,
                edge_kerf_relief: false,
            }],
            demands: vec![RectDemand2D {
                name: "p".into(),
                width: 24,
                height: 10,
                quantity: 2,
                can_rotate: false,
            }],
        };

        let solution = solve_guillotine(&problem, &TwoDOptions::default())
            .expect("guillotine should still run");

        assert!(
            solution.sheet_count >= 2 || !solution.unplaced.is_empty(),
            "two parts cannot share one sheet without edge relief"
        );
    }

    /// Symmetric case: when the leftover sides are equal, every rule must still
    /// be deterministic. The current convention picks Vertical for SAS (the
    /// `<=` branch) and Horizontal for LAS, and Horizontal for both area rules
    /// because the children are identical and the `<=` / `>=` tie-break selects
    /// the first arm. Locking these in keeps refactors honest.
    #[test]
    fn preferred_split_axis_is_deterministic_on_symmetric_remainders() {
        // free 10x10, used 4x4 -> remaining 6x6, perfectly symmetric.
        let (fw, fh, uw, uh) = (10_u32, 10_u32, 4_u32, 4_u32);

        assert_eq!(
            preferred_split_axis(fw, fh, uw, uh, SplitHeuristic::ShorterLeftoverAxis),
            SplitAxis::Vertical,
        );
        assert_eq!(
            preferred_split_axis(fw, fh, uw, uh, SplitHeuristic::LongerLeftoverAxis),
            SplitAxis::Horizontal,
        );
        assert_eq!(
            preferred_split_axis(fw, fh, uw, uh, SplitHeuristic::MinAreaSplit),
            SplitAxis::Horizontal,
        );
        assert_eq!(
            preferred_split_axis(fw, fh, uw, uh, SplitHeuristic::MaxAreaSplit),
            SplitAxis::Horizontal,
        );
    }
}
