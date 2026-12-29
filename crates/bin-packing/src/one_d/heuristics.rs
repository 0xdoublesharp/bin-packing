mod mixed;

use rand::{RngExt, SeedableRng, prelude::SliceRandom, rngs::SmallRng};
use std::collections::BTreeSet;

use crate::price::OrderedFloat;
use crate::{BinPackingError, Result};

use super::model::{
    OneDOptions, OneDProblem, OneDSolution, PackedBin, PieceInstance, SolverMetrics1D, Stock1D,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PlacementStrategy {
    FirstFit,
    BestFit,
}

pub(super) fn solve_ffd(problem: &OneDProblem, _options: &OneDOptions) -> Result<OneDSolution> {
    solve_decreasing(problem, PlacementStrategy::FirstFit)
}

pub(super) fn solve_bfd(problem: &OneDProblem, _options: &OneDOptions) -> Result<OneDSolution> {
    solve_decreasing(problem, PlacementStrategy::BestFit)
}

fn construction_metrics(notes: Vec<String>) -> SolverMetrics1D {
    SolverMetrics1D {
        iterations: 1,
        generated_patterns: 0,
        enumerated_patterns: 0,
        explored_states: 0,
        notes,
    }
}

fn solve_decreasing(problem: &OneDProblem, strategy: PlacementStrategy) -> Result<OneDSolution> {
    let mut pieces = problem.expanded_pieces();
    sort_pieces_descending(&mut pieces);
    let (bins, unplaced) = pack_ordered(problem, pieces, strategy)?;
    let (algorithm, note) = match strategy {
        PlacementStrategy::FirstFit => {
            ("first_fit_decreasing", "deterministic descending construction")
        }
        PlacementStrategy::BestFit => {
            ("best_fit_decreasing", "deterministic best-fit-decreasing construction")
        }
    };
    Ok(OneDSolution::from_bins(
        algorithm,
        false,
        None,
        &problem.stock,
        &bins,
        &unplaced,
        construction_metrics(vec![note.into()]),
    ))
}

pub(super) fn solve_local_search(
    problem: &OneDProblem,
    options: &OneDOptions,
) -> Result<OneDSolution> {
    let mut best = solve_portfolio(problem, options)?;
    best.algorithm = "local_search".into();
    Ok(best)
}

pub(super) fn solve_portfolio(
    problem: &OneDProblem,
    options: &OneDOptions,
) -> Result<OneDSolution> {
    let mut baseline_pieces = problem.expanded_pieces();
    sort_pieces_descending(&mut baseline_pieces);

    if let Some(solution) = mixed::solve(problem, options, &baseline_pieces)? {
        return Ok(solution);
    }

    let (mut initial_ffd, mut initial_ffd_unplaced) =
        pack_ordered(problem, baseline_pieces.clone(), PlacementStrategy::FirstFit)?;

    // For one stock, a complete packing fixes both cost and waste at any
    // given bar count. Try redistributing cuts before paying for restarts.
    let mut exchanged = false;
    let mut completed = false;
    let mut bound = None;
    let mut tight = false;
    if let [stock] = problem.stock.as_slice() {
        let load: u64 = problem
            .demands
            .iter()
            .map(|cut| u64::from(cut.length.saturating_add(stock.kerf)) * cut.quantity as u64)
            .sum();
        let capacity = stock.pattern_capacity(&problem.demands);
        let mut lower = load.div_ceil(u64::from(capacity)) as usize;
        exchanged = super::exchange::repair(
            stock,
            &mut initial_ffd,
            &mut initial_ffd_unplaced,
            lower,
            options.improvement_rounds,
        );
        if options.algorithm == super::OneDAlgorithm::Auto
            && options.improvement_rounds > 0
            && options.auto_exact_max_quantity > 0
            && options.auto_exact_max_types > 0
            && options.exact_pattern_limit > 0
            && (initial_ffd.len() > lower || !initial_ffd_unplaced.is_empty())
        {
            let limit = if initial_ffd_unplaced.is_empty() {
                initial_ffd.len().saturating_sub(1)
            } else {
                stock.available.unwrap_or(initial_ffd.len())
            };
            if limit >= lower
                && let Some(plan) =
                    super::completion::improve(&baseline_pieces, stock, capacity, &mut lower, limit)
            {
                initial_ffd = plan;
                initial_ffd_unplaced.clear();
                completed = true;
            }
            bound = Some(lower);
        }
        tight = initial_ffd_unplaced.is_empty() && lower == initial_ffd.len();
    }
    let mut best_solution = OneDSolution::from_bins(
        if completed {
            "bin_completion"
        } else if exchanged {
            "local_search"
        } else {
            "first_fit_decreasing"
        },
        tight,
        tight.then_some(initial_ffd.len() as f64),
        &problem.stock,
        &initial_ffd,
        &initial_ffd_unplaced,
        construction_metrics(Vec::new()),
    );
    if exchanged && !completed {
        best_solution.metrics.notes.push("repacked cuts across two destination bars".into());
    }
    let mut best_start_note = if completed {
        "started from bin_completion".to_string()
    } else {
        "started from first_fit_decreasing".to_string()
    };
    if tight {
        best_solution.metrics.notes.push(best_start_note);
        best_solution.metrics.notes.push(if bound.is_some() {
            "packing meets the bar count bound".into()
        } else if exchanged {
            "bar exchange meets the material bound".into()
        } else {
            "first fit meets the material bound".into()
        });
        return Ok(best_solution);
    }

    let (initial_bfd, initial_bfd_unplaced) =
        pack_ordered(problem, baseline_pieces.clone(), PlacementStrategy::BestFit)?;
    let candidate = OneDSolution::from_bins(
        "best_fit_decreasing",
        false,
        None,
        &problem.stock,
        &initial_bfd,
        &initial_bfd_unplaced,
        construction_metrics(Vec::new()),
    );

    if candidate.is_better_than(&best_solution) {
        best_solution = candidate;
        best_start_note = "started from best_fit_decreasing".to_string();
    }
    if bound == Some(best_solution.stock_count) && best_solution.unplaced.is_empty() {
        best_solution.exact = true;
        best_solution.lower_bound = Some(best_solution.stock_count as f64);
        best_solution.metrics.iterations = 2;
        best_solution.metrics.notes.push(best_start_note);
        best_solution.metrics.notes.push("best fit meets the bar count bound".into());
        return Ok(best_solution);
    }

    // A complete single-stock tie fixes cost and waste. Do not build
    // public layouts and clone their labels in runs which cannot win.
    let cutoff = if problem.stock.len() == 1 && best_solution.unplaced.is_empty() {
        // Restarts rank and eliminate by length and demand index alone.
        // Restore names only for a contender that survives the count test.
        for p in &mut baseline_pieces {
            p.name = String::new();
        }
        best_solution.stock_count
    } else {
        usize::MAX
    };
    let base_seed = options.seed.unwrap_or(DEFAULT_SEED);
    let mut iterations = 2;
    let mut best_notes = vec![
        best_start_note,
        "combines multistart reorderings with a bin-elimination repair pass".to_string(),
    ];

    let runs = options.multistart_runs.max(1);
    let run_results = crate::parallel::ordered_runs(runs, |run| -> Result<_> {
        let mut rng = SmallRng::seed_from_u64(crate::parallel::iteration_seed(base_seed, run));
        let mut pieces = baseline_pieces.clone();
        perturb_piece_order(&mut pieces, &mut rng);

        let strategy =
            if run % 2 == 0 { PlacementStrategy::BestFit } else { PlacementStrategy::FirstFit };

        let bin_cap =
            (cutoff != usize::MAX).then(|| cutoff.saturating_add(options.improvement_rounds));
        let (mut bins, unplaced) = pack_ordered_capped(problem, pieces, strategy, bin_cap)?;
        if cutoff != usize::MAX
            && (!unplaced.is_empty()
                || bins.len() >= cutoff.saturating_add(options.improvement_rounds))
        {
            return Ok(None);
        }
        if unplaced.is_empty() {
            eliminate_bins(problem, &mut bins, options.improvement_rounds);
        }
        if cutoff != usize::MAX {
            if bins.len() >= cutoff {
                return Ok(None);
            }
            for piece in bins.iter_mut().flat_map(|bin| &mut bin.pieces) {
                piece.name.clone_from(&problem.demands[piece.demand_index].name);
            }
        }
        Ok(Some(OneDSolution::from_bins(
            "local_search",
            false,
            None,
            &problem.stock,
            &bins,
            &unplaced,
            SolverMetrics1D {
                iterations: 0,
                generated_patterns: 0,
                enumerated_patterns: 0,
                explored_states: 0,
                notes: vec![format!(
                    "run {} used {}",
                    run + 1,
                    match strategy {
                        PlacementStrategy::FirstFit => "first_fit",
                        PlacementStrategy::BestFit => "best_fit",
                    }
                )],
            },
        )))
    });

    for (run, result) in run_results.enumerate() {
        iterations += 1;
        if let Some(solution) = result?
            && solution.is_better_than(&best_solution)
        {
            best_notes.push(format!("accepted improved run {}", run + 1));
            best_solution = solution;
            if bound == Some(best_solution.stock_count) && best_solution.unplaced.is_empty() {
                break;
            }
        }
    }

    if let Some(lower) = bound
        && best_solution.unplaced.is_empty()
    {
        best_solution.lower_bound = Some(lower as f64);
        best_solution.exact = best_solution.stock_count == lower;
    }
    best_solution.metrics.iterations = iterations;
    best_solution.metrics.notes.extend(best_notes);
    Ok(best_solution)
}

// Default deterministic seed for reproducible runs when the caller doesn't
// supply one. The literal encodes "BINPACK0" in ASCII so `grep` can find it.
const DEFAULT_SEED: u64 = 0x4249_4E50_4143_4B30;

#[cfg(test)]
fn seeded_rng(seed: Option<u64>) -> SmallRng {
    match seed {
        Some(seed) => SmallRng::seed_from_u64(seed),
        None => SmallRng::seed_from_u64(DEFAULT_SEED),
    }
}

type Packing = (Vec<PackedBin>, Vec<PieceInstance>);

fn pack_ordered(
    problem: &OneDProblem,
    ordered_pieces: Vec<PieceInstance>,
    strategy: PlacementStrategy,
) -> Result<Packing> {
    pack_ordered_capped(problem, ordered_pieces, strategy, None)
}

fn pack_ordered_capped(
    problem: &OneDProblem,
    ordered_pieces: Vec<PieceInstance>,
    strategy: PlacementStrategy,
    bin_cap: Option<usize>,
) -> Result<Packing> {
    if let [stock] = problem.stock.as_slice() {
        if ordered_pieces.len() < INDEX_THRESHOLD {
            return pack_short_order(stock, ordered_pieces, strategy);
        }
        return pack_indexed(stock, ordered_pieces, strategy, bin_cap);
    }
    pack_scanned(problem, ordered_pieces, strategy)
}

const INDEX_THRESHOLD: usize = 128;

// Every open bar pays a gap. Narrow only after the sum fits the remaining
// length. RustAxis.lean checks both compiler profiles against BarScan.lean.
fn open_bar_waste(remaining: u32, length: u32, kerf: u32) -> Option<u32> {
    let needed = length as u64 + kerf as u64;
    if needed <= remaining as u64 { Some(remaining - needed as u32) } else { None }
}

// With one stock the cost tie-break is constant. Scan just the remaining
// lengths in opening order, then move the cut into the winning bar.
fn pack_short_order(
    stock: &Stock1D,
    pieces: Vec<PieceInstance>,
    strategy: PlacementStrategy,
) -> Result<Packing> {
    let mut remaining = [0u32; INDEX_THRESHOLD];
    let mut bins = Vec::new();
    let mut unplaced = Vec::new();
    let capacity = stock.usable_length();
    for piece in pieces {
        let mut fits = remaining[..bins.len()].iter().enumerate().filter_map(|(i, &room)| {
            open_bar_waste(room, piece.length, stock.kerf).map(|waste| (i, waste))
        });
        let existing = match strategy {
            PlacementStrategy::FirstFit => fits.next(),
            PlacementStrategy::BestFit => fits.min_by_key(|&(_, waste)| waste),
        };
        let (i, waste) = if let Some(hit) = existing {
            hit
        } else {
            if piece.length > capacity || stock.available.is_some_and(|max| bins.len() >= max) {
                unplaced.push(piece);
                continue;
            }
            // The first cut on a new bar pays no gap.
            bins.push(PackedBin::new(0));
            (bins.len() - 1, capacity - piece.length)
        };
        add_fitting_cut(&mut bins[i], piece, stock, "bar rejected a fitting cut")?;
        remaining[i] = waste;
        debug_assert_eq!(waste, bins[i].remaining_length(stock));
    }
    Ok((bins, unplaced))
}

/// First fit descends range maxima in opening order (BarScan.first_fit_padded).
/// Best fit minimizes (room, price, index). A single stock uses the zero-sized
/// key `()` because all of its bars have the same price.
#[derive(Clone)]
enum RoomIndex<Price> {
    First(Vec<u32>),
    Best(BTreeSet<(u32, Price, usize)>),
}

impl<Price: Copy + Ord> RoomIndex<Price> {
    fn new(strategy: PlacementStrategy, max_bars: usize) -> Self {
        match strategy {
            PlacementStrategy::FirstFit => Self::First(vec![0; 2 * max_bars.next_power_of_two()]),
            PlacementStrategy::BestFit => Self::Best(BTreeSet::new()),
        }
    }

    // Every selected bar is updated before the next lookup. The sorted
    // set needs its old key removed, while a tree leaf is overwritten.
    fn take(&mut self, length: u32, minimum_price: Price) -> Option<usize> {
        match self {
            Self::First(maxima) => {
                if maxima[1] < length {
                    return None;
                }
                let base = maxima.len() / 2;
                let mut node = 1;
                while node < base {
                    node *= 2;
                    node += usize::from(maxima[node] < length);
                }
                Some(node - base)
            }
            Self::Best(by_room) => {
                let key = *by_room.range((length, minimum_price, 0)..).next()?;
                let removed = by_room.remove(&key);
                debug_assert!(removed);
                Some(key.2)
            }
        }
    }

    fn update(&mut self, index: usize, room: u32, price: Price, shortest: u32) {
        match self {
            Self::First(maxima) => {
                let mut node = maxima.len() / 2 + index;
                maxima[node] = room;
                while node > 1 {
                    let maximum = maxima[node].max(maxima[node ^ 1]);
                    node /= 2;
                    if maxima[node] == maximum {
                        break;
                    }
                    maxima[node] = maximum;
                }
            }
            Self::Best(by_room) => {
                if room >= shortest {
                    let inserted = by_room.insert((room, price, index));
                    debug_assert!(inserted);
                }
            }
        }
    }
}

/// Open bars pay kerf on their next cut. Indexing their usable residuals
/// takes O(n log n) time and O(n) space, independent of lengths.
fn pack_indexed(
    stock: &Stock1D,
    pieces: Vec<PieceInstance>,
    strategy: PlacementStrategy,
    bin_cap: Option<usize>,
) -> Result<Packing> {
    let mut bins = Vec::new();
    let mut unplaced = Vec::new();
    // Each new bar consumes a cut and must pass both opening limits.
    // A capped restart need not allocate a leaf for every requested cut.
    let max_bars =
        pieces.len().min(stock.available.unwrap_or(usize::MAX)).min(bin_cap.unwrap_or(usize::MAX));
    let mut rooms = RoomIndex::new(strategy, max_bars);
    for piece in pieces {
        let i = if let Some(i) = rooms.take(piece.length, ()) {
            i
        } else {
            if stock.available.is_some_and(|max| bins.len() >= max) {
                unplaced.push(piece);
                continue;
            }
            if bin_cap.is_some_and(|cap| bins.len() >= cap) {
                unplaced.push(piece);
                return Ok((bins, unplaced));
            }
            bins.push(PackedBin::new(0));
            bins.len() - 1
        };
        add_fitting_cut(&mut bins[i], piece, stock, "indexed bar rejected a fitting cut")?;
        let free = bins[i].remaining_length(stock).saturating_sub(stock.kerf);
        rooms.update(i, free, (), 1);
    }
    Ok((bins, unplaced))
}

fn add_fitting_cut(
    bin: &mut PackedBin,
    piece: PieceInstance,
    stock: &Stock1D,
    error: &'static str,
) -> Result<()> {
    if !bin.add_piece(piece, stock) {
        return Err(BinPackingError::Unsupported(error.into()));
    }
    Ok(())
}

fn pack_scanned(
    problem: &OneDProblem,
    ordered_pieces: Vec<PieceInstance>,
    strategy: PlacementStrategy,
) -> Result<Packing> {
    scan_with_slack(problem, ordered_pieces, strategy, None)
}

// Like an indexed restart, a bounded scan stops at the first unplaced cut.
// Only unbounded scans must report all shortages to the caller.
fn scan_with_slack(
    problem: &OneDProblem,
    ordered_pieces: Vec<PieceInstance>,
    strategy: PlacementStrategy,
    mut slack: Option<mixed::Slack<'_>>,
) -> Result<Packing> {
    let mut bins: Vec<PackedBin> = Vec::new();
    let mut usage_counts = vec![0_usize; problem.stock.len()];
    let mut unplaced = Vec::new();

    // With unlimited inventory a new bar that cannot take any remaining cut
    // is independent of the suffix. Precompute the shortest future length
    // in the actual (possibly perturbed) order, including duplicate lengths.
    let mut shortest = Vec::new();
    if problem.stock.len() > 1 && problem.stock.iter().all(|s| s.available.is_none()) {
        let mut min = u32::MAX;
        for piece in ordered_pieces.iter().rev() {
            shortest.push(min);
            min = min.min(piece.length);
        }
    }
    let mut remaining = ordered_pieces.into_iter();
    while let Some(piece) = remaining.next() {
        let min_future = shortest.pop();
        if let Some(bin_index) = choose_existing_bin(problem, &bins, &piece, strategy) {
            let stock_index = bins[bin_index].stock_index;
            let stock = &problem.stock[stock_index];
            let inserted = bins[bin_index].add_piece(piece, stock);
            debug_assert!(inserted, "existing feasibility check failed");
            continue;
        }

        if let Some(stock_index) = choose_new_stock(
            problem,
            &piece,
            &usage_counts,
            &bins,
            remaining.as_slice(),
            strategy,
            min_future,
        ) && slack.as_mut().is_none_or(|limit| limit.charge(stock_index))
        {
            bins.push(open_bin(problem, stock_index, &piece)?);
            usage_counts[stock_index] = usage_counts[stock_index].saturating_add(1);
        } else {
            unplaced.push(piece);
            if slack.is_some() {
                break;
            }
        }
    }

    Ok((bins, unplaced))
}

// A rejected cut after stock selection is an internal inconsistency,
// distinct from a demand that cannot be filled from available inventory.
fn open_bin(problem: &OneDProblem, stock_index: usize, piece: &PieceInstance) -> Result<PackedBin> {
    let mut bin = PackedBin::new(stock_index);
    if !bin.add_piece(piece.clone(), &problem.stock[stock_index]) {
        return Err(BinPackingError::Unsupported(format!(
            "internal invariant violation: fresh bin rejected piece `{}` of length {}",
            piece.name, piece.length
        )));
    }
    Ok(bin)
}

fn choose_existing_bin(
    problem: &OneDProblem,
    bins: &[PackedBin],
    piece: &PieceInstance,
    strategy: PlacementStrategy,
) -> Option<usize> {
    match strategy {
        PlacementStrategy::FirstFit => bins.iter().enumerate().find_map(|(index, bin)| {
            let stock = &problem.stock[bin.stock_index];
            bin.can_fit_piece(piece, stock).then_some(index)
        }),
        PlacementStrategy::BestFit => bins
            .iter()
            .enumerate()
            .filter_map(|(index, bin)| {
                let stock = &problem.stock[bin.stock_index];
                let remaining = bin.remaining_length(stock);
                let delta = bin.delta_for_piece(piece, stock)?;
                Some((index, remaining.saturating_sub(delta), stock.cost))
            })
            .min_by(|left, right| left.1.cmp(&right.1).then_with(|| left.2.total_cmp(&right.2)))
            .map(|(index, _, _)| index),
    }
}

fn choose_new_stock(
    problem: &OneDProblem,
    piece: &PieceInstance,
    usage_counts: &[usize],
    bins: &[PackedBin],
    remaining_pieces: &[PieceInstance],
    strategy: PlacementStrategy,
    min_future: Option<u32>,
) -> Option<usize> {
    let candidate_indices = feasible_new_stock_indices(problem, piece, usage_counts);
    if candidate_indices.len() <= 1 {
        return candidate_indices.into_iter().next();
    }

    // All candidates induce the same future decisions when the new bar
    // cannot participate and inventory cannot run out. Only the immediate
    // waste and price can then affect the projected score.
    let shortest = min_future
        .unwrap_or_else(|| remaining_pieces.iter().map(|p| p.length).min().unwrap_or(u32::MAX));
    if min_future.is_some()
        && candidate_indices.iter().all(|&idx| {
            let stock = &problem.stock[idx];
            stock.usable_length().saturating_sub(piece.length).saturating_sub(stock.kerf) < shortest
        })
    {
        return candidate_indices
            .into_iter()
            .min_by(|&a, &b| compare_immediate_new_stock(problem, piece, a, b));
    }

    let prefix = Projection::new(problem, bins, remaining_pieces.len(), strategy, shortest);
    let mut best: Option<(usize, StockProjection)> = None;
    for stock_index in candidate_indices {
        let Some(projection) = prefix.clone().finish(
            problem,
            usage_counts,
            piece,
            stock_index,
            remaining_pieces,
            best.as_ref().map(|(_, score)| score),
        ) else {
            continue;
        };
        if best.as_ref().is_none_or(|(index, score)| {
            compare_stock_projections(&projection, score)
                .then_with(|| compare_immediate_new_stock(problem, piece, stock_index, *index))
                .is_lt()
        }) {
            best = Some((stock_index, projection));
        }
    }
    best.map(|(stock_index, _)| stock_index)
}

fn choose_new_stock_greedy(
    problem: &OneDProblem,
    piece: &PieceInstance,
    usage_counts: &[usize],
) -> Option<usize> {
    problem
        .stock
        .iter()
        .enumerate()
        .filter(|(i, stock)| {
            stock.usable_length() >= piece.length
                && stock.available.is_none_or(|max| usage_counts[*i] < max)
        })
        .map(|(i, _)| i)
        .min_by(|left, right| compare_immediate_new_stock(problem, piece, *left, *right))
}

fn feasible_new_stock_indices(
    problem: &OneDProblem,
    piece: &PieceInstance,
    usage_counts: &[usize],
) -> Vec<usize> {
    problem
        .stock
        .iter()
        .enumerate()
        .filter_map(|(index, stock)| {
            (stock.usable_length() >= piece.length
                && stock.available.map(|available| usage_counts[index] < available).unwrap_or(true))
            .then_some(index)
        })
        .collect()
}

#[derive(Debug, Clone, Copy, PartialEq)]
struct StockProjection {
    unplaced_count: usize,
    stock_count: usize,
    total_waste: u64,
    total_cost: f64,
}

// A projected bar only needs its room after the next kerf and its stock
// index. Bars too short for the remaining cuts contribute to totals but
// need no index entry. Insertion order among surviving bars is unchanged.
#[derive(Clone)]
struct Projection {
    score: StockProjection,
    shortest: u32,
    bars: Vec<(u32, usize)>,
    rooms: RoomIndex<OrderedFloat>,
}

impl Projection {
    // For n cuts and fixed stock types this makes each suffix O(n log n)
    // time and O(n) space, including the prefix shared by all choices.
    fn new(
        problem: &OneDProblem,
        bins: &[PackedBin],
        remaining: usize,
        strategy: PlacementStrategy,
        shortest: u32,
    ) -> Self {
        let mut projection = Self {
            score: StockProjection {
                unplaced_count: 0,
                stock_count: 0,
                total_waste: 0,
                total_cost: -0.0,
            },
            shortest,
            bars: Vec::new(),
            rooms: RoomIndex::new(strategy, bins.len() + 1 + remaining),
        };
        for bin in bins {
            let stock = &problem.stock[bin.stock_index];
            projection.open(stock, bin.stock_index, bin.remaining_length(stock));
        }
        projection
    }

    fn open(&mut self, stock: &Stock1D, stock_index: usize, remaining: u32) {
        self.score.total_waste += u64::from(remaining);
        self.score.total_cost += stock.cost;
        self.score.stock_count += 1;
        let room = remaining.saturating_sub(stock.kerf);
        if room >= self.shortest {
            let index = self.bars.len();
            self.bars.push((room, stock_index));
            self.rooms.update(index, room, OrderedFloat(stock.cost), self.shortest);
        }
    }

    /// Replay the remaining cuts. Returns `None` once the projection needs
    /// more bars than `best` with no fewer missing cuts, since both only grow.
    fn finish(
        mut self,
        problem: &OneDProblem,
        usage_counts: &[usize],
        piece: &PieceInstance,
        stock_index: usize,
        remaining_pieces: &[PieceInstance],
        best: Option<&StockProjection>,
    ) -> Option<StockProjection> {
        let mut usage = usage_counts.to_vec();
        let stock = &problem.stock[stock_index];
        self.open(stock, stock_index, stock.usable_length().checked_sub(piece.length)?);
        usage[stock_index] += 1;
        for next in remaining_pieces {
            if let Some(i) = self.rooms.take(next.length, OrderedFloat(-0.0)) {
                let (room, j) = self.bars[i];
                let stock = &problem.stock[j];
                let remaining = room.checked_sub(next.length)?;
                self.score.total_waste -= u64::from(next.length) + u64::from(stock.kerf);
                let free = remaining.saturating_sub(stock.kerf);
                self.bars[i].0 = free;
                self.rooms.update(i, free, OrderedFloat(stock.cost), self.shortest);
            } else if let Some(j) = choose_new_stock_greedy(problem, next, &usage) {
                let stock = &problem.stock[j];
                self.open(stock, j, stock.usable_length().checked_sub(next.length)?);
                usage[j] += 1;
                if best.is_some_and(|best| {
                    self.score.unplaced_count >= best.unplaced_count
                        && self.score.stock_count > best.stock_count
                }) {
                    return None;
                }
            } else {
                self.score.unplaced_count += 1;
            }
        }
        Some(self.score)
    }
}

// Literal replay serves as an independent oracle for the indexed simulation.
#[cfg(test)]
fn project_new_stock_choice(
    problem: &OneDProblem,
    bins: &[PackedBin],
    usage_counts: &[usize],
    piece: &PieceInstance,
    stock_index: usize,
    remaining_pieces: &[PieceInstance],
    strategy: PlacementStrategy,
) -> Option<StockProjection> {
    let mut projected_bins = bins.to_vec();
    let mut projected_usage = usage_counts.to_vec();
    let stock = &problem.stock[stock_index];
    let mut new_bin = PackedBin::new(stock_index);
    if !new_bin.add_piece(piece.clone(), stock) {
        return None;
    }
    projected_bins.push(new_bin);
    projected_usage[stock_index] = projected_usage[stock_index].saturating_add(1);

    let mut unplaced_count = 0_usize;
    for next_piece in remaining_pieces {
        if let Some(bin_index) = choose_existing_bin(problem, &projected_bins, next_piece, strategy)
        {
            let existing_stock_index = projected_bins[bin_index].stock_index;
            let inserted = projected_bins[bin_index]
                .add_piece(next_piece.clone(), &problem.stock[existing_stock_index]);
            if !inserted {
                unplaced_count = unplaced_count.saturating_add(1);
            }
            continue;
        }

        if let Some(next_stock_index) =
            choose_new_stock_greedy(problem, next_piece, &projected_usage)
        {
            let next_stock = &problem.stock[next_stock_index];
            let mut bin = PackedBin::new(next_stock_index);
            if bin.add_piece(next_piece.clone(), next_stock) {
                projected_bins.push(bin);
                projected_usage[next_stock_index] =
                    projected_usage[next_stock_index].saturating_add(1);
            } else {
                unplaced_count = unplaced_count.saturating_add(1);
            }
        } else {
            unplaced_count = unplaced_count.saturating_add(1);
        }
    }

    let total_waste = projected_bins
        .iter()
        .map(|bin| u64::from(bin.remaining_length(&problem.stock[bin.stock_index])))
        .sum();
    let total_cost = projected_bins.iter().map(|bin| problem.stock[bin.stock_index].cost).sum();

    Some(StockProjection {
        unplaced_count,
        stock_count: projected_bins.len(),
        total_waste,
        total_cost,
    })
}

fn compare_stock_projections(
    left: &StockProjection,
    right: &StockProjection,
) -> std::cmp::Ordering {
    left.unplaced_count
        .cmp(&right.unplaced_count)
        .then_with(|| left.stock_count.cmp(&right.stock_count))
        .then_with(|| left.total_waste.cmp(&right.total_waste))
        .then_with(|| left.total_cost.total_cmp(&right.total_cost))
}

fn compare_immediate_new_stock(
    problem: &OneDProblem,
    piece: &PieceInstance,
    left_index: usize,
    right_index: usize,
) -> std::cmp::Ordering {
    let left = &problem.stock[left_index];
    let right = &problem.stock[right_index];
    let left_waste = left.usable_length().saturating_sub(piece.length);
    let right_waste = right.usable_length().saturating_sub(piece.length);

    left_waste
        .cmp(&right_waste)
        .then_with(|| left.cost.total_cmp(&right.cost))
        .then_with(|| left.length.cmp(&right.length))
        .then_with(|| left_index.cmp(&right_index))
}

fn eliminate_bins(problem: &OneDProblem, bins: &mut Vec<PackedBin>, rounds: usize) {
    for _ in 0..rounds {
        // All recipients are nonempty. A cut must fit *after* the next
        // kerf. Reject impossible donors before sorting or copying any cuts.
        let mut largest = 0u32;
        let mut second_largest = 0u32;
        let mut largest_idx = 0usize;
        let mut total_room = 0u64;
        let room: Vec<_> = bins
            .iter()
            .enumerate()
            .map(|(i, bin)| {
                let stock = &problem.stock[bin.stock_index];
                let free = bin.remaining_length(stock).saturating_sub(stock.kerf);
                total_room += u64::from(free);
                if free > largest {
                    second_largest = largest;
                    largest = free;
                    largest_idx = i;
                } else if free > second_largest {
                    second_largest = free;
                }
                free
            })
            .collect();
        if largest == 0 {
            break;
        }
        let mut donors: Vec<_> = bins
            .iter()
            .enumerate()
            .filter(|&(i, b)| {
                let cap_other = if i == largest_idx { second_largest } else { largest };
                let other_room = total_room - u64::from(room[i]);
                let donor_len: u64 = b.pieces.iter().map(|p| u64::from(p.length)).sum();
                donor_len <= other_room && b.pieces.iter().all(|p| p.length <= cap_other)
            })
            .map(|(i, b)| (b.pieces.len(), i))
            .collect();
        donors.sort_unstable();
        let Some((donor, targets)) = donors.into_iter().find_map(|(_, i)| {
            plan_reinsertion(problem, bins, &room, i, &bins[i].pieces).map(|plan| (i, plan))
        }) else {
            break;
        };
        let mut cuts = std::mem::take(&mut bins[donor].pieces);
        sort_pieces_descending(&mut cuts);
        for (cut, target) in cuts.into_iter().zip(targets) {
            let stock = &problem.stock[bins[target].stock_index];
            let inserted = bins[target].add_piece(cut, stock);
            debug_assert!(inserted, "planned reinsertion failed");
        }
        bins.retain(|b| !b.pieces.is_empty());
    }
}

// O(b * k + k log k) for b bars and k donor cuts. Try only residual
// lengths and indices. Ties keep the first recipient in the original order.
fn plan_reinsertion(
    problem: &OneDProblem,
    bins: &[PackedBin],
    room: &[u32],
    donor: usize,
    pieces: &[PieceInstance],
) -> Option<Vec<usize>> {
    let mut room = room.to_vec();
    room[donor] = 0;
    let mut ordered: Vec<_> = pieces.iter().collect();
    ordered.sort_unstable_by_key(|p| (std::cmp::Reverse(p.length), p.demand_index));
    let mut targets = Vec::with_capacity(pieces.len());
    for piece in ordered {
        let (index, &free) = room
            .iter()
            .enumerate()
            .filter(|(_, free)| **free >= piece.length)
            .min_by_key(|(_, free)| **free)?;
        room[index] =
            (free - piece.length).saturating_sub(problem.stock[bins[index].stock_index].kerf);
        targets.push(index);
    }
    Some(targets)
}

fn perturb_piece_order(pieces: &mut [PieceInstance], rng: &mut SmallRng) {
    // Input is already sorted by (descending length, demand row). The
    // old shuffle followed by that same sort permuted only identical
    // copies. Shuffle zero-sized values to preserve the seeded RNG stream.
    vec![(); pieces.len()].shuffle(rng);

    let swap_count = (pieces.len() / 4).max(1);
    for _ in 0..swap_count {
        let left = rng.random_range(0..pieces.len());
        let right = rng.random_range(0..pieces.len());
        if pieces[left].length.abs_diff(pieces[right].length) <= 5 {
            pieces.swap(left, right);
        }
    }
}

fn sort_pieces_descending(pieces: &mut [PieceInstance]) {
    pieces.sort_by(|left, right| {
        right.length.cmp(&left.length).then_with(|| left.demand_index.cmp(&right.demand_index))
    });
}

#[cfg(test)]
mod tests {
    use rand::Rng;

    use super::*;
    use crate::one_d::model::{CutDemand1D, OneDAlgorithm, OneDOptions, OneDProblem, Stock1D};

    #[test]
    fn perturbation_preserves_historical_seed_stream() {
        for size in [1, 7, 128, 1025] {
            let mut pieces: Vec<_> = (0..size)
                .map(|i| PieceInstance {
                    demand_index: i % 23,
                    name: (i % 23).to_string(),
                    length: (i % 23 % 7 + 1) as u32,
                })
                .collect();
            sort_pieces_descending(&mut pieces);
            let mut reference = pieces.clone();
            let mut a = seeded_rng(Some(size as u64));
            let mut b = a.clone();
            reference.shuffle(&mut a);
            sort_pieces_descending(&mut reference);
            for _ in 0..(size / 4).max(1) {
                let i = a.random_range(0..size);
                let j = a.random_range(0..size);
                if reference[i].length.abs_diff(reference[j].length) <= 5 {
                    reference.swap(i, j);
                }
            }
            perturb_piece_order(&mut pieces, &mut b);
            assert_eq!(pieces, reference);
            assert_eq!(a.next_u64(), b.next_u64());
        }
    }

    #[test]
    fn first_fit_matches_a_scan_after_each_room_update() {
        // Cross power-of-two boundaries, including an empty inventory.
        for capacity in 0..=33 {
            let mut rooms = vec![0; capacity];
            let mut index = RoomIndex::new(PlacementStrategy::FirstFit, capacity);
            assert_eq!(index.take(1, ()), None);

            // Lower tied leaves in opening order. The leftmost fit moves
            // even when a sibling keeps the parent's maximum unchanged.
            for free in [u32::MAX, 5, 1, 0] {
                for slot in 0..capacity {
                    rooms[slot] = free;
                    index.update(slot, free, (), 1);
                    for length in [1, 2, 5, 6, u32::MAX] {
                        let expected = rooms.iter().position(|&room| room >= length);
                        assert_eq!(
                            index.clone().take(length, ()),
                            expected,
                            "{capacity} bars, bar {slot} has {free} left, cut {length}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn single_stock_paths_keep_scan_order_and_shortages() {
        let mut p = problem();
        p.stock[0].trim = 4;
        p.demands = (1..=27)
            .map(|i| CutDemand1D {
                name: format!("d{}", i % 8),
                length: (i * 17) % 90 + 1,
                quantity: 13,
            })
            .collect();
        let mut rng = seeded_rng(Some(7));
        let mut pieces = p.expanded_pieces();
        for kerf in [0, 1, 8, 96] {
            p.stock[0].kerf = kerf;
            for available in [Some(0), Some(40), None] {
                p.stock[0].available = available;
                pieces.shuffle(&mut rng);
                for n in [1, 39, 99, 127, 128, pieces.len()] {
                    for strategy in [PlacementStrategy::FirstFit, PlacementStrategy::BestFit] {
                        let order = pieces[..n].to_vec();
                        let actual = pack_ordered(&p, order.clone(), strategy).expect("single");
                        let reference = pack_scanned(&p, order, strategy).expect("reference");
                        assert_eq!(actual, reference, "{n} cuts, kerf {kerf}, {strategy:?}");
                    }
                }
            }
        }
    }

    #[test]
    fn open_bar_waste_never_wraps_an_oversized_gap_into_a_fit() {
        assert_eq!(open_bar_waste(u32::MAX, u32::MAX, 0), Some(0));
        assert_eq!(open_bar_waste(u32::MAX, 1, u32::MAX), None);
        assert_eq!(open_bar_waste(0, u32::MAX, u32::MAX), None);
    }

    #[test]
    fn single_stock_preserves_ties_and_exact_fits_after_shortages() {
        // Trim leaves ten. Two equal bars each have room for a three and its gap.
        let mut p = order(12, Some(2), &[(6, 2), (4, 1), (3, 1), (3, 1)]);
        p.stock[0].trim = 2;
        p.stock[0].kerf = 1;
        for strategy in [PlacementStrategy::FirstFit, PlacementStrategy::BestFit] {
            let (bars, missing) = pack_ordered(&p, p.expanded_pieces(), strategy).expect("order");
            assert_eq!(bars.len(), 2);
            assert_eq!(missing.len(), 1);
            assert_eq!(missing[0].demand_index, 1);
            assert_eq!(bars[0].pieces[1].demand_index, 2);
            assert_eq!(bars[1].pieces[1].demand_index, 3);
            assert!(bars.iter().all(|bar| bar.used_length() == 10));
        }
    }

    #[test]
    fn short_scan_skips_an_oversized_cut_without_spending_inventory() {
        let p = order(6, Some(1), &[(7, 1), (6, 1)]);
        let (packed, missing) =
            pack_short_order(&p.stock[0], p.expanded_pieces(), PlacementStrategy::FirstFit)
                .expect("scan");
        assert_eq!(packed.len(), 1);
        assert_eq!(packed[0].used_length(), 6);
        assert_eq!(missing.len(), 1);
        assert_eq!(missing[0].length, 7);
    }

    #[test]
    fn short_orders_match_the_full_scan_for_every_cut_sequence() {
        let mut p = order(6, None, &[(1, 1); 6]);
        p.stock[0].trim = 1;
        // Every ordered sequence of six cuts of lengths 1..=4, with repeated labels.
        for code in 0u32..4096 {
            for (i, demand) in p.demands.iter_mut().enumerate() {
                demand.length = 1 + ((code >> (2 * i)) & 3);
            }
            let pieces = p.expanded_pieces();
            for (kerf, available) in [(0, None), (1, Some(2)), (2, Some(3))] {
                p.stock[0].kerf = kerf;
                p.stock[0].available = available;
                for strategy in [PlacementStrategy::FirstFit, PlacementStrategy::BestFit] {
                    let actual = pack_ordered(&p, pieces.clone(), strategy).expect("single");
                    let reference = pack_scanned(&p, pieces.clone(), strategy).expect("reference");
                    assert_eq!(actual, reference, "{pieces:?}, kerf {kerf}, {strategy:?}");
                }
            }
        }
    }

    fn problem() -> OneDProblem {
        OneDProblem {
            stock: vec![Stock1D {
                name: "bar".to_string(),
                length: 100,
                kerf: 0,
                trim: 0,
                cost: 1.0,
                available: None,
            }],
            demands: vec![
                CutDemand1D { name: "A".to_string(), length: 45, quantity: 2 },
                CutDemand1D { name: "B".to_string(), length: 30, quantity: 2 },
            ],
        }
    }

    #[test]
    fn best_fit_decreasing_finds_two_stock_solution() {
        let solution = solve_bfd(&problem(), &OneDOptions::default()).expect("solver should work");
        assert_eq!(solution.stock_count, 2);
        assert!(solution.unplaced.is_empty());
    }

    #[test]
    fn local_search_never_worsens_baseline() {
        let options =
            OneDOptions { algorithm: OneDAlgorithm::LocalSearch, ..OneDOptions::default() };

        let ffd = solve_ffd(&problem(), &options).expect("ffd");
        let local = solve_local_search(&problem(), &options).expect("local");
        assert!(local.stock_count <= ffd.stock_count);
    }

    /// Regression test: local search must preserve the "started from ..." note
    /// even when a multistart-loop iteration swaps in a better candidate. A
    /// prior version assigned `best_solution = solution` inside the loop,
    /// which clobbered the initial note before it could be appended.
    #[test]
    fn local_search_preserves_started_from_note_through_swaps() {
        let options = OneDOptions {
            algorithm: OneDAlgorithm::LocalSearch,
            seed: Some(7),
            ..OneDOptions::default()
        };
        let solution = solve_local_search(&problem(), &options).expect("local");
        assert!(
            solution.metrics.notes.iter().any(|note| note.starts_with("started from ")),
            "expected a `started from ...` note, got {:?}",
            solution.metrics.notes
        );
    }

    #[test]
    fn seeded_rng_uses_a_stable_default_seed() {
        let mut first = seeded_rng(None);
        let mut second = seeded_rng(None);
        assert_eq!(first.next_u64(), second.next_u64());
    }

    #[test]
    fn pack_ordered_marks_pieces_unplaced_when_inventory_is_exhausted() {
        let problem = OneDProblem {
            stock: vec![Stock1D {
                name: "limited".to_string(),
                length: 5,
                kerf: 0,
                trim: 0,
                cost: 1.0,
                available: Some(1),
            }],
            demands: vec![CutDemand1D { name: "cut".to_string(), length: 3, quantity: 2 }],
        };

        let pieces = problem.expanded_pieces();
        let (bins, unplaced) =
            pack_ordered(&problem, pieces, PlacementStrategy::FirstFit).expect("packing");

        assert_eq!(bins.len(), 1);
        assert_eq!(unplaced.len(), 1);
        assert_eq!(unplaced[0].name, "cut");
    }

    #[test]
    fn mixed_stock_projections_match_physical_replay() {
        let mut rng = seeded_rng(Some(1826));
        for round in 0..72 {
            let mut p = problem();
            p.stock = (0..4)
                .map(|i| Stock1D {
                    name: format!("stock{i}"),
                    length: rng.random_range(50..=100),
                    kerf: [0, 3, 7, 100][i],
                    trim: rng.random_range(0..=8),
                    cost: [0.0, -0.0, 1.3, 1.3][i],
                    available: (round % 3 > 0 && i <= round % 5).then(|| rng.random_range(0..=7)),
                })
                .collect();
            p.demands = (0..36)
                .map(|i| CutDemand1D {
                    name: format!("d{i}"),
                    length: rng.random_range(if round % 6 == 0 { 52..=74 } else { 1..=76 }),
                    quantity: 1,
                })
                .collect();
            let mut pieces = p.expanded_pieces();
            if round % 2 == 0 {
                sort_pieces_descending(&mut pieces);
            }
            for strategy in [PlacementStrategy::FirstFit, PlacementStrategy::BestFit] {
                let mut bins = Vec::new();
                let mut unplaced = Vec::new();
                let mut usage = vec![0; p.stock.len()];
                for (i, piece) in pieces.iter().enumerate() {
                    if let Some(idx) = choose_existing_bin(&p, &bins, piece, strategy) {
                        let stock = &p.stock[bins[idx].stock_index];
                        assert!(bins[idx].add_piece(piece.clone(), stock));
                        continue;
                    }
                    let tail = &pieces[i + 1..];
                    let min = tail.iter().map(|p| p.length).min().unwrap_or(u32::MAX);
                    let projection = Projection::new(&p, &bins, tail.len(), strategy, min);
                    let chosen = feasible_new_stock_indices(&p, piece, &usage)
                        .into_iter()
                        .map(|j| {
                            let replay = project_new_stock_choice(
                                &p, &bins, &usage, piece, j, tail, strategy,
                            )
                            .expect("eligible stock fits the first cut");
                            let indexed =
                                projection.clone().finish(&p, &usage, piece, j, tail, None);
                            assert_eq!(indexed, Some(replay));
                            (j, replay)
                        })
                        .min_by(|(a, left), (b, right)| {
                            compare_stock_projections(left, right)
                                .then_with(|| compare_immediate_new_stock(&p, piece, *a, *b))
                        });
                    if let Some((j, _)) = chosen {
                        let mut bin = PackedBin::new(j);
                        assert!(bin.add_piece(piece.clone(), &p.stock[j]));
                        bins.push(bin);
                        usage[j] += 1;
                    } else {
                        unplaced.push(piece.clone());
                    }
                }
                let actual = pack_scanned(&p, pieces.clone(), strategy).expect("indexed forecast");
                assert_eq!(actual, (bins, unplaced), "round {round} {strategy:?}");
            }
        }
    }

    #[test]
    fn choose_new_stock_prefers_lower_waste_then_cost_then_length() {
        let piece = PieceInstance { demand_index: 0, name: "piece".to_string(), length: 8 };

        let lower_waste = OneDProblem {
            stock: vec![
                Stock1D {
                    name: "wide".to_string(),
                    length: 12,
                    kerf: 0,
                    trim: 0,
                    cost: 1.0,
                    available: None,
                },
                Stock1D {
                    name: "snug".to_string(),
                    length: 9,
                    kerf: 0,
                    trim: 0,
                    cost: 2.0,
                    available: None,
                },
            ],
            demands: vec![CutDemand1D { name: "piece".to_string(), length: 8, quantity: 1 }],
        };
        assert_eq!(
            choose_new_stock(
                &lower_waste,
                &piece,
                &[0, 0],
                &[],
                &[],
                PlacementStrategy::BestFit,
                None
            ),
            Some(1)
        );

        let lower_cost = OneDProblem {
            stock: vec![
                Stock1D {
                    name: "costly".to_string(),
                    length: 10,
                    kerf: 0,
                    trim: 0,
                    cost: 2.0,
                    available: None,
                },
                Stock1D {
                    name: "cheap".to_string(),
                    length: 10,
                    kerf: 0,
                    trim: 0,
                    cost: 1.0,
                    available: None,
                },
            ],
            demands: vec![CutDemand1D { name: "piece".to_string(), length: 8, quantity: 1 }],
        };
        assert_eq!(
            choose_new_stock(
                &lower_cost,
                &piece,
                &[0, 0],
                &[],
                &[],
                PlacementStrategy::BestFit,
                None
            ),
            Some(1)
        );

        let shorter_stock = OneDProblem {
            stock: vec![
                Stock1D {
                    name: "long".to_string(),
                    length: 11,
                    kerf: 0,
                    trim: 0,
                    cost: 1.0,
                    available: None,
                },
                Stock1D {
                    name: "short".to_string(),
                    length: 10,
                    kerf: 0,
                    trim: 0,
                    cost: 1.0,
                    available: None,
                },
            ],
            demands: vec![CutDemand1D { name: "piece".to_string(), length: 8, quantity: 1 }],
        };
        assert_eq!(
            choose_new_stock(
                &shorter_stock,
                &piece,
                &[0, 0],
                &[],
                &[],
                PlacementStrategy::BestFit,
                None
            ),
            Some(1)
        );
    }

    #[test]
    fn elimination_and_reinsertion_cover_success_and_failure_paths() {
        let problem = OneDProblem {
            stock: vec![Stock1D {
                name: "bar".to_string(),
                length: 10,
                kerf: 0,
                trim: 0,
                cost: 1.0,
                available: None,
            }],
            demands: vec![CutDemand1D { name: "piece".to_string(), length: 1, quantity: 1 }],
        };

        let removable_piece =
            PieceInstance { demand_index: 0, name: "small".to_string(), length: 4 };
        let anchor_piece = PieceInstance { demand_index: 1, name: "large".to_string(), length: 6 };
        let stock = &problem.stock[0];
        let mut first = PackedBin::new(0);
        assert!(first.add_piece(anchor_piece.clone(), stock));
        let mut second = PackedBin::new(0);
        assert!(second.add_piece(removable_piece.clone(), stock));
        let mut removable_bins = vec![first, second];

        eliminate_bins(&problem, &mut removable_bins, 1);
        assert_eq!(removable_bins.len(), 1);
        assert_eq!(removable_bins[0].pieces.len(), 2);

        let mut full_first = PackedBin::new(0);
        assert!(full_first.add_piece(anchor_piece.clone(), stock));
        let mut full_second = PackedBin::new(0);
        assert!(full_second.add_piece(anchor_piece.clone(), stock));
        let mut full_bins = vec![full_first, full_second];
        eliminate_bins(&problem, &mut full_bins, 1);
        assert_eq!(full_bins.len(), 2);

        // The best-fit pass must charge a new kerf after each acceptance.
        let mut saw = problem.clone();
        saw.stock[0].kerf = 1;
        let donor = [removable_piece.clone(), removable_piece];
        assert_eq!(plan_reinsertion(&saw, &full_bins, &[9, 0], 1, &donor), Some(vec![0, 0]));
        assert!(plan_reinsertion(&saw, &full_bins, &[8, 0], 1, &donor).is_none());
    }

    #[test]
    fn best_fit_certifies_the_bound_after_three_bar_repair_fails() {
        // First fit leaves a lone 3 on a seventh bar. Reaching six needs
        // more than a local exchange: 13+3+3, 10+7+2, 7+7+4 and three pairs.
        let mut p = problem();
        p.stock[0].length = 19;
        p.demands = [13, 11, 11, 10, 10, 9, 8, 8, 7, 7, 7, 4, 3, 3, 2]
            .into_iter()
            .enumerate()
            .map(|(i, length)| CutDemand1D { name: i.to_string(), length, quantity: 1 })
            .collect();
        let opts = OneDOptions::default();
        assert_eq!(solve_ffd(&p, &opts).expect("first fit").stock_count, 7);
        for available in [None, Some(6)] {
            p.stock[0].available = available;
            let s = solve_portfolio(&p, &opts).expect("portfolio");
            assert_eq!(s.algorithm, "best_fit_decreasing");
            assert_eq!((s.stock_count, s.lower_bound, s.metrics.iterations), (6, Some(6.), 2));
            assert!(s.exact && s.unplaced.is_empty());
        }
    }

    #[test]
    fn indexed_restarts_stop_when_another_bar_cannot_help() {
        let mut p = problem();
        p.demands = vec![CutDemand1D { name: "large".into(), length: 60, quantity: 128 }];
        for strategy in [PlacementStrategy::FirstFit, PlacementStrategy::BestFit] {
            let (bars, unplaced) = pack_ordered_capped(&p, p.expanded_pieces(), strategy, Some(2))
                .expect("capped packing");
            assert_eq!((bars.len(), unplaced.len()), (2, 1));
            assert_eq!(unplaced[0].length, 60);
        }
        p.demands[0].length = 101;
        assert!(matches!(
            pack_indexed(&p.stock[0], p.expanded_pieces(), PlacementStrategy::FirstFit, None),
            Err(BinPackingError::Unsupported(_))
        ));
    }

    fn order(cap: u32, available: Option<usize>, rows: &[(u32, usize)]) -> OneDProblem {
        let mut p = problem();
        p.stock[0].length = cap;
        p.stock[0].available = available;
        p.demands = rows
            .iter()
            .map(|&(length, quantity)| CutDemand1D { name: length.to_string(), length, quantity })
            .collect();
        p
    }

    #[test]
    fn improved_restarts_restore_labels_and_need_a_complete_witness_to_certify() {
        let options = OneDOptions {
            improvement_rounds: 1,
            multistart_runs: 8,
            seed: Some(12),
            ..Default::default()
        };
        let complete = order(9, None, &[(1, 3), (2, 6), (3, 8), (5, 3), (6, 4), (7, 2), (8, 4)]);
        let s = solve_portfolio(&complete, &options).expect("successful restart");
        assert_eq!(s.algorithm, "local_search");
        assert_eq!((s.stock_count, s.lower_bound, s.exact), (14, Some(14.), true));
        assert!(s.unplaced.is_empty());
        assert!(s.layouts.iter().flat_map(|b| &b.cuts).all(|c| c.name == c.length.to_string()));

        // Count equals the length bound of eight but the six largest cuts
        // cannot take a partner. The restart only reduces the wasted length.
        let shortage = order(9, Some(8), &[(3, 3), (4, 1), (5, 2), (7, 3), (8, 3)]);
        let s = solve_portfolio(&shortage, &options).expect("partial restart");
        assert_eq!(s.algorithm, "local_search");
        assert_eq!((s.stock_count, s.total_waste, s.lower_bound, s.exact), (8, 11, None, false));
        assert!(!s.unplaced.is_empty());
    }

    #[test]
    fn indexed_restart_with_shortages_cannot_replace_a_complete_incumbent() {
        let p = order(17, Some(67), &[(1, 49), (4, 14), (7, 16), (10, 39), (14, 16), (15, 12)]);
        let opts = OneDOptions {
            algorithm: OneDAlgorithm::LocalSearch,
            improvement_rounds: 1,
            multistart_runs: 1,
            seed: Some(12),
            ..Default::default()
        };
        let mut pieces = p.expanded_pieces();
        sort_pieces_descending(&mut pieces);
        let mut rng = SmallRng::seed_from_u64(crate::parallel::iteration_seed(12, 0));
        perturb_piece_order(&mut pieces, &mut rng);
        let (_, missing) = pack_ordered(&p, pieces, PlacementStrategy::BestFit).expect("restart");
        assert!(!missing.is_empty());
        let s = solve_portfolio(&p, &opts).expect("portfolio");
        assert!(s.unplaced.is_empty());
        assert_eq!(s.stock_count, 67);
    }

    #[test]
    fn completion_can_improve_again_after_an_exchange() {
        let p = order(11, Some(84), &[(2, 58), (3, 23), (5, 23), (6, 27), (7, 22), (10, 24)]);
        let opts = OneDOptions {
            improvement_rounds: 1,
            multistart_runs: 8,
            seed: Some(12),
            ..Default::default()
        };
        let mut pieces = p.expanded_pieces();
        sort_pieces_descending(&mut pieces);
        let (mut bins, mut tail) =
            pack_ordered(&p, pieces, PlacementStrategy::FirstFit).expect("first fit");
        assert!(crate::one_d::exchange::repair(&p.stock[0], &mut bins, &mut tail, 78, 1));
        let s = solve_portfolio(&p, &opts).expect("portfolio");
        assert!(s.stock_count < bins.len() && s.unplaced.is_empty());
        assert!(s.metrics.notes.iter().any(|n| n.contains("bin_completion")));
    }

    #[test]
    fn opening_a_bar_rechecks_usable_length_after_stock_selection() {
        let mut p = problem();
        let cut = p.expanded_pieces().remove(0);
        p.stock[0].trim = 55;
        let bin = open_bin(&p, 0, &cut).expect("exact fit");
        assert_eq!(bin.remaining_length(&p.stock[0]), 0);
        p.stock[0].trim += 1;
        assert!(matches!(
            open_bin(&p, 0, &cut),
            Err(BinPackingError::Unsupported(message))
                if message.contains(&cut.name) && message.contains("45")
        ));
    }
}
