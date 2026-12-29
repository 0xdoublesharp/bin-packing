use std::{
    collections::{HashMap, HashSet},
    fmt,
    hash::{BuildHasherDefault, Hasher},
};

use crate::{BinPackingError, Result};

use super::{
    heuristics,
    model::{
        CutDemand1D, OneDOptions, OneDProblem, OneDSolution, PackedBin, PieceInstance,
        SolverMetrics1D, Stock1D,
    },
};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Pattern {
    counts: Vec<usize>,
}

struct BuildContext<'a> {
    stock: &'a Stock1D,
    demands: &'a [&'a CutDemand1D],
    lengths: &'a [u32],
    exact: bool,
    lower_bound: f64,
    generated_patterns: usize,
    enumerated_patterns: usize,
    explored_states: usize,
}

pub(super) fn solve_exact(problem: &OneDProblem, options: &OneDOptions) -> Result<OneDSolution> {
    solve_with_incumbent(problem, options, None)
}

pub(super) fn solve_with_incumbent(
    problem: &OneDProblem,
    options: &OneDOptions,
    incumbent: Option<&OneDSolution>,
) -> Result<OneDSolution> {
    solve_with_budget(problem, options, incumbent, MAX_WORK, SearchWork::default())
}

fn solve_with_budget(
    problem: &OneDProblem,
    options: &OneDOptions,
    incumbent: Option<&OneDSolution>,
    mut pricing_work: usize,
    mut search: SearchWork,
) -> Result<OneDSolution> {
    if problem.stock.len() != 1 {
        return Err(BinPackingError::Unsupported(
            "column generation currently supports exactly one stock type".to_string(),
        ));
    }

    let stock = &problem.stock[0];
    if stock.available.is_some() {
        return Err(BinPackingError::Unsupported(
            "column generation currently assumes unlimited stock availability".to_string(),
        ));
    }

    let demands = problem.demands.iter().filter(|demand| demand.quantity > 0).collect::<Vec<_>>();

    let lengths = demands.iter().map(|demand| demand.length).collect::<Vec<_>>();
    let quantities = demands.iter().map(|demand| demand.quantity).collect::<Vec<_>>();
    let weights =
        lengths.iter().map(|length| length.saturating_add(stock.kerf)).collect::<Vec<_>>();
    let capacity = stock.pattern_capacity(&problem.demands);

    if demands.is_empty() {
        return Ok(OneDSolution::from_bins(
            "column_generation",
            true,
            Some(0.0),
            std::slice::from_ref(stock),
            &[],
            &[],
            SolverMetrics1D {
                iterations: 0,
                generated_patterns: 0,
                enumerated_patterns: 0,
                explored_states: 0,
                notes: vec!["empty demand set".to_string()],
            },
        ));
    }

    // Auto already tried these certificates. An explicit column-generation
    // request should also keep a verified cover before spending search work.
    if incumbent.is_none()
        && let Some(mut cover) = super::matching::solve(problem, options, super::SolveFor::Order)
    {
        cover.algorithm = "column_generation".into();
        return Ok(cover);
    }
    let mut heuristic = match incumbent {
        Some(solution) => solution.clone(),
        None => heuristics::solve_local_search(problem, options)?,
    };
    // Explicit requests can exceed Auto's limits. Keep recursive row and
    // bar searches within the same depth envelope as the arc-flow backend.
    const MAX_DEPTH: usize = 128;
    let mut bound = lower_bound(&quantities, &weights, capacity);
    // Auto may already have certified a tighter count by shortfall. Keep
    // that proof and its constructor instead of reopening a closed gap.
    if heuristic.exact && bound < heuristic.stock_count {
        return Ok(heuristic);
    }
    // The portfolio stores an integer bar count (at most the expansion
    // limit, exact in f64). A restricted pool can also reach that bound.
    if let Some(lower) = heuristic.lower_bound {
        bound = bound.max(lower as usize);
    }
    if bound < heuristic.stock_count && demands.len() > MAX_DEPTH {
        heuristic.algorithm = "column_generation".into();
        heuristic.lower_bound = Some(bound as f64);
        heuristic.metrics.notes.push("column generation skipped above 128 demand rows".into());
        return Ok(heuristic);
    }
    let mut generated_patterns = 0;
    let mut patterns = Vec::new();
    if bound < heuristic.stock_count {
        patterns = initial_patterns(&quantities, &weights, capacity);
        let config = PricingConfig {
            quantities: &quantities,
            weights: &weights,
            capacity,
            rounds: options.column_generation_rounds,
            incumbent_bars: heuristic.stock_count,
        };
        generated_patterns = run_column_generation(
            &mut patterns,
            &config,
            &mut bound,
            &mut pricing_work,
            &mut heuristic.metrics.notes,
        );
    }

    // A witness matching a global lower bound is optimal independently of
    // the pattern budget. No enumeration or reconstruction is needed.
    if bound == heuristic.stock_count {
        heuristic.algorithm = "column_generation".into();
        heuristic.lower_bound = Some(bound as f64);
        heuristic.exact = true;
        heuristic.metrics.generated_patterns = generated_patterns;
        heuristic.metrics.notes.push("incumbent meets the integer lower bound".into());
        return Ok(heuristic);
    }

    if heuristic.stock_count > MAX_DEPTH {
        heuristic.algorithm = "column_generation".into();
        heuristic.lower_bound = Some(bound as f64);
        heuristic.metrics.generated_patterns = generated_patterns;
        heuristic.metrics.notes.push("integer search skipped above 128 bars".into());
        return Ok(heuristic);
    }

    // Every initial or priced column is in the complete enumeration. Replacing
    // the pool avoids hashing (and cloning) every enumerated count vector.
    let enumeration =
        enumerate_patterns(&weights, &quantities, capacity, options.exact_pattern_limit);
    let enumerated_all = enumeration.is_some();
    if let Some(all) = enumeration {
        patterns = all;
    }
    // Explore the most tightly filled patterns first. The largest load is
    // also a valid per-bar capacity for this pool, including a restricted one.
    patterns.sort_by_cached_key(|p| std::cmp::Reverse(load(&p.counts, &weights)));
    let pool_capacity = patterns.first().map_or(capacity, |p| load(&p.counts, &weights) as u32);
    let mut cache = HashMap::new();
    let result = exact_search(
        &quantities,
        &patterns,
        &weights,
        pool_capacity,
        // The incumbent itself is feasible. Look only for an improvement.
        heuristic.stock_count.saturating_sub(1),
        &mut cache,
        &mut search,
    );
    let explored_states = search.states;
    let Ok(Some(best_count)) = result else {
        heuristic.algorithm = "column_generation".to_string();
        heuristic.lower_bound = Some(bound as f64);
        heuristic.metrics.generated_patterns = generated_patterns;
        heuristic.metrics.enumerated_patterns = if enumerated_all { patterns.len() } else { 0 };
        heuristic.metrics.explored_states = explored_states;
        if result.is_err() {
            heuristic.exact = false;
            heuristic
                .metrics
                .notes
                .push("integer search work limit reached; retained incumbent".into());
        } else if enumerated_all {
            heuristic.exact = true;
            heuristic.lower_bound = Some(heuristic.stock_count as f64);
            heuristic
                .metrics
                .notes
                .push("complete pattern search ruled out a smaller packing".into());
        } else {
            heuristic
                .metrics
                .notes
                .push("pattern enumeration hit the configured cap; result is best-known".into());
        }
        return Ok(heuristic);
    };

    let selected_patterns = reconstruct_patterns(quantities, &patterns, &cache, best_count)?;

    let build_context = BuildContext {
        stock,
        demands: &demands,
        lengths: &lengths,
        exact: enumerated_all || best_count == bound,
        lower_bound: if enumerated_all { best_count as f64 } else { bound as f64 },
        generated_patterns,
        enumerated_patterns: if enumerated_all { patterns.len() } else { 0 },
        explored_states,
    };
    let solution = build_solution_from_patterns(&build_context, &selected_patterns);

    Ok(solution)
}

struct PricingConfig<'a> {
    quantities: &'a [usize],
    weights: &'a [u32],
    capacity: u32,
    rounds: usize,
    incumbent_bars: usize,
}

fn run_column_generation(
    patterns: &mut Vec<Pattern>,
    config: &PricingConfig<'_>,
    bound: &mut usize,
    pricing_work: &mut usize,
    notes: &mut Vec<String>,
) -> usize {
    let mut generated_patterns = 0;
    let mut seen = patterns.iter().cloned().collect::<HashSet<_>>();
    let mut memo = PriceMemo::default();
    for _ in 0..config.rounds {
        let Ok(dual) = solve_dual_lp(patterns, config.quantities) else {
            break;
        };
        // Underpricing a bar could certify a false lower bound. Discard
        // the entire interrupted round, including its proposed prices.
        let Some(priced) = best_pricing_pattern(
            config.weights,
            config.quantities,
            &dual,
            config.capacity,
            &mut memo,
            pricing_work,
        ) else {
            notes.push("pricing work limit reached".into());
            break;
        };
        *bound = (*bound).max(priced.bound);
        if *bound == config.incumbent_bars || !priced.extend_pool(patterns, &mut seen) {
            break;
        }
        generated_patterns += 1;
    }
    generated_patterns
}

fn reconstruct_patterns<'a>(
    mut remaining: Vec<usize>,
    patterns: &'a [Pattern],
    cache: &HashMap<Vec<usize>, SearchEntry>,
    expected_count: usize,
) -> Result<Vec<&'a Pattern>> {
    let mut selected_patterns = Vec::with_capacity(expected_count);
    while remaining.iter().any(|count| *count > 0) {
        let choice = cache.get(&remaining).and_then(|entry| entry.choice).ok_or_else(|| {
            BinPackingError::Unsupported(
                "pattern-search reconstruction failed to recover the incumbent".to_string(),
            )
        })?;
        let pattern = &patterns[choice];
        subtract_pattern(&mut remaining, pattern).ok_or_else(|| {
            BinPackingError::Unsupported(
                "pattern-search reconstruction produced an infeasible subtraction".to_string(),
            )
        })?;
        selected_patterns.push(pattern);
    }
    Ok(selected_patterns)
}

fn build_solution_from_patterns(context: &BuildContext<'_>, patterns: &[&Pattern]) -> OneDSolution {
    let mut bins = patterns
        .iter()
        .map(|pattern| {
            let mut bin = PackedBin::new(0);
            for (index, count) in pattern.counts.iter().enumerate() {
                for _ in 0..*count {
                    let inserted = bin.add_piece(
                        PieceInstance {
                            demand_index: index,
                            name: context.demands[index].name.clone(),
                            length: context.lengths[index],
                        },
                        context.stock,
                    );
                    debug_assert!(inserted, "generated pattern exceeded stock capacity");
                }
            }
            bin
        })
        .collect::<Vec<_>>();

    bins.sort_by_key(|bin| std::cmp::Reverse(bin.used_length()));

    OneDSolution::from_bins(
        "column_generation",
        context.exact,
        Some(context.lower_bound),
        std::slice::from_ref(context.stock),
        &bins,
        &[],
        SolverMetrics1D {
            iterations: context.generated_patterns + 1,
            generated_patterns: context.generated_patterns,
            enumerated_patterns: context.enumerated_patterns,
            explored_states: context.explored_states,
            notes: vec![
                "column generation uses only certified lower bounds".to_string(),
                if context.exact {
                    "pattern search established the minimum bar count".to_string()
                } else {
                    "pattern enumeration hit the configured cap; result is best-known".to_string()
                },
            ],
        },
    )
}

fn initial_patterns(quantities: &[usize], weights: &[u32], capacity: u32) -> Vec<Pattern> {
    quantities
        .iter()
        .enumerate()
        .filter_map(|(index, quantity)| {
            let max_count = usize::try_from(capacity / weights[index]).ok()?.min(*quantity);
            (max_count > 0).then(|| {
                let mut counts = vec![0; quantities.len()];
                counts[index] = max_count;
                Pattern { counts }
            })
        })
        .collect()
}

// The LP suggests item prices. The proof uses only integers: even if the
// simplex output is inaccurate, no bar can earn more than the knapsack optimum.
// A unit price is at most 2^32 and the validated total quantity is < 2^32.
const PRICE_SCALE: u64 = 1 << 32;

// Numeric capacities do not bound the number of reachable subset sums.
// Bound both memo storage and iterations, including repeated cache hits.
const MAX_MEMO_STATES: usize = 1 << 17;
const MAX_WORK: usize = 1 << 23;

/// Best price and first count for each `(row, remaining capacity)`.
/// Pricing does millions of lookups on these two small integers, where the
/// default keyed hash costs more than the recurrence itself.
type PriceMemo = HashMap<u64, (u64, usize), BuildHasherDefault<MixHasher>>;

fn price_key(row: usize, capacity: u32) -> u64 {
    (row as u64) << 32 | u64::from(capacity)
}

/// One multiply, folding the well-mixed high half into the bucket bits.
#[derive(Default)]
struct MixHasher(u64);

impl Hasher for MixHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.write_u64(self.0 ^ u64::from(byte));
        }
    }
    fn write_u64(&mut self, value: u64) {
        let mixed = (value ^ (value >> 32)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        self.0 = mixed ^ (mixed >> 32);
    }
}

fn best_pricing_pattern(
    weights: &[u32],
    quantities: &[usize],
    dual_values: &[f64],
    capacity: u32,
    cache: &mut PriceMemo,
    work: &mut usize,
) -> Option<PricingResult> {
    let prices: Vec<_> = dual_values
        .iter()
        .map(|price| (price.clamp(0.0, 1.0) * PRICE_SCALE as f64) as u64)
        .collect();
    cache.clear();
    let value = price_recursively(0, capacity, weights, quantities, &prices, cache, work)?;
    let total: u64 = prices.iter().zip(quantities).map(|(&p, &q)| p * q as u64).sum();
    let bound = total.div_ceil(value.max(1)) as usize;
    let mut remaining = capacity;
    let mut counts = Vec::with_capacity(weights.len());
    for (index, &weight) in weights.iter().enumerate() {
        let count = cache[&price_key(index, remaining)].1;
        counts.push(count);
        remaining -= weight.saturating_mul(count as u32);
    }
    Some(PricingResult { value, bound, pattern: Pattern { counts } })
}

// Each (row, capacity) caches only the optimum and first decision. This takes
// O(states) storage and reconstructs one winning vector in O(demand types).
fn price_recursively(
    index: usize,
    remaining_capacity: u32,
    weights: &[u32],
    quantities: &[usize],
    prices: &[u64],
    cache: &mut PriceMemo,
    work: &mut usize,
) -> Option<u64> {
    if index == weights.len() {
        return Some(0);
    }
    let key = price_key(index, remaining_capacity);
    if let Some(&(value, _)) = cache.get(&key) {
        return Some(value);
    }
    let mut best = (0, 0);
    let limit = ((remaining_capacity / weights[index]) as usize).min(quantities[index]);
    *work = work.checked_sub(limit + 1)?;
    for count in 0..=limit {
        let residual = remaining_capacity - weights[index].saturating_mul(count as u32);
        let value = prices[index] * count as u64
            + price_recursively(index + 1, residual, weights, quantities, prices, cache, work)?;
        if value > best.0 {
            best = (value, count);
        }
    }
    if cache.len() >= MAX_MEMO_STATES {
        return None;
    }
    cache.insert(key, best);
    Some(best.0)
}

fn enumerate_patterns(
    weights: &[u32],
    quantities: &[usize],
    capacity: u32,
    pattern_limit: usize,
) -> Option<Vec<Pattern>> {
    let mut patterns = Vec::new();
    let mut current = vec![0; quantities.len()];
    enumerate_patterns_recursively(
        0,
        capacity,
        weights,
        quantities,
        &mut current,
        &mut patterns,
        pattern_limit,
    )
    .then_some(patterns)
}

fn enumerate_patterns_recursively(
    index: usize,
    remaining_capacity: u32,
    weights: &[u32],
    quantities: &[usize],
    current: &mut [usize],
    patterns: &mut Vec<Pattern>,
    pattern_limit: usize,
) -> bool {
    if index == weights.len() {
        if current.iter().any(|count| *count > 0) {
            if patterns.len() == pattern_limit {
                return false;
            }
            patterns.push(Pattern { counts: current.to_vec() });
        }
        return true;
    }

    let max_count =
        usize::try_from(remaining_capacity / weights[index]).unwrap_or(0).min(quantities[index]);

    for count in 0..=max_count {
        current[index] = count;
        let residual_capacity =
            remaining_capacity.saturating_sub(weights[index].saturating_mul(count as u32));
        if !enumerate_patterns_recursively(
            index + 1,
            residual_capacity,
            weights,
            quantities,
            current,
            patterns,
            pattern_limit,
        ) {
            return false;
        }
    }

    current[index] = 0;
    true
}

#[derive(Debug, Clone)]
struct PricingResult {
    value: u64,
    bound: usize,
    pattern: Pattern,
}

impl PricingResult {
    // Numerical noise in the dual LP must never let the same column enter twice.
    fn extend_pool(self, patterns: &mut Vec<Pattern>, seen: &mut HashSet<Pattern>) -> bool {
        if self.value <= PRICE_SCALE || !seen.insert(self.pattern.clone()) {
            return false;
        }
        patterns.push(self.pattern);
        true
    }
}

fn solve_dual_lp(patterns: &[Pattern], quantities: &[usize]) -> Result<Vec<f64>> {
    let variable_count = quantities.len();
    let constraint_count = patterns.len();
    let width = variable_count + constraint_count + 1;
    let height = constraint_count + 1;

    let mut tableau = vec![vec![0.0; width]; height];
    let mut basis = vec![0_usize; constraint_count];

    for (row, pattern) in patterns.iter().enumerate() {
        for (column, coefficient) in pattern.counts.iter().enumerate() {
            tableau[row][column] = *coefficient as f64;
        }
        tableau[row][variable_count + row] = 1.0;
        tableau[row][width - 1] = 1.0;
        basis[row] = variable_count + row;
    }

    for (column, quantity) in quantities.iter().enumerate() {
        tableau[height - 1][column] = -(*quantity as f64);
    }

    solve_dual_tableau(&mut tableau, &mut basis, variable_count, 10_000, 96)
}

// `solve_dual_lp` initializes every entry from finite values and `pivot`
// rejects any non-finite entry before returning `Ok(())`, so tableau entries
// remain finite across iterations.
fn solve_dual_tableau(
    tableau: &mut [Vec<f64>],
    basis: &mut [usize],
    variable_count: usize,
    max_pivots: usize,
    bland_after: usize,
) -> Result<Vec<f64>> {
    let constraint_count = basis.len();
    let height = tableau.len();
    let width = tableau[0].len();
    const EPS: f64 = 1e-9;

    for pivot_step in 0..max_pivots {
        // Use Dantzig's rule initially, switching to Bland's rule after `bland_after` pivots.
        let entering = if pivot_step < bland_after {
            (0..(width - 1)).filter(|column| tableau[height - 1][*column] < -EPS).min_by(
                |left, right| tableau[height - 1][*left].total_cmp(&tableau[height - 1][*right]),
            )
        } else {
            (0..(width - 1)).find(|column| tableau[height - 1][*column] < -EPS)
        };

        let Some(entering) = entering else {
            let mut values = vec![0.0; variable_count];
            for (row, basis_variable) in basis.iter().enumerate() {
                if *basis_variable < variable_count {
                    values[*basis_variable] = tableau[row][width - 1];
                }
            }

            return Ok(values);
        };

        let mut leaving: Option<(usize, f64)> = None;
        for (row, current_row) in tableau.iter().enumerate().take(constraint_count) {
            let coefficient = current_row[entering];
            if coefficient <= EPS {
                continue;
            }
            let ratio = current_row[width - 1] / coefficient;
            if !ratio.is_finite() {
                return Err(BinPackingError::Unsupported(
                    "dual simplex encountered non-finite pivot ratio".to_string(),
                ));
            }
            let better = match leaving {
                None => true,
                Some((best_row, best_ratio)) => {
                    ratio < best_ratio - 1e-12
                        || ((ratio - best_ratio).abs() <= 1e-12 && basis[row] < basis[best_row])
                }
            };
            if better {
                leaving = Some((row, ratio));
            }
        }
        let Some((leaving, _)) = leaving else {
            return Err(BinPackingError::Unsupported("dual simplex became unbounded".to_string()));
        };

        pivot(tableau, leaving, entering)?;
        basis[leaving] = entering;
    }

    Err(BinPackingError::Unsupported("dual simplex exceeded the pivot iteration limit".to_string()))
}

fn pivot(tableau: &mut [Vec<f64>], pivot_row: usize, pivot_column: usize) -> Result<()> {
    let width = tableau[0].len();
    let pivot_value = tableau[pivot_row][pivot_column];
    if !pivot_value.is_finite() || pivot_value.abs() <= 1e-12 {
        return Err(BinPackingError::Unsupported(
            "dual simplex encountered invalid pivot".to_string(),
        ));
    }

    for value in &mut tableau[pivot_row] {
        *value /= pivot_value;
        if !value.is_finite() {
            return Err(BinPackingError::Unsupported(
                "dual simplex produced non-finite tableau entry".to_string(),
            ));
        }
    }

    let pivot_snapshot = tableau[pivot_row].clone();
    for (row, current_row) in tableau.iter_mut().enumerate() {
        if row == pivot_row {
            continue;
        }

        let factor = current_row[pivot_column];
        if !factor.is_finite() {
            return Err(BinPackingError::Unsupported(
                "dual simplex encountered non-finite pivot factor".to_string(),
            ));
        }
        if factor.abs() <= 1e-12 {
            continue;
        }

        for (column, value) in current_row.iter_mut().enumerate().take(width) {
            *value -= factor * pivot_snapshot[column];
            if !value.is_finite() {
                return Err(BinPackingError::Unsupported(
                    "dual simplex produced non-finite tableau entry".to_string(),
                ));
            }
        }
    }
    Ok(())
}

#[derive(Debug, Clone)]
struct SearchEntry {
    // With a choice this is the optimum. Otherwise it is a proven lower
    // bound only, and a looser budget must be allowed to revisit this state.
    bound: usize,
    choice: Option<usize>,
}

#[derive(Default)]
struct SearchWork {
    states: usize,
    pattern_checks: usize,
}

#[derive(Debug)]
struct Exhausted;

fn exact_search(
    remaining: &[usize],
    patterns: &[Pattern],
    weights: &[u32],
    capacity: u32,
    incumbent: usize,
    cache: &mut HashMap<Vec<usize>, SearchEntry>,
    work: &mut SearchWork,
) -> std::result::Result<Option<usize>, Exhausted> {
    if remaining.iter().all(|count| *count == 0) {
        return Ok(Some(0));
    }
    if let Some(entry) = cache.get(remaining) {
        if entry.bound > incumbent {
            return Ok(None);
        }
        if entry.choice.is_some() {
            return Ok(Some(entry.bound));
        }
    }

    // Keep wide, explicitly requested problems within 2^21 count entries.
    if work.states >= MAX_MEMO_STATES.min((1 << 21) / remaining.len()) {
        return Err(Exhausted);
    }
    work.states += 1;
    let bound = lower_bound(remaining, weights, capacity);
    if bound > incumbent {
        cache.insert(remaining.to_vec(), SearchEntry { bound, choice: None });
        return Ok(None);
    }

    let anchor = remaining
        .iter()
        .enumerate()
        .filter(|(_, count)| **count > 0)
        .max_by_key(|(index, _)| weights[*index])
        .map(|(index, _)| index)
        .unwrap_or(0);
    let mut best_cost = incumbent;
    let mut best_choice = None;
    let mut next = remaining.to_vec();
    for (index, pattern) in patterns.iter().enumerate() {
        if work.pattern_checks == MAX_WORK {
            return Err(Exhausted);
        }
        work.pattern_checks += 1;
        if pattern.counts[anchor] == 0 || !pattern_fits(remaining, pattern) {
            continue;
        }
        for ((slot, &left), &used) in next.iter_mut().zip(remaining).zip(&pattern.counts) {
            *slot = left - used;
        }
        // After a witness, only a strict improvement is useful.
        let budget = best_cost.saturating_sub(1 + usize::from(best_choice.is_some()));
        if let Some(residual) =
            exact_search(&next, patterns, weights, capacity, budget, cache, work)?
        {
            best_cost = residual + 1;
            best_choice = Some(index);
            if best_cost == bound {
                break;
            }
        }
    }
    let result = best_choice.map(|_| best_cost);
    cache.insert(
        remaining.to_vec(),
        SearchEntry {
            bound: result.unwrap_or_else(|| incumbent.saturating_add(1)),
            choice: best_choice,
        },
    );
    Ok(result)
}

fn load(remaining: &[usize], weights: &[u32]) -> u64 {
    remaining.iter().zip(weights).map(|(&q, &w)| q as u64 * u64::from(w)).sum()
}

fn lower_bound(remaining: &[usize], weights: &[u32], capacity: u32) -> usize {
    // Charging one extra kerf per bar and per piece is exactly equivalent to
    // charging gaps between pieces. Also bound each row by its copies per bar.
    let volume = load(remaining, weights).div_ceil(u64::from(capacity)) as usize;
    remaining
        .iter()
        .zip(weights)
        .fold(volume, |bound, (&q, &w)| bound.max(q.div_ceil((capacity / w) as usize)))
}

fn pattern_fits(remaining: &[usize], pattern: &Pattern) -> bool {
    remaining
        .iter()
        .zip(&pattern.counts)
        .all(|(remaining, pattern_count)| *remaining >= *pattern_count)
}

fn subtract_pattern(remaining: &mut [usize], pattern: &Pattern) -> Option<()> {
    if !pattern_fits(remaining, pattern) {
        return None;
    }

    for (remaining, count) in remaining.iter_mut().zip(&pattern.counts) {
        *remaining = remaining.saturating_sub(*count);
    }

    Some(())
}

impl fmt::Display for Pattern {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("[")?;
        for (index, count) in self.counts.iter().enumerate() {
            if index > 0 {
                formatter.write_str(", ")?;
            }
            write!(formatter, "{count}")?;
        }
        formatter.write_str("]")
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use crate::{
        BinPackingError,
        one_d::{CutDemand1D, OneDOptions, OneDProblem, Stock1D},
    };

    use super::{
        Pattern, PriceMemo, SearchEntry, best_pricing_pattern, enumerate_patterns, exact_search,
        initial_patterns, pattern_fits, solve_dual_lp, solve_exact, subtract_pattern,
    };

    // Independent assignment oracle. Charge only the gaps inside each bar
    // and try every partition into up to six bars, without pattern pricing.
    fn fits(cuts: &[u32], kerf: u32, bars: &[u32]) -> bool {
        let Some((&cut, rest)) = cuts.split_first() else { return true };
        for (index, &used) in bars.iter().enumerate() {
            let next = used + cut + if used == 0 { 0 } else { kerf };
            if next <= 5 {
                let mut child = bars.to_vec();
                child[index] = next;
                if fits(rest, kerf, &child) {
                    return true;
                }
            }
            if used == 0 {
                break;
            }
        }
        false
    }

    #[test]
    fn pattern_search_and_integer_prices_agree_with_tiny_assignment_oracle() {
        for kerf in [0, 1, 3] {
            let stock = Stock1D {
                name: "bar".into(),
                length: 7,
                kerf,
                trim: 2,
                cost: 1.0,
                available: None,
            };
            for a in 1..=5 {
                for b in a..=5 {
                    for c in b..=5 {
                        let demands = [a, b, c].map(|length| CutDemand1D {
                            name: String::new(),
                            length,
                            quantity: 1,
                        });
                        let capacity = stock.pattern_capacity(&demands);
                        for mask in 0usize..8 {
                            let quantities = [1 + (mask & 1), 1 + (mask >> 1 & 1), 1 + (mask >> 2)];
                            let cuts = [a, b, c]
                                .into_iter()
                                .zip(quantities)
                                .flat_map(|(length, q)| std::iter::repeat_n(length, q))
                                .collect::<Vec<_>>();
                            let optimum = (1..=cuts.len())
                                .find(|&n| fits(&cuts, kerf, &vec![0; n]))
                                .expect("one bar per cut suffices");
                            let weights = [a + kerf, b + kerf, c + kerf];
                            let patterns = enumerate_patterns(&weights, &quantities, capacity, 100)
                                .expect("at most 26 patterns");
                            let mut cache = HashMap::new();
                            let mut states = super::SearchWork::default();
                            for budget in [optimum - 1, cuts.len(), optimum] {
                                let result = exact_search(
                                    &quantities,
                                    &patterns,
                                    &weights,
                                    capacity,
                                    budget,
                                    &mut cache,
                                    &mut states,
                                )
                                .expect("tiny search");
                                assert_eq!(
                                    result,
                                    (budget >= optimum).then_some(optimum),
                                    "cuts={cuts:?}, kerf={kerf}, budget={budget}"
                                );
                            }
                            let prices = [0.5000001, 0.49999999, 1.0];
                            let priced = best_pricing_pattern(
                                &weights,
                                &quantities,
                                &prices,
                                capacity,
                                &mut PriceMemo::default(),
                                &mut 1000,
                            )
                            .expect("tiny pricing");
                            assert!(priced.bound <= optimum);
                            let score = |pattern: &Pattern| {
                                pattern
                                    .counts
                                    .iter()
                                    .zip(prices)
                                    .map(|(&count, price)| {
                                        count as u64 * (price * super::PRICE_SCALE as f64) as u64
                                    })
                                    .sum::<u64>()
                            };
                            assert_eq!(Some(priced.value), patterns.iter().map(score).max());
                            assert_eq!(score(&priced.pattern), priced.value);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn unreachable_bar_tail_certifies_first_fit_without_restarts_or_pricing() {
        let p = OneDProblem {
            stock: vec![Stock1D {
                name: "bar".into(),
                length: 12,
                kerf: 1,
                trim: 2,
                cost: 1.0,
                available: None,
            }],
            demands: vec![
                CutDemand1D { name: "a".into(), length: 3, quantity: 4 },
                CutDemand1D { name: "b".into(), length: 5, quantity: 1 },
            ],
        };
        // Adjusted load 22 appears to fit two bars, but each load is even.
        assert_eq!(super::lower_bound(&[4, 1], &[4, 6], 11), 2);
        assert_eq!(p.stock[0].pattern_capacity(&p.demands), 10);
        let solution = solve_exact(
            &p,
            &OneDOptions {
                multistart_runs: 16,
                column_generation_rounds: 0,
                exact_pattern_limit: 0,
                ..OneDOptions::default()
            },
        )
        .expect("first fit reaches the rounded bound");
        assert!(solution.exact && solution.unplaced.is_empty());
        assert_eq!(solution.stock_count, 3);
        assert_eq!(solution.lower_bound, Some(3.0));
        assert_eq!(solution.metrics.iterations, 1);
        assert_eq!(solution.metrics.explored_states, 0);
    }

    #[test]
    fn exact_solver_proves_three_bar_optimum() {
        let problem = OneDProblem {
            stock: vec![Stock1D {
                name: "stock".to_string(),
                length: 120,
                kerf: 0,
                trim: 0,
                cost: 1.0,
                available: None,
            }],
            demands: vec![
                CutDemand1D { name: "A".to_string(), length: 70, quantity: 2 },
                CutDemand1D { name: "B".to_string(), length: 50, quantity: 2 },
                CutDemand1D { name: "C".to_string(), length: 20, quantity: 2 },
            ],
        };

        let solution = solve_exact(&problem, &OneDOptions::default()).expect("exact solution");
        assert_eq!(solution.stock_count, 3);
        assert!(solution.exact);
        assert!(solution.lower_bound.expect("lower bound") >= 2.0);
    }

    #[test]
    fn exact_solver_handles_two_type_optimum_without_hanging() {
        let problem = OneDProblem {
            stock: vec![Stock1D {
                name: "stock".to_string(),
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
        };

        let solution = solve_exact(&problem, &OneDOptions::default()).expect("exact solution");
        assert_eq!(solution.stock_count, 2);
        assert!(solution.exact);
    }

    #[test]
    fn exact_solver_rejects_unsupported_stock_configurations() {
        let multiple_stock_types = OneDProblem {
            stock: vec![
                Stock1D {
                    name: "A".to_string(),
                    length: 10,
                    kerf: 0,
                    trim: 0,
                    cost: 1.0,
                    available: None,
                },
                Stock1D {
                    name: "B".to_string(),
                    length: 12,
                    kerf: 0,
                    trim: 0,
                    cost: 1.0,
                    available: None,
                },
            ],
            demands: vec![CutDemand1D { name: "cut".to_string(), length: 5, quantity: 1 }],
        };
        assert!(matches!(
            solve_exact(&multiple_stock_types, &OneDOptions::default()),
            Err(BinPackingError::Unsupported(message))
                if message == "column generation currently supports exactly one stock type"
        ));

        let limited_stock = OneDProblem {
            stock: vec![Stock1D {
                name: "A".to_string(),
                length: 10,
                kerf: 0,
                trim: 0,
                cost: 1.0,
                available: Some(1),
            }],
            demands: vec![CutDemand1D { name: "cut".to_string(), length: 5, quantity: 1 }],
        };
        assert!(matches!(
            solve_exact(&limited_stock, &OneDOptions::default()),
            Err(BinPackingError::Unsupported(message))
                if message == "column generation currently assumes unlimited stock availability"
        ));
    }

    #[test]
    fn exact_solver_handles_empty_demands_without_running_search() {
        let problem = OneDProblem {
            stock: vec![Stock1D {
                name: "stock".to_string(),
                length: 10,
                kerf: 0,
                trim: 0,
                cost: 1.0,
                available: None,
            }],
            demands: Vec::new(),
        };

        let solution = solve_exact(&problem, &OneDOptions::default()).expect("empty solve");
        assert_eq!(solution.algorithm, "column_generation");
        assert!(solution.exact);
        assert_eq!(solution.lower_bound, Some(0.0));
        assert_eq!(solution.stock_count, 0);
    }

    #[test]
    fn pattern_helpers_cover_limits_dual_errors_and_display() {
        let initial = initial_patterns(&[3, 2], &[4, 3], 10);
        assert_eq!(initial.len(), 2);
        assert_eq!(initial[0].counts, vec![2, 0]);
        assert_eq!(initial[1].counts, vec![0, 2]);

        assert!(enumerate_patterns(&[3, 4], &[2, 2], 8, 0).is_none());
        assert!(enumerate_patterns(&[5], &[1], 5, 0).is_none());
        assert!(enumerate_patterns(&[5], &[2], 10, 1).is_none());
        assert_eq!(enumerate_patterns(&[5], &[2], 10, 2).expect("exact cap").len(), 2);

        let dual_error =
            solve_dual_lp(&[Pattern { counts: vec![0] }], &[1]).expect_err("unbounded");
        assert!(matches!(
            dual_error,
            BinPackingError::Unsupported(message) if message == "dual simplex became unbounded"
        ));

        let mut remaining = vec![1, 0];
        let infeasible = Pattern { counts: vec![2, 0] };
        assert!(pattern_fits(&remaining, &Pattern { counts: vec![1, 0] }));
        assert!(!pattern_fits(&remaining, &infeasible));
        assert!(subtract_pattern(&mut remaining, &infeasible).is_none());
        assert_eq!(format!("{}", Pattern { counts: vec![1, 2, 3] }), "[1, 2, 3]");
    }

    #[test]
    fn pricing_rejects_duplicate_columns_even_if_the_price_is_overstated() {
        let column = super::PricingResult {
            pattern: Pattern { counts: vec![1, 1] },
            value: super::PRICE_SCALE + 1,
            bound: 1,
        };
        let mut seen = std::collections::HashSet::new();
        let mut patterns = Vec::new();
        assert!(column.clone().extend_pool(&mut patterns, &mut seen));
        assert!(!column.clone().extend_pool(&mut patterns, &mut seen));
        assert_eq!(patterns, [column.pattern]);
    }

    #[test]
    fn price_hash_folds_all_bytes_and_preserves_partial_writes() {
        use std::hash::Hasher;
        let mut joined = super::MixHasher::default();
        joined.write(&[7, 8, 9]);
        let mut pieces = super::MixHasher::default();
        pieces.write(&[7]);
        pieces.write(&[8, 9]);
        assert_eq!(pieces.finish(), joined.finish());
        let mut changed = super::MixHasher::default();
        changed.write(&[6, 8, 9]);
        assert_ne!(pieces.finish(), changed.finish());
    }

    #[test]
    fn pricing_cache_is_independent_of_prefix_counts() {
        let priced = best_pricing_pattern(
            &[1, 1, 1],
            &[1, 1, 1],
            &[0.1, 0.0, 0.0],
            1,
            &mut PriceMemo::default(),
            &mut 1000,
        )
        .expect("tiny pricing");

        assert_eq!(priced.pattern.counts, vec![1, 0, 0]);
        assert_eq!(priced.value, (0.1 * super::PRICE_SCALE as f64) as u64);
        assert_eq!(priced.bound, 1);
    }

    #[test]
    fn unconverged_column_generation_uses_volume_lower_bound() {
        let problem = OneDProblem {
            stock: vec![Stock1D {
                name: "stock".to_string(),
                length: 5,
                kerf: 0,
                trim: 0,
                cost: 1.0,
                available: None,
            }],
            demands: vec![
                CutDemand1D { name: "A".to_string(), length: 2, quantity: 1 },
                CutDemand1D { name: "B".to_string(), length: 3, quantity: 1 },
            ],
        };

        let solution = solve_exact(
            &problem,
            &OneDOptions {
                column_generation_rounds: 1,
                exact_pattern_limit: 0,
                ..OneDOptions::default()
            },
        )
        .expect("column generation solution");

        assert_eq!(solution.stock_count, 1);
        assert_eq!(solution.lower_bound, Some(1.0));
    }

    #[test]
    fn matching_bound_certifies_optimality_even_with_a_zero_pattern_budget() {
        let problem = OneDProblem {
            stock: vec![Stock1D {
                name: "stock".to_string(),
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
        };

        let solution = solve_exact(
            &problem,
            &OneDOptions { exact_pattern_limit: 0, ..OneDOptions::default() },
        )
        .expect("capped exact solve");

        assert_eq!(solution.stock_count, 2);
        assert!(solution.exact);
        assert_eq!(solution.algorithm, "column_generation");
        assert_eq!(solution.metrics.enumerated_patterns, 0);
        let auto = crate::one_d::solve_1d(
            problem,
            OneDOptions { exact_pattern_limit: 0, ..OneDOptions::default() },
        )
        .expect("auto retains proof");
        assert!(auto.exact);
        assert_eq!(auto.lower_bound, Some(2.0));
    }

    #[test]
    fn caps_without_a_matching_bound_keep_the_incumbent_unproven() {
        let mut p = OneDProblem {
            stock: vec![Stock1D {
                name: "bar".into(),
                length: 10,
                kerf: 0,
                trim: 0,
                cost: 1.0,
                available: None,
            }],
            demands: vec![
                CutDemand1D { name: "a".into(), length: 6, quantity: 3 },
                CutDemand1D { name: "b".into(), length: 7, quantity: 3 },
            ],
        };
        let options = OneDOptions {
            column_generation_rounds: 0,
            exact_pattern_limit: 0,
            multistart_runs: 1,
            improvement_rounds: 0,
            ..OneDOptions::default()
        };
        let solution = solve_exact(&p, &options).expect("capped");
        assert!(!solution.exact);
        assert_eq!(solution.stock_count, 6);
        assert_eq!(solution.lower_bound, Some(4.0));
        let auto =
            crate::one_d::solve_1d(p.clone(), options.clone()).expect("retained lower bound");
        assert_eq!(auto.lower_bound, Some(4.0));
        assert!(!auto.exact);
        let full = solve_exact(&p, &OneDOptions { exact_pattern_limit: 2, ..options.clone() })
            .expect("two patterns");
        assert!(full.exact);
        assert_eq!(full.lower_bound, Some(6.0));
        p.demands[0].quantity = 126;
        let solution = solve_exact(&p, &options).expect("deep bar search");
        assert!(!solution.exact);
        assert_eq!(solution.stock_count, 129);
        assert!(solution.metrics.notes.iter().any(|m| m.contains("128 bars")));
        p.demands = (0..129)
            .map(|i| CutDemand1D { name: format!("d{i}"), length: 6, quantity: 1 })
            .collect();
        // Even across 129 source rows, only one six fits in each ten.
        let uniform = solve_exact(&p, &options).expect("lattice bound");
        assert!(uniform.exact);
        assert_eq!(uniform.lower_bound, Some(129.0));
        // Break the common divisor to exercise the depth fallback.
        p.demands[0].length = 7;
        let solution = solve_exact(&p, &options).expect("deep row search");
        assert!(!solution.exact);
        assert_eq!(solution.stock_count, 129);
        assert!(solution.metrics.notes.iter().any(|m| m.contains("128 demand rows")));
        p.demands[0].length = 6;
        p.stock[0].length = 6;
        assert!(solve_exact(&p, &options).expect("direct certificate").exact);
    }

    #[test]
    fn exact_search_uses_cached_results_and_prunes_impossible_incumbents() {
        let patterns = vec![Pattern { counts: vec![1] }];
        let mut cache = HashMap::from([(vec![1], SearchEntry { bound: 1, choice: Some(0) })]);
        let mut explored_states = super::SearchWork::default();

        let cached = exact_search(&[1], &patterns, &[5], 5, 3, &mut cache, &mut explored_states)
            .expect("tiny search");
        assert_eq!(cached, Some(1));
        assert_eq!(explored_states.states, 0);

        let mut pruned_cache = HashMap::new();
        let mut pruned_states = super::SearchWork::default();
        let pruned =
            exact_search(&[2], &patterns, &[5], 5, 1, &mut pruned_cache, &mut pruned_states)
                .expect("tiny search");
        assert_eq!(pruned, None);
        assert_eq!(pruned_states.states, 1);
        assert_eq!(pruned_cache[&vec![2]].bound, 2);
        assert_eq!(
            exact_search(&[2], &patterns, &[5], 5, 2, &mut pruned_cache, &mut pruned_states)
                .expect("tiny search"),
            Some(2)
        );
        assert_eq!(
            exact_search(&[2], &patterns, &[5], 5, 1, &mut pruned_cache, &mut pruned_states)
                .expect("tiny search"),
            None
        );
    }

    #[test]
    fn column_generation_keeps_a_certified_balanced_cover() {
        let problem = OneDProblem {
            stock: vec![Stock1D {
                name: "bar".into(),
                length: 100,
                kerf: 0,
                trim: 0,
                cost: 1.,
                available: None,
            }],
            demands: (21..=32)
                .map(|length| CutDemand1D { name: length.to_string(), length, quantity: 6 })
                .collect(),
        };
        let options = OneDOptions {
            algorithm: crate::one_d::OneDAlgorithm::ColumnGeneration,
            column_generation_rounds: 0,
            seed: Some(1),
            ..Default::default()
        };
        let plan = solve_exact(&problem, &options).expect("balanced cover");
        assert_eq!(plan.stock_count, 20);
        assert!(plan.exact && plan.unplaced.is_empty());
        assert_eq!(plan.algorithm, "column_generation");
    }

    #[test]
    fn exhausted_column_search_retains_the_physical_witness_and_only_proven_bounds() {
        let p = OneDProblem {
            stock: vec![Stock1D {
                name: "bar".into(),
                length: 10,
                trim: 0,
                kerf: 0,
                cost: 1.,
                available: None,
            }],
            demands: [(6, 3), (7, 3), (3, 1)]
                .into_iter()
                .map(|(length, quantity)| CutDemand1D {
                    name: length.to_string(),
                    length,
                    quantity,
                })
                .collect(),
        };
        // Six cuts exceed half a bar. The short piece shares one of those bars.
        let opts = OneDOptions {
            column_generation_rounds: 1,
            exact_pattern_limit: 32,
            ..Default::default()
        };
        let witness = super::heuristics::solve_ffd(&p, &opts).expect("first fit");
        assert_eq!(witness.stock_count, 6);
        for work in [
            super::SearchWork { states: super::MAX_MEMO_STATES, pattern_checks: 0 },
            super::SearchWork { states: 0, pattern_checks: super::MAX_WORK },
        ] {
            let s =
                super::solve_with_budget(&p, &opts, Some(&witness), 1, work).expect("interrupted");
            assert_eq!(s.layouts, witness.layouts);
            assert!(!s.exact);
            assert_eq!(s.lower_bound, Some(5.));
            assert!(s.metrics.notes.iter().any(|n| n.contains("pricing work limit")));
            assert!(s.metrics.notes.iter().any(|n| n.contains("integer search work limit")));
        }
        let full = super::solve_with_incumbent(&p, &opts, Some(&witness)).expect("full search");
        assert!(full.exact);
        assert_eq!(full.lower_bound, Some(6.));
    }

    #[test]
    fn interrupted_pricing_and_integer_search_cannot_certify_optimality() {
        assert!(
            best_pricing_pattern(
                &[1, 2],
                &[4, 3],
                &[0.1, 0.9],
                5,
                &mut PriceMemo::default(),
                &mut 6
            )
            .is_none()
        );
        let mut work = super::SearchWork { states: 0, pattern_checks: super::MAX_WORK - 1 };
        let mut cache = HashMap::new();
        let patterns = [Pattern { counts: vec![1, 0] }, Pattern { counts: vec![0, 1] }];
        assert!(exact_search(&[1, 1], &patterns, &[6, 5], 10, 2, &mut cache, &mut work).is_err());
        assert!(cache.is_empty(), "incomplete search cannot establish infeasibility");
        let mut fresh = super::SearchWork::default();
        assert_eq!(
            exact_search(&[1, 1], &patterns, &[6, 5], 10, 2, &mut cache, &mut fresh)
                .expect("uninterrupted"),
            Some(2)
        );
    }

    #[test]
    fn restricted_pool_improvement_only_certifies_when_it_meets_the_bound() {
        // A feasible four-singleton incumbent. Pure patterns can group
        // the two short cuts together but never pair a six with a four.
        for (short, bound) in [(4, 2.), (5, 3.)] {
            let p = OneDProblem {
                stock: vec![Stock1D {
                    name: "bar".into(),
                    length: 10,
                    kerf: 0,
                    trim: 0,
                    cost: 1.,
                    available: None,
                }],
                demands: [6, short]
                    .map(|length| CutDemand1D { name: length.to_string(), length, quantity: 2 })
                    .to_vec(),
            };
            let mut separate = p.clone();
            separate.stock[0].kerf = 10;
            let opts = OneDOptions {
                column_generation_rounds: 0,
                exact_pattern_limit: 0,
                ..Default::default()
            };
            let incumbent = super::heuristics::solve_ffd(&separate, &opts).expect("singleton plan");
            assert_eq!(incumbent.stock_count, 4);
            let s =
                super::solve_with_incumbent(&p, &opts, Some(&incumbent)).expect("restricted pool");
            assert_eq!((s.stock_count, s.lower_bound, s.exact), (3, Some(bound), bound == 3.));
            assert_eq!(s.metrics.enumerated_patterns, 0);
            assert_eq!(s.layouts.iter().map(|b| b.cuts.len()).sum::<usize>(), 4);
        }
    }

    #[test]
    fn exact_singletons_keep_their_stronger_count_certificate() {
        let p = OneDProblem {
            stock: vec![Stock1D {
                name: "bar".into(),
                length: 10,
                kerf: 0,
                trim: 0,
                cost: 1.,
                available: None,
            }],
            demands: [6, 7]
                .map(|length| CutDemand1D { name: length.to_string(), length, quantity: 16 })
                .to_vec(),
        };
        let opts = OneDOptions::default();
        let incumbent = crate::one_d::matching::solve(&p, &opts, crate::one_d::SolveFor::Order)
            .expect("all singletons");
        let s =
            super::solve_with_incumbent(&p, &opts, Some(&incumbent)).expect("count certificate");
        assert_eq!(s, incumbent);
    }

    #[test]
    fn pricing_stops_at_the_memo_limit_even_with_work_remaining() {
        // Distinct powers of two give a different residual capacity at
        // every leaf. The work budget permits the full tree, memory does not.
        let weights: [u32; 18] = std::array::from_fn(|i| 1 << i);
        let mut work = super::MAX_WORK;
        assert!(
            best_pricing_pattern(
                &weights,
                &[1; 18],
                &[0.5; 18],
                (1 << 18) - 1,
                &mut PriceMemo::default(),
                &mut work
            )
            .is_none()
        );
        assert!(work > 0);
    }

    #[test]
    fn pivot_rejects_non_finite_and_zero_pivots() {
        let mut zero_pivot = vec![vec![0.0, 1.0], vec![-1.0, 0.0]];
        assert!(matches!(
            super::pivot(&mut zero_pivot, 0, 0),
            Err(BinPackingError::Unsupported(_))
        ));

        let mut nan_pivot = vec![vec![f64::NAN, 1.0], vec![-1.0, 0.0]];
        assert!(matches!(super::pivot(&mut nan_pivot, 0, 0), Err(BinPackingError::Unsupported(_))));

        let mut overflow_row = vec![vec![1e-9, f64::MAX], vec![-1.0, 0.0]];
        assert!(matches!(
            super::pivot(&mut overflow_row, 0, 0),
            Err(BinPackingError::Unsupported(_))
        ));

        let mut nan_factor = vec![vec![1.0, 0.0], vec![f64::NAN, 1.0]];
        assert!(matches!(
            super::pivot(&mut nan_factor, 0, 0),
            Err(BinPackingError::Unsupported(message))
                if message == "dual simplex encountered non-finite pivot factor"
        ));

        let mut overflow_elimination = vec![vec![1.0, f64::MAX], vec![2.0, -f64::MAX]];
        assert!(matches!(
            super::pivot(&mut overflow_elimination, 0, 0),
            Err(BinPackingError::Unsupported(message))
                if message == "dual simplex produced non-finite tableau entry"
        ));
    }

    #[test]
    fn dual_tableau_exercises_bland_rule_tie_breaking_non_finite_ratio_and_pivot_limit() {
        let mut tableau = vec![
            vec![1.0, 0.0, 1.0, 0.0, 1.0],
            vec![1.0, 1.0, 0.0, 1.0, 1.0],
            vec![-1.0, -2.0, 0.0, 0.0, 0.0],
        ];
        let mut basis = vec![3, 2];
        let dual =
            super::solve_dual_tableau(&mut tableau, &mut basis, 2, 16, 0).expect("bland optimum");
        assert_eq!(dual, vec![0.0, 1.0]);

        let mut ratio_overflow = vec![vec![0.5, 1.0, f64::MAX], vec![-1.0, 0.0, 0.0]];
        let mut ratio_basis = vec![1];
        assert!(matches!(
            super::solve_dual_tableau(&mut ratio_overflow, &mut ratio_basis, 1, 4, 96),
            Err(BinPackingError::Unsupported(message))
                if message == "dual simplex encountered non-finite pivot ratio"
        ));

        let mut limit_tableau = vec![vec![1.0, 1.0, 1.0], vec![-1.0, 0.0, 0.0]];
        let mut limit_basis = vec![1];
        assert!(matches!(
            super::solve_dual_tableau(&mut limit_tableau, &mut limit_basis, 1, 0, 96),
            Err(BinPackingError::Unsupported(message))
                if message == "dual simplex exceeded the pivot iteration limit"
        ));
    }

    #[test]
    fn reconstruction_and_column_generation_handle_error_paths() {
        let single = [Pattern { counts: vec![1] }];
        let missing = super::reconstruct_patterns(vec![1], &single, &HashMap::new(), 1);
        assert!(matches!(
            missing,
            Err(BinPackingError::Unsupported(message))
                if message == "pattern-search reconstruction failed to recover the incumbent"
        ));

        let bad_cache = HashMap::from([(vec![1], SearchEntry { bound: 1, choice: Some(0) })]);
        let doubled = [Pattern { counts: vec![2] }];
        let infeasible = super::reconstruct_patterns(vec![1], &doubled, &bad_cache, 1);
        assert!(matches!(
            infeasible,
            Err(BinPackingError::Unsupported(message))
                if message == "pattern-search reconstruction produced an infeasible subtraction"
        ));

        let mut patterns = vec![Pattern { counts: vec![0] }];
        let config = super::PricingConfig {
            quantities: &[1],
            weights: &[5],
            capacity: 10,
            rounds: 2,
            incumbent_bars: 5,
        };
        let mut bound = 1;
        let mut work = 100;
        let mut notes = Vec::new();
        let generated =
            super::run_column_generation(&mut patterns, &config, &mut bound, &mut work, &mut notes);
        assert_eq!(generated, 0);
        assert!(notes.is_empty());
    }
}
