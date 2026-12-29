//! Bounded multi-stock integer search over compressed pattern DAGs.

use std::collections::{HashMap, VecDeque};
use std::mem::size_of;

use super::model::{PackedBin, PieceInstance};
use super::{OneDAlgorithm, OneDOptions, OneDProblem, OneDSolution, SolverMetrics1D, Stock1D};
use crate::{BinPackingError, Result};

const MAX_TYPES: usize = 128;
const MAX_DEPTH: usize = 128;
const MAX_INPUT_QUANTITY: usize = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Objective {
    Count,
    Cost,
}

impl Objective {
    fn algorithm(self) -> &'static str {
        match self {
            Self::Count => "arc_flow",
            Self::Cost => "arc_flow_min_cost",
        }
    }

    /// Least part of the objective each cut must consume on any usable stock.
    ///
    /// The `length + kerf` weights in one bar never exceed its adjusted
    /// capacity. Charging a cut `weight / capacity` of the bar (or of its
    /// price) therefore undercounts every complete packing.
    fn piece_shares(self, problem: &OneDProblem) -> Vec<f64> {
        let share = |length: u32, stock: &Stock1D| {
            let bars =
                f64::from(length.saturating_add(stock.kerf)) / f64::from(stock.adjusted_capacity());
            match self {
                Self::Count => bars,
                Self::Cost => bars * stock.cost,
            }
        };
        problem
            .demands
            .iter()
            .map(|demand| {
                problem
                    .stock
                    .iter()
                    .filter(|s| s.available != Some(0) && s.usable_length() >= demand.length)
                    .map(|s| share(demand.length, s))
                    .reduce(f64::min)
                    .unwrap_or(0.0)
            })
            .collect()
    }

    fn is_better(self, candidate: &OneDSolution, incumbent: &OneDSolution) -> bool {
        match self {
            Self::Count => candidate.is_better_than(incumbent),
            Self::Cost => candidate
                .unplaced
                .len()
                .cmp(&incumbent.unplaced.len())
                .then_with(|| {
                    decimal_cost(candidate.total_cost)
                        .total_cmp(&decimal_cost(incumbent.total_cost))
                })
                .then_with(|| candidate.stock_count.cmp(&incumbent.stock_count))
                .then_with(|| candidate.total_waste.cmp(&incumbent.total_waste))
                .is_lt(),
        }
    }
}

/// Rounds a cost to 15 significant digits, the most that `f64` always keeps.
///
/// Different prices can have equal decimal sums whose binary sums differ in the
/// last bits. Rounding, unlike a tolerance, keeps the ranking transitive.
fn decimal_cost(cost: f64) -> f64 {
    format!("{cost:.14e}").parse().unwrap_or(cost)
}

/// Solve a cutting-stock problem with compressed per-stock pattern DAGs.
///
/// The integer search minimizes unplaced cuts, then bar count, unused usable
/// length, and cost, matching [`super::solve_1d`]. Demand rows remain separate,
/// including rows with repeated names. Kerf, trim and finite inventory are supported.
/// This is an exponential integer search, not a polynomial min-cost-flow solver.
///
/// `options.algorithm` is ignored. An Auto solution supplies the initial incumbent
/// and relaxed-inventory procurement estimates. `exact_pattern_limit` bounds the
/// combined DAG node and arc count. The integer search spends at most
/// `exact_pattern_limit * max(column_generation_rounds, 1)` work units on states
/// and arc visits. At most 128 demand types, 128 stock types and 128 selected bars
/// are searched. Inputs above 128 demand or stock types, or 4,096 total cuts,
/// are rejected before constructing the incumbent. Hitting a graph, search or
/// selected-bar limit retains the best incumbent with `exact = false`.
/// `exact = true` means the entire supported integer search completed.
///
/// Once every cut is placed, patterns that must need more bars (or more money,
/// for [`solve_1d_min_cost`]) than the incumbent are skipped, and each bar takes
/// the longest cut left.
///
/// DAG paths are streamed; a pool of all patterns is never materialized. Metrics
/// notes report graph size, saturating represented-path counts, storage estimates,
/// search work and any truncation. `enumerated_patterns` counts streamed patterns
/// across all demand states, so it may count the same pattern more than once.
/// The memo table stores at most `exact_pattern_limit` records. Incumbent and
/// procurement construction use the existing Auto solver and are outside the
/// graph/search work budgets. Procurement quantities remain estimates from the
/// existing relaxed Auto solve.
///
/// # Errors
/// Returns the same input validation and feasibility errors as [`super::solve_1d`],
/// or [`BinPackingError::Unsupported`] when an input cardinality limit is exceeded.
pub fn solve_1d_arc_flow(problem: OneDProblem, options: OneDOptions) -> Result<OneDSolution> {
    solve_with_objective_internal(problem, options, Objective::Count, true)
}

pub(super) fn solve_with_objective_internal(
    problem: OneDProblem,
    options: OneDOptions,
    objective: Objective,
    estimate_requirements: bool,
) -> Result<OneDSolution> {
    problem.validate()?;
    if problem.demands.len() > MAX_TYPES
        || problem.stock.len() > MAX_TYPES
        || problem.total_quantity() > MAX_INPUT_QUANTITY
    {
        return Err(BinPackingError::Unsupported(
            "arc-flow supports at most 128 demand types, 128 stock types and 4096 total cuts"
                .into(),
        ));
    }
    if objective == Objective::Cost
        && problem
            .stock
            .iter()
            .any(|stock| !(stock.cost * (problem.total_quantity() + 1) as f64).is_finite())
    {
        return Err(BinPackingError::InvalidConstraint {
            field: "stock.cost".into(),
            reason: "aggregate material cost could overflow f64".into(),
        });
    }
    problem.ensure_feasible_demands()?;
    let incumbent_options = OneDOptions { algorithm: OneDAlgorithm::Auto, ..options.clone() };
    let mut incumbent = if estimate_requirements {
        super::solve_1d(problem.clone(), incumbent_options)?
    } else {
        let solution = super::solve_1d_core(&problem, &incumbent_options)?;
        if !solution.total_cost.is_finite() {
            return Err(BinPackingError::Unsupported("total stock cost exceeds f64::MAX".into()));
        }
        solution
    };
    if !estimate_requirements
        && objective == Objective::Count
        && problem.stock.len() == 1
        && incumbent.unplaced.is_empty()
        && incumbent.exact
    {
        incumbent.algorithm = objective.algorithm().into();
        return Ok(incumbent);
    }
    let required: Vec<_> = if estimate_requirements {
        incumbent.stock_requirements.iter().map(|r| r.required_quantity).collect()
    } else {
        Vec::new()
    };
    let incumbent_lower_bound = if objective == Objective::Count && incumbent.unplaced.is_empty() {
        incumbent.lower_bound
    } else {
        None
    };
    incumbent.algorithm = objective.algorithm().into();
    incumbent.exact = false;
    incumbent.lower_bound = None;

    // Branch on long cuts first, unless stock limits left cuts unplaced: then
    // short cuts matter as much, and the caller's order stands. The incumbent
    // and all output keep that order, which `Search::solution` restores.
    let mut rows: Vec<_> = (0..problem.demands.len()).collect();
    if incumbent.unplaced.is_empty() {
        rows.sort_by_key(|&row| std::cmp::Reverse(problem.demands[row].length));
    }
    let problem = OneDProblem {
        demands: rows.iter().map(|&row| problem.demands[row].clone()).collect(),
        stock: problem.stock,
    };

    let mut graph_budget = Budget::new(options.exact_pattern_limit);
    let mut graphs = Vec::new();
    let mut stats = GraphStats::default();
    let mut reason = None;
    for stock in &problem.stock {
        if stock.available == Some(0) {
            graphs.push(PatternDag { nodes: Vec::new() });
            continue;
        }
        if let Some(graph) = PatternDag::build(&problem, stock, &mut graph_budget, &mut stats) {
            graphs.push(graph);
        } else {
            reason = Some("graph budget");
            break;
        }
    }

    let mut search = Search {
        objective,
        problem: &problem,
        rows: &rows,
        graphs: &graphs,
        incumbent,
        remaining: problem.demands.iter().map(|d| d.quantity).collect(),
        usage: vec![0; problem.stock.len()],
        path: Vec::new(),
        waste: 0,
        shares: objective.piece_shares(&problem),
        memo: HashMap::new(),
        memo_limit: options.exact_pattern_limit,
        budget: Budget::new(
            options.exact_pattern_limit.saturating_mul(options.column_generation_rounds.max(1)),
        ),
        states: 0,
        patterns: 0,
        truncated: reason,
    };
    if search.truncated.is_none() {
        search.visit(0.)?;
    }
    let exact = search.truncated.is_none();
    let mut notes = vec![
        format!(
            "arc-flow graph_nodes={} graph_arcs={} represented_patterns={} graph_storage_bytes={} (saturating path count; storage excludes allocator and build-map overhead)",
            stats.nodes, stats.arcs, stats.patterns, stats.bytes
        ),
        format!(
            "arc-flow search_work={} search_states={} memo_states={} streamed_patterns={}",
            search.budget.spent,
            search.states,
            search.memo.len(),
            search.patterns
        ),
        match search.truncated {
            Some(reason) => format!(
                "arc-flow truncated: {reason}; retained best incumbent; no optimality certificate"
            ),
            None => "arc-flow complete integer search; lexicographic optimum certified".into(),
        },
    ];
    if objective == Objective::Cost {
        notes.push("cost-first search: unplaced count, material cost, bar count, waste; procurement quantities remain count-first relaxed-inventory estimates".into());
    }
    let mut solution = search.incumbent;
    if !solution.total_cost.is_finite() {
        return Err(BinPackingError::Unsupported("total stock cost exceeds f64::MAX".into()));
    }
    solution.exact = exact;
    if solution.unplaced.is_empty() {
        solution.lower_bound = incumbent_lower_bound;
    }
    solution.metrics = SolverMetrics1D {
        iterations: 1,
        generated_patterns: 0,
        enumerated_patterns: search.patterns,
        explored_states: search.states,
        notes,
    };
    if estimate_requirements && problem.stock.iter().any(|s| s.available.is_some()) {
        solution.set_required_stock_counts(&problem.stock, &required);
        solution
            .metrics
            .notes
            .push("stock requirements estimated from a relaxed-inventory auto solve".into());
    }
    Ok(solution)
}

/// Minimize unplaced cuts, total material cost, bar count, then waste.
///
/// Uses the bounded multi-stock pattern search of [`solve_1d_arc_flow`]. Search
/// controls, kerf, trim and inventory have the same meaning. `exact` certifies
/// this cost-first objective only when the complete supported search finishes.
/// `options.algorithm` is ignored; this entry point always uses pattern search.
/// Existing count-first entry points are unchanged.
/// The initial incumbent and procurement quantities use the existing count-first
/// Auto solver. Procurement remains an estimate, rather than an optimal
/// cost-first purchasing recommendation. The search does not prune by the
/// count-first incumbent's bar count, so a cheaper solution may use more bars.
/// Aggregate material costs must remain finite; conservative ceilings are
/// validated before constructing the incumbent.
///
/// Costs are compared to 15 significant digits. Decimal prices are not exact in
/// binary, so 0.1 + 1.1 totals slightly more than 0.1 + 0.1 + 1.0, but the two
/// tie here and the plan with fewer bars wins. `exact` has the same precision.
///
/// # Errors
/// Returns validation, feasibility or bounded-search input errors.
pub fn solve_1d_min_cost(problem: OneDProblem, options: OneDOptions) -> Result<OneDSolution> {
    solve_with_objective_internal(problem, options, Objective::Cost, true)
}

#[derive(Debug)]
struct Budget {
    limit: usize,
    spent: usize,
}

impl Budget {
    fn new(limit: usize) -> Self {
        Self { limit, spent: 0 }
    }

    fn spend(&mut self) -> bool {
        if self.spent >= self.limit {
            return false;
        }
        self.spent += 1;
        true
    }
}

#[derive(Debug, Default)]
struct GraphStats {
    nodes: usize,
    arcs: usize,
    patterns: u128,
    bytes: usize,
}

#[derive(Debug)]
struct Arc {
    count: usize,
    target: usize,
}

#[derive(Debug)]
struct Node {
    demand: usize,
    arcs: Vec<Arc>,
}

#[derive(Debug)]
struct PatternDag {
    nodes: Vec<Node>,
}

impl PatternDag {
    // Expected O(V + E) construction with hashed suffix sharing. Each arc chooses
    // the count of one demand row. Nodes with the same remaining capacity and
    // next row share all suffix choices. Terminal capacities share one sink.
    fn build(
        problem: &OneDProblem,
        stock: &Stock1D,
        budget: &mut Budget,
        stats: &mut GraphStats,
    ) -> Option<Self> {
        if !budget.spend() {
            return None;
        }
        let capacity = stock.adjusted_capacity();
        let mut nodes = vec![Node { demand: 0, arcs: Vec::new() }];
        stats.nodes += 1;
        let mut index = HashMap::from([((0, capacity), 0)]);
        let mut pending = VecDeque::from([(0, capacity)]);
        while let Some((demand_index, capacity)) = pending.pop_front() {
            if demand_index == problem.demands.len() {
                continue;
            }
            let node_index = *index.get(&(demand_index, capacity))?;
            let demand = &problem.demands[demand_index];
            let mut arcs = Vec::new();
            let weight = demand.length.saturating_add(stock.kerf);
            let max_count = demand.quantity.min((capacity / weight) as usize);
            for count in (0..=max_count).rev() {
                if !budget.spend() {
                    return None;
                }
                let next_demand = demand_index + 1;
                let next_capacity = if next_demand == problem.demands.len() {
                    0
                } else {
                    capacity - (u64::from(weight) * count as u64) as u32
                };
                let key = (next_demand, next_capacity);
                let target = if let Some(&target) = index.get(&key) {
                    target
                } else {
                    if !budget.spend() {
                        return None;
                    }
                    let target = nodes.len();
                    nodes.push(Node { demand: next_demand, arcs: Vec::new() });
                    stats.nodes += 1;
                    let previous = index.insert(key, target);
                    debug_assert!(previous.is_none());
                    pending.push_back(key);
                    target
                };
                arcs.push(Arc { count, target });
                stats.arcs += 1;
            }
            nodes.get_mut(node_index)?.arcs = arcs;
        }
        let mut paths = vec![0_u128; nodes.len()];
        for (index, node) in nodes.iter().enumerate().rev() {
            paths[index] = if node.demand == problem.demands.len() {
                1
            } else {
                node.arcs.iter().fold(0_u128, |sum, arc| sum.saturating_add(paths[arc.target]))
            };
        }
        // The all-zero path is not a usable bar pattern.
        stats.patterns = stats.patterns.saturating_add(paths[0].saturating_sub(1));
        stats.bytes = stats
            .bytes
            .saturating_add(nodes.capacity().saturating_mul(size_of::<Node>()))
            .saturating_add(
                nodes
                    .iter()
                    .map(|n| n.arcs.capacity().saturating_mul(size_of::<Arc>()))
                    .sum::<usize>(),
            );
        Some(Self { nodes })
    }
}

struct Paths<'a> {
    graph: &'a PatternDag,
    stack: Vec<(usize, usize)>,
    counts: Vec<usize>,
    remaining: Vec<usize>,
    /// Only yield patterns that cut at least one copy of this row.
    anchor: Option<usize>,
}

impl<'a> Paths<'a> {
    fn new(graph: &'a PatternDag, remaining: &[usize], anchor: Option<usize>) -> Self {
        Self {
            graph,
            anchor,
            stack: vec![(0, 0)],
            counts: vec![0; remaining.len()],
            remaining: remaining.to_vec(),
        }
    }

    // Iterative DFS uses O(demand types) memory regardless of represented paths.
    // Every examined arc spends budget, including paths rejected by remaining demand.
    // The slice stays valid until the next call.
    fn next(&mut self, budget: &mut Budget) -> std::result::Result<Option<&[usize]>, ()> {
        while let Some((node_index, next_arc)) = self.stack.last_mut() {
            let node = &self.graph.nodes[*node_index];
            if node.demand == self.counts.len() {
                self.stack.pop();
                if self.counts.iter().any(|&count| count != 0) {
                    return Ok(Some(&self.counts));
                }
                continue;
            }
            let Some(arc) = node.arcs.get(*next_arc) else {
                self.stack.pop();
                continue;
            };
            if !budget.spend() {
                return Err(());
            }
            *next_arc += 1;
            let required = usize::from(self.anchor == Some(node.demand));
            if (required..=self.remaining[node.demand]).contains(&arc.count) {
                self.counts[node.demand] = arc.count;
                self.stack.push((arc.target, 0));
            }
        }
        Ok(None)
    }
}

#[derive(Hash, PartialEq, Eq)]
struct State {
    remaining: Vec<usize>,
    usage: Vec<usize>,
}

struct Search<'a> {
    objective: Objective,
    problem: &'a OneDProblem,
    /// Caller's index of each row in `problem`, which is sorted by length.
    rows: &'a [usize],
    graphs: &'a [PatternDag],
    incumbent: OneDSolution,
    remaining: Vec<usize>,
    usage: Vec<usize>,
    path: Vec<(usize, Vec<usize>)>,
    waste: u64,
    shares: Vec<f64>,
    memo: HashMap<State, u64>,
    memo_limit: usize,
    budget: Budget,
    states: usize,
    patterns: usize,
    truncated: Option<&'static str>,
}

/// Relative slack for pruning on floating-point estimates. It exceeds the
/// rounding of at most `MAX_DEPTH` prices plus 128 products and sums, and
/// the 15 digits kept by [`decimal_cost`].
const SLACK: f64 = 1e-9;

impl Search<'_> {
    /// The longest remaining cut, when some bar must take it next.
    ///
    /// Only complete packings can beat a complete incumbent, and their bars
    /// may be opened in any order.
    fn anchor(&self) -> Option<usize> {
        if !self.incumbent.unplaced.is_empty() {
            return None;
        }
        self.remaining.iter().position(|&left| left > 0)
    }

    /// Whether a running estimate must exceed the incumbent's price. Prices
    /// are added here in search order, which may round differently from the
    /// public total. Near ties stay open for `Objective::is_better` to settle.
    fn too_expensive(&self, cost: f64) -> bool {
        cost * (1.0 - SLACK) > self.incumbent.total_cost
    }

    /// Whether finishing `counts` in one more bar must lose to the complete
    /// incumbent. Ties stay open because later ranking keys can still improve.
    fn cannot_improve(&self, counts: &[usize], cost: f64) -> bool {
        if !self.incumbent.unplaced.is_empty() {
            return false;
        }
        let rest: f64 = self
            .remaining
            .iter()
            .zip(counts)
            .zip(&self.shares)
            .map(|((&left, &used), share)| (left - used) as f64 * share)
            .sum();
        match self.objective {
            Objective::Count => {
                let bars = (self.path.len() + 1) as f64 + rest;
                bars * (1.0 - SLACK) > self.incumbent.stock_count as f64
            }
            Objective::Cost => self.too_expensive(cost + rest),
        }
    }

    // Exponential integer demand-state search. The memo table only merges equal
    // remaining demand AND equal stock usage; lower waste then dominates because
    // bar count, stock cost and all available continuations are identical. It
    // stores at most exact_pattern_limit records.
    fn visit(&mut self, cost: f64) -> Result<()> {
        if !self.budget.spend() {
            self.truncated = Some("search budget");
            return Ok(());
        }
        self.states += 1;
        let missing: usize = self.remaining.iter().sum();
        let consider = match self.objective {
            Objective::Count => {
                (missing, self.path.len(), self.waste)
                    <= (
                        self.incumbent.unplaced.len(),
                        self.incumbent.stock_count,
                        self.incumbent.total_waste,
                    )
            }
            Objective::Cost => {
                missing < self.incumbent.unplaced.len()
                    || (missing == self.incumbent.unplaced.len() && !self.too_expensive(cost))
            }
        };
        if consider {
            let candidate = self.solution()?;
            if self.objective.is_better(&candidate, &self.incumbent) {
                self.incumbent = candidate;
            }
        }
        if missing == 0
            || (self.objective == Objective::Count
                && self.incumbent.unplaced.is_empty()
                && self.path.len() >= self.incumbent.stock_count)
        {
            return Ok(());
        }
        if self.path.len() >= MAX_DEPTH {
            self.truncated = Some("selected-bar depth limit");
            return Ok(());
        }
        let state = State { remaining: self.remaining.clone(), usage: self.usage.clone() };
        if let Some(best_waste) = self.memo.get_mut(&state) {
            if *best_waste <= self.waste {
                return Ok(());
            }
            *best_waste = self.waste;
        } else if self.memo.len() < self.memo_limit {
            self.memo.insert(state, self.waste);
        }
        let graphs = self.graphs;
        let anchor = self.anchor();
        for (stock_index, graph) in graphs.iter().enumerate() {
            let stock = &self.problem.stock[stock_index];
            if stock.available.is_some_and(|cap| self.usage[stock_index] >= cap) {
                continue;
            }
            let next_cost = cost + stock.cost;
            if self.objective == Objective::Cost
                && self.incumbent.unplaced.is_empty()
                && self.too_expensive(next_cost)
            {
                continue;
            }
            let mut paths = Paths::new(graph, &self.remaining, anchor);
            loop {
                let counts = match paths.next(&mut self.budget) {
                    Ok(Some(counts)) => counts,
                    Ok(None) => break,
                    Err(()) => {
                        self.truncated = Some("search budget");
                        return Ok(());
                    }
                };
                self.patterns += 1;
                if self.cannot_improve(counts, next_cost) {
                    continue;
                }
                let adjusted_used: u64 = counts
                    .iter()
                    .zip(&self.problem.demands)
                    .map(|(&count, d)| {
                        count as u64 * u64::from(d.length.saturating_add(stock.kerf))
                    })
                    .sum();
                let waste = u64::from(stock.adjusted_capacity()) - adjusted_used;
                for (left, &count) in self.remaining.iter_mut().zip(counts) {
                    *left -= count;
                }
                self.usage[stock_index] += 1;
                self.waste += waste;
                self.path.push((stock_index, counts.to_vec()));
                self.visit(next_cost)?;
                self.backtrack(waste)?;
                if self.truncated.is_some() {
                    return Ok(());
                }
            }
        }
        Ok(())
    }

    // Undo the exact stock and counts pushed by the caller. An empty path
    // must never silently change inventory while leaving demand untouched.
    fn backtrack(&mut self, waste: u64) -> Result<()> {
        let Some((stock_index, counts)) = self.path.pop() else {
            return Err(BinPackingError::Unsupported("arc-flow search path is empty".into()));
        };
        for (left, count) in self.remaining.iter_mut().zip(counts) {
            *left += count;
        }
        self.waste -= waste;
        self.usage[stock_index] -= 1;
        Ok(())
    }

    fn solution(&self) -> Result<OneDSolution> {
        let mut source_order: Vec<_> = (0..self.rows.len()).collect();
        source_order.sort_unstable_by_key(|&row| self.rows[row]);
        let mut bins = Vec::with_capacity(self.path.len());
        for (stock_index, counts) in &self.path {
            let mut bin = PackedBin::new(*stock_index);
            for &row in &source_order {
                let demand = &self.problem.demands[row];
                for _ in 0..counts[row] {
                    let piece = PieceInstance {
                        demand_index: self.rows[row],
                        name: demand.name.clone(),
                        length: demand.length,
                    };
                    if !bin.add_piece(piece, &self.problem.stock[*stock_index]) {
                        return Err(BinPackingError::Unsupported(
                            "arc-flow pattern failed independent bin reconstruction".into(),
                        ));
                    }
                }
            }
            bins.push(bin);
        }
        let unplaced: Vec<_> = source_order
            .iter()
            .flat_map(|&row| {
                let demand = &self.problem.demands[row];
                (0..self.remaining[row]).map(move |_| PieceInstance {
                    demand_index: self.rows[row],
                    name: demand.name.clone(),
                    length: demand.length,
                })
            })
            .collect();
        Ok(OneDSolution::from_bins(
            self.objective.algorithm(),
            false,
            None,
            &self.problem.stock,
            &bins,
            &unplaced,
            SolverMetrics1D {
                iterations: 0,
                generated_patterns: 0,
                enumerated_patterns: 0,
                explored_states: 0,
                notes: Vec::new(),
            },
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::one_d::CutDemand1D;

    fn singletons(quantity: usize) -> OneDProblem {
        OneDProblem {
            stock: vec![Stock1D {
                name: "bar".into(),
                length: 10,
                trim: 1,
                kerf: 1,
                cost: 1.,
                available: None,
            }],
            demands: vec![CutDemand1D { name: "cut".into(), length: 9, quantity }],
        }
    }

    #[test]
    fn graph_and_search_budgets_stop_at_different_boundaries() {
        // With only a singleton or an empty pattern, the graph has two
        // nodes and two arcs. Each descent charges both an arc and a state.
        let p = singletons(6);
        for limit in 1..=5 {
            let opts = OneDOptions {
                exact_pattern_limit: limit,
                column_generation_rounds: 1,
                ..Default::default()
            };
            let s = solve_1d_arc_flow(p.clone(), opts).expect("retained incumbent");
            let reason = if limit < 4 { "graph budget" } else { "search budget" };
            assert!(s.metrics.notes.iter().any(|note| note.contains(reason)));
            assert_eq!(s.stock_count, 6);
            assert!(!s.exact && s.unplaced.is_empty());
        }
        // Running out of memo slots alone must not truncate the search.
        let opts = OneDOptions {
            exact_pattern_limit: 4,
            column_generation_rounds: 8,
            ..Default::default()
        };
        let s = solve_1d_arc_flow(p, opts).expect("complete search");
        assert!(s.exact && s.metrics.notes.iter().any(|note| note.contains("memo_states=4 ")));
    }

    #[test]
    fn costs_tie_only_within_fifteen_digits() {
        assert_ne!(0.1 + 1.1, 1.2);
        assert_eq!(decimal_cost(0.1 + 1.1), decimal_cost(1.2));
        assert_eq!(decimal_cost(0.1 + 1.1), 1.2);
        // The last cent of a thirteen-digit amount still counts.
        assert!(decimal_cost(1_234_567_890_123.45) < decimal_cost(1_234_567_890_123.46));
        for cost in [0.0, f64::MIN_POSITIVE, f64::MAX / 2.0, f64::INFINITY] {
            assert!((decimal_cost(cost) / cost - 1.0).abs() < 1e-14 || decimal_cost(cost) == cost);
        }
    }

    #[test]
    fn very_large_prices_keep_the_certificate() {
        for cost in [1_u64 << 52, 1_u64 << 54] {
            let mut p = singletons(3);
            p.stock[0].cost = cost as f64;
            let s = solve_1d_min_cost(p, OneDOptions::default()).expect("finite costs");
            assert_eq!(s.total_cost, 3. * cost as f64);
            assert!(s.exact);
        }
    }

    #[test]
    fn cost_search_prefers_placing_a_missing_cut_and_rechecks_the_pattern() {
        let problem = singletons(2);
        let mut limited = problem.clone();
        limited.stock[0].available = Some(1);
        let incumbent =
            crate::one_d::solve_1d(limited, OneDOptions::default()).expect("partial witness");
        assert_eq!(incumbent.unplaced.len(), 1);
        // At a terminal node, a more expensive complete plan wins over
        // leaving one missing. No more arcs are needed to evaluate it.
        let mut search = Search {
            objective: Objective::Cost,
            problem: &problem,
            rows: &[0],
            graphs: &[],
            incumbent,
            remaining: vec![0],
            usage: vec![2],
            path: vec![(0, vec![1]), (0, vec![1])],
            waste: 0,
            shares: vec![0.0],
            memo: HashMap::new(),
            memo_limit: 0,
            budget: Budget::new(1),
            states: 0,
            patterns: 0,
            truncated: None,
        };
        search.visit(2.).expect("full witness");
        assert!(search.incumbent.unplaced.is_empty());
        assert_eq!(search.incumbent.total_cost, 2.);
        search.backtrack(0).expect("restore first copy");
        search.backtrack(0).expect("restore second copy");
        assert!(matches!(search.backtrack(0), Err(BinPackingError::Unsupported(_))));
        assert_eq!(search.remaining, [2]);
        assert_eq!(search.usage, [0]);
        search.path = vec![(0, vec![2])];
        search.remaining[0] = 0;
        search.usage[0] = 1;
        assert!(matches!(search.solution(), Err(BinPackingError::Unsupported(_))));
    }

    #[test]
    fn arc_flow_rejects_non_finite_cost_candidates() {
        let problem = OneDProblem {
            stock: vec![
                Stock1D {
                    name: "cheap".into(),
                    length: 10,
                    kerf: 0,
                    trim: 0,
                    cost: 1.0,
                    available: None,
                },
                Stock1D {
                    name: "max_cost".into(),
                    length: 11,
                    kerf: 0,
                    trim: 0,
                    cost: f64::MAX,
                    available: None,
                },
            ],
            demands: vec![
                CutDemand1D { name: "d6".into(), length: 6, quantity: 1 },
                CutDemand1D { name: "d5".into(), length: 5, quantity: 1 },
                CutDemand1D { name: "d4".into(), length: 4, quantity: 2 },
                CutDemand1D { name: "d3".into(), length: 3, quantity: 1 },
            ],
        };
        let error = solve_1d_arc_flow(problem, OneDOptions::default())
            .expect_err("count-optimal packing with overflowing cost must fail instead of falsely certifying a suboptimal incumbent");
        assert!(matches!(error, BinPackingError::Unsupported(_)));
    }

    #[test]
    fn zero_availability_stock_skips_pattern_dag_construction() {
        let problem = OneDProblem {
            stock: vec![Stock1D {
                name: "unavailable".into(),
                length: 20,
                kerf: 0,
                trim: 0,
                cost: 1.0,
                available: Some(0),
            }],
            demands: vec![CutDemand1D { name: "cut".into(), length: 5, quantity: 4 }],
        };
        let solution = solve_1d_arc_flow(
            problem,
            OneDOptions {
                exact_pattern_limit: 1,
                column_generation_rounds: 1,
                ..Default::default()
            },
        )
        .expect("zero-availability search");
        assert!(solution.exact);
        assert_eq!(solution.stock_count, 0);
        assert_eq!(solution.unplaced.len(), 4);
        assert!(
            solution
                .metrics
                .notes
                .iter()
                .any(|note| note.contains("graph_nodes=0 graph_arcs=0 represented_patterns=0"))
        );
    }

    #[test]
    fn count_search_discards_an_incomplete_path_already_as_long_as_the_incumbent() {
        let mut problem = singletons(2);
        problem.demands[0].length = 4; // Both cuts fit on a single bar, including kerf.
        let incumbent =
            crate::one_d::solve_1d(problem.clone(), OneDOptions::default()).expect("one bar");
        assert_eq!(incumbent.stock_count, 1);
        let mut search = Search {
            objective: Objective::Count,
            problem: &problem,
            rows: &[0],
            graphs: &[],
            incumbent,
            remaining: vec![1],
            usage: vec![1],
            path: vec![(0, vec![1])],
            waste: 5,
            shares: vec![0.5],
            memo: HashMap::new(),
            memo_limit: 1,
            budget: Budget::new(4),
            states: 0,
            patterns: 0,
            truncated: None,
        };
        search.visit(1.).expect("pruned");
        assert!(search.memo.is_empty());
        assert_eq!(search.incumbent.stock_count, 1);
        assert!(search.incumbent.unplaced.is_empty());
    }

    #[test]
    fn memo_updates_existing_entry_in_place_at_capacity() {
        let problem = singletons(2);
        let incumbent =
            crate::one_d::solve_1d(problem.clone(), OneDOptions::default()).expect("incumbent");
        let state = State { remaining: vec![1], usage: vec![1] };
        let mut search = Search {
            objective: Objective::Count,
            problem: &problem,
            rows: &[0],
            graphs: &[],
            incumbent,
            remaining: vec![1],
            usage: vec![1],
            path: vec![(0, vec![1])],
            waste: 2,
            shares: vec![0.0],
            memo: HashMap::from([(state, 5)]),
            memo_limit: 1,
            budget: Budget::new(4),
            states: 0,
            patterns: 0,
            truncated: None,
        };
        search.visit(1.).expect("in-place memo update");
        assert_eq!(search.memo.len(), 1);
        assert_eq!(search.memo.get(&State { remaining: vec![1], usage: vec![1] }), Some(&2));
    }

    #[test]
    fn internal_count_solve_checks_cost_overflow_and_short_circuit_gates() {
        let mut overflow = singletons(2);
        overflow.stock[0].cost = f64::MAX;
        assert!(matches!(
            solve_with_objective_internal(overflow, OneDOptions::default(), Objective::Count, false),
            Err(BinPackingError::Unsupported(message))
                if message == "total stock cost exceeds f64::MAX"
        ));

        let mut shortage = singletons(2);
        shortage.stock[0].available = Some(1);
        let partial = solve_with_objective_internal(
            shortage,
            OneDOptions::default(),
            Objective::Count,
            false,
        )
        .expect("partial arc-flow solve");
        assert_eq!(partial.stock_count, 1);
        assert_eq!(partial.unplaced.len(), 1);
        assert!(partial.exact);

        let non_tight = OneDProblem {
            stock: vec![Stock1D {
                name: "bar".into(),
                length: 10,
                kerf: 0,
                trim: 0,
                cost: 1.0,
                available: None,
            }],
            // The total length and GCD bound allow two bars, but no pair of sixes fits.
            demands: vec![
                CutDemand1D { name: "cut".into(), length: 6, quantity: 3 },
                CutDemand1D { name: "short".into(), length: 2, quantity: 1 },
            ],
        };
        let heuristic_only =
            OneDOptions { auto_exact_max_quantity: 0, improvement_rounds: 0, ..Default::default() };
        assert!(
            !crate::one_d::solve_1d_core(&non_tight, &heuristic_only).expect("incumbent").exact
        );
        let solved =
            solve_with_objective_internal(non_tight, heuristic_only, Objective::Count, false)
                .expect("arc-flow after non-exact incumbent");
        assert_eq!(solved.stock_count, 3);
        assert!(solved.unplaced.is_empty());
        assert!(solved.exact);
        assert_eq!(solved.algorithm, "arc_flow");

        let exact_short = solve_with_objective_internal(
            singletons(2),
            OneDOptions::default(),
            Objective::Count,
            false,
        )
        .expect("exact single-stock short-circuit");
        assert_eq!(exact_short.stock_count, 2);
        assert!(exact_short.unplaced.is_empty());
        assert!(exact_short.exact);
        assert_eq!(exact_short.algorithm, "arc_flow");
    }
}
