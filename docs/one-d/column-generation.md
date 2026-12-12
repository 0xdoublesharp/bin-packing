# Column generation (`column_generation`)

`OneDAlgorithm::ColumnGeneration` combines a Gilmore–Gomory restricted master LP,
knapsack pricing, capped pattern enumeration and a demand-state integer search.
It supports exactly one stock type with unlimited inventory; multi-stock or
capped inventory returns `BinPackingError::Unsupported`. Ordinary Auto requests
it only when its source-type and total-quantity escalation gates allow it.
See [actual default controls](../reference.md#onedoptions).

## Pattern model

For usable stock length `U` and kerf `k`, demand `i` has weight
`length_i + k` and the pattern capacity is `U + k`. A pattern of `m` pieces
therefore uses `sum(length_i) + (m-1)*k` material. Trim is removed before packing.
Source demand quantities bound each pattern's copy counts.

Let `g` be the greatest common divisor of the adjusted cut lengths. Every
pattern's adjusted load is a multiple of `g`, so the solver rounds the
capacity down to the nearest such multiple. For example, lengths 3 and 5
with a kerf of 1 give weights 4 and 6. With adjusted capacity 11 each bar
can carry at most 10. Four short cuts and one long cut total 22, proving
that at least three bars are needed. The [Lean checker](../../proofs/Optimality.lean)
recomputes this bound for `optimal_1d`.

The solver starts with a feasible packing from local search. Auto reuses
its best heuristic packing. The initial lower bound takes the maximum of
the total adjusted weight divided by capacity and the bars needed for
each individual demand row, rounding each quotient up.

If that bound leaves a gap, the solver starts with single-demand patterns
and solves the restricted dual LP. It uses those prices to find a valuable
new pattern by bounded knapsack. Each cached pricing state stores a score
and one decision. Following the winning decisions reconstructs the pattern.

### Integer certificate

Each suggested price is clamped to the unit interval, scaled by `2^32`,
and rounded down. Let `P` be the total integer price of the requested cuts
and `M` the largest integer price of any feasible single-bar pattern.
Each bar contributes at most `M`, so at least `ceil(P / M)` bars are needed
when `M > 0`. This bound is valid even if the floating-point LP has rounding
error or pricing stops early. The quantity limit keeps both totals in `u64`.

This uses the fixed-point pricing idea in
[da Silva and Schouery, section on safe bounds](https://arxiv.org/pdf/2308.03595).
Here the integer maximum over patterns supplies the denominator directly.

## Enumeration and integer search

Pattern enumeration accepts at most `exact_pattern_limit` nonempty patterns.
A complete set replaces the initial and priced columns. If another pattern
would exceed the cap, the solver discards the enumeration and retains only
the initial and priced columns.

When the incumbent matches the bound, the solver sets `exact = true` and
skips both enumeration and integer search. This proof works even when
`exact_pattern_limit` is zero. Otherwise the solver searches only for a
strict improvement. It tries tightly filled patterns containing a longest remaining
cut first. Within this search, no bar can use more than the largest load in
the current pool. This tighter capacity applies only inside that pool.

A solved state records the minimum number of bars and a reconstructable
choice. A failed search records only the lower bound implied by its budget.
The same demand can be tried again when more bars are available. Search
stops at a state as soon as it reaches its lower bound.

If a proof is still missing, the solver keeps the heuristic packing above
128 demand rows, or if a search would be needed with more than 128 incumbent
bars. These fallbacks report a lower bound and leave `exact = false`.
The pattern cap alone does not bound elapsed time or the number of states.

## Result and metrics

- `algorithm` is `column_generation`.
- `lower_bound` is the proven count for a fully enumerated solution, otherwise
  an integer lower bound from material, copy limits, or pricing.
- `generated_patterns` counts columns added by pricing.
- `enumerated_patterns` counts the complete batch, or zero when enumeration
  was skipped or exceeded the cap.
- `explored_states` counts demand states visited by integer search.
- `metrics.notes` explains proof, capped enumeration or heuristic fallback.

A false `exact` flag means the bar count is unproven. A search restricted to
a subset of patterns can still prove optimality by matching the global bound.
Use [arc-flow](arc-flow.md) for a mixed-stock bounded pattern search or
[minimum cost](min-cost.md) when material price is the primary objective.

## Controls and cost

`column_generation_rounds` limits LP/pricing rounds. `exact_pattern_limit` caps
the exhaustive pattern batch. Auto's `auto_exact_max_types` and
`auto_exact_max_quantity` govern escalation, not an input limit for an explicitly
selected backend. More patterns and reachable demand states increase time and
memory; full pattern enumeration and integer search can be exponential in the
number of source types. Benchmark the actual workload instead of assuming a
latency ceiling from the Auto thresholds.

## Rust entry point

```rust
use bin_packing::one_d::{OneDAlgorithm, OneDOptions, solve_1d};

// `problem` is an existing single-stock, uncapped OneDProblem.
let solution = solve_1d(problem, OneDOptions {
    algorithm: OneDAlgorithm::ColumnGeneration,
    column_generation_rounds: 64,
    exact_pattern_limit: 50_000,
    ..Default::default()
})?;
if solution.exact {
    println!("proven count: {}", solution.stock_count);
}
```

Source: [exact.rs](../../crates/bin-packing/src/one_d/exact.rs).
