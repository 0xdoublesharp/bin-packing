# DoubleSharp Counterpoint 1D (`auto`)

`OneDAlgorithm::Auto` checks for a [repeated order](#repeated-orders)
before expanding copies. If that shortcut misses, it starts with
[FFD](first-fit-decreasing.md). With
one stock type, a complete layout meeting the [material bound](column-generation.md#pattern-model)
settles the count. A [two-bar repair](local-search.md#two-bar-repair) can
reach the same bound or recover cuts that exceeded available stock.
If the count remains open, Auto tries [BFD](best-fit-decreasing.md) and
[local search](local-search.md). The three strategies share their sorted
input and each baseline runs once. Small single-stock jobs can also use
[column generation](column-generation.md).

## Mechanism

```
if cover := certified_cover(problem, options.exact_pattern_limit):
    return cover
best := solve_portfolio(problem, options)

if should_attempt_exact(problem, options):
    if exact := solve_with_incumbent(problem, options, best):
        if exact.is_better_than(best) or exact.exact:
            best := exact
        else:
            best.lower_bound := exact.lower_bound

return best
```

### Repeated orders

Counterpoint Reprise works on one stock type, including capped inventory,
with 2–14 demand rows, at least 32 cuts and at least four cuts per row
on average. Each row keeps its own identity, including equal lengths.
The result reports `repeated_patterns` when this shortcut succeeds.

1. Add kerf to each length and to the usable stock capacity. Enumerate all
   fitting combinations of the first rows, filling the remaining space
   with the shortest cut. Allow excess copies. Each legal bar fits under
   one of these patterns, which can be trimmed to the cuts still needed.
2. Use integer simplex pivots to propose a price per cut and a fractional
   count per pattern. Take whole copies of each suggested pattern. Try to
   pack the remaining cuts in at most one extra bar per demand row.
3. Recompute the highest price any pattern earns. Every complete order
   needs at least the total price of its cuts divided by this maximum,
   rounded up. Return only when physical replay meets this count, honors
   stock availability and consumes every requested cut exactly once.

For example, 27 cuts of length 10, 23 of length 7, 25 of length 2 and
31 of length 1 on stock of length 13 with trim 2 and kerf 1 have a
material bound of 52 bars. Assigning prices 8, 6, 2 and 1 gives 435
units in all. A bar can carry at most 8 units, so the 55-bar layout is
optimal.

Auto abandons the shortcut on an arithmetic limit, a missing witness,
or an incomplete catalogue. It considers at most
`min(exact_pattern_limit, 512)` maximal patterns, 128 pivots and 32,768
residual pattern probes. `auto_exact_max_types` can further limit the
number of rows. A positive `auto_exact_max_quantity` limits column
generation only, so long batches can still use the shortcut. Set either
`auto_exact_max_*` option to zero to skip both pattern solvers. Setting
`exact_pattern_limit` to zero skips the shortcut and still allows
column generation to price individual patterns.

The [Lean lemmas](../../proofs/Optimality.lean) prove the bound given
complete prefix pricing, the residual pruning rule and feasibility after
trimming. Rust enumerates the prefixes and checks the physical layout.

### Escalation gate

`should_attempt_exact` is conservative: column generation is attempted
only when every condition holds:

- **Single stock type** — `problem.stock.len() == 1`. Column generation
  does not yet handle mixed stock mixes.
- **Unlimited inventory** — `problem.stock[0].available.is_none()`.
  Column generation does not model capped inventory.
- **Small demand surface** —
  `problem.demands.len() <= options.auto_exact_max_types`.
- **Small total quantity** —
  `problem.total_quantity() <= options.auto_exact_max_quantity`.

When any of these fails, Auto skips column generation. The earlier
pattern and material bounds can still prove the minimum count.
When the gate opens, Auto passes its best layout to column generation.
If that layout meets the lower bound, Auto keeps the layout and records the
proof. Otherwise Auto accepts a better packing or a proven optimum. When
the heuristic layout wins, it still inherits the certified lower bound.
If the backend fails, Auto retains the heuristic result.

See [1D solution ranking](README.md#solution-ranking).

## Inventory-aware procurement

When any `Stock1D.available` is set, `solve_1d` performs a
**relaxed-inventory re-solve** on top of the Auto result:

1. The first Auto pass runs the full pipeline honoring inventory caps.
   Its returned layouts reflect what can actually be cut; any cuts that
   ran out of inventory appear in `unplaced`.
2. A second Auto pass runs on a cloned problem with every `available =
   None`, using identical `OneDOptions`. The per-stock
   `used_quantity` from that relaxed solve becomes the
   `required_quantity` in the capped solution's
   `stock_requirements`.
3. `additional_quantity_needed = required_quantity -
   available_quantity` (saturating).

The capped-solve layouts and the relaxed `stock_requirements` are
returned together in a single `OneDSolution`, so downstream callers
can see both the feasible cut list and the procurement gap in one
trip. The relaxed pass is skipped when no stock has an inventory cap —
the `stock_requirements` then mirror actual usage.

Metrics for the relaxed re-solve are *not* returned; the metrics block
always reflects the primary (capped) solve. The relaxed path adds one
diagnostic note:
`"stock requirements estimated from a relaxed-inventory auto solve"`.

## Options

Every option inherited from the underlying algorithms applies:

- From [local search](local-search.md): `multistart_runs`,
  `improvement_rounds`, `seed`.
- From [column generation](column-generation.md):
  `column_generation_rounds`, `exact_pattern_limit`,
  `auto_exact_max_types`, `auto_exact_max_quantity`.

`OneDOptions::default()` is equivalent to
`OneDOptions { algorithm: OneDAlgorithm::Auto, ..Default::default() }`.

## Behavior summary

| Instance shape | What Auto runs | Returns |
| --- | --- | --- |
| Single stock with a successful repeated-order shortcut | Pattern pricing and residual search | Certified minimum count, before the remaining branches below |
| Large, multi-stock | FFD + BFD + local | Best of the three heuristics |
| Small, multi-stock | FFD + BFD + local | Exact gate skipped (multi-stock rejected) |
| Small, single-stock, uncapped, ≤ gate thresholds | FFD + BFD + local + exact | The better of (best heuristic, exact result), with a proof if `exact = true` |
| Small, single-stock, **capped** | FFD + BFD + local | Exact gate skipped (capped inventory) |
| Infeasible (some cut > every stock's usable length) | Returns `BinPackingError::Infeasible1D` without running any algorithm | (error) |

## When to use it

- As the **default**. `OneDOptions::default().algorithm` is Auto
  precisely because Auto is safe across all instance shapes and
  escalates to the exact backend automatically when the instance is
  small enough to benefit.
- When you want **the best answer in the configured Auto portfolio** without
  having to manually pick an algorithm.
- When you want **optimality proofs on small instances** without
  writing gate logic yourself — Auto applies the exact gate for you.

## When to bypass it

- When you know **you don't need the exact backend** and want to skip
  the LP cost on medium instances where Auto would try and reject it.
  Call `LocalSearch` directly.
- When you want less work than the Auto portfolio. Select a particular
  heuristic to omit LP/pattern search, and enforce any application runtime
  deadline outside the synchronous solver.

## Rust entry point

```rust
use bin_packing::one_d::{OneDOptions, OneDProblem, solve_1d};

// Auto is the default algorithm.
let solution = solve_1d(problem, OneDOptions::default())?;

// If you want to tune the escalation thresholds:
let solution = solve_1d(
    problem,
    OneDOptions {
        auto_exact_max_types: 20,
        auto_exact_max_quantity: 200,
        seed: Some(42),
        ..Default::default()
    },
)?;
```

Source: [`crates/bin-packing/src/one_d/mod.rs`](../../crates/bin-packing/src/one_d/mod.rs)
(see `solve_1d`, `solve_auto`, `estimate_required_stock_counts`).

Effective option defaults are recorded in the [generated reference](../reference.md).
