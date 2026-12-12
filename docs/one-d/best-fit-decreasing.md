# Best-Fit Decreasing (`best_fit_decreasing`)

`OneDAlgorithm::BestFitDecreasing` — the same decreasing-length construction
as [FFD](first-fit-decreasing.md), but instead of scanning bins in creation
order it picks the bin that leaves the smallest remaining gap after
placement. The order and the bar selection are deterministic.

## Mechanism

1. Expand `demands` into a flat list of `n` piece instances.
2. **Sort pieces by length, descending** (same as FFD).
3. For each piece in that order:
   1. Among open bars where the piece fits, pick the bar minimizing
      `(remaining_after_placement, stock.cost)`. The cost tiebreaker lets
      BFD prefer filling a cheaper bin when two bins would leave the same
      residual.
   2. If no bin fits, open a fresh bin via `choose_new_stock` (same
      multi-stock comparator as FFD — see
      [overview](README.md#multi-stock-selection)).
   3. If no fresh bin can be opened either, append to `unplaced`.

The returned `OneDSolution.metrics.iterations` is `1` and the `notes`
vector contains one line:
`"deterministic best-fit-decreasing construction"`.

## How it differs from FFD

FFD picks the first bar that fits. BFD picks the bar with the least
remaining room after placement. Which uses fewer bars depends on the
order. With a single stock type and identical cuts, both make the
same choices.

BFD is also the seed that [local search](local-search.md) often starts
from — the local search compares the FFD and BFD constructions up front
and keeps whichever baseline is better before beginning its improvement
loop.

## Complexity

Single-stock orders of at least 128 cuts take O(n log n) time and O(n)
space. The index sorts open bars by usable room after the next kerf,
then by bar number. A lower-bound lookup for the cut length returns the
tightest fit and preserves the earliest bar on ties. Smaller and multi-stock
orders scan all open bars, plus any projection work for new stock.

## Ranking and solution fields

- `OneDSolution.algorithm = "best_fit_decreasing"`
- `exact = false`, `lower_bound = None`
- `metrics.iterations = 1`, all other metric counters `0`
- Layouts sorted by utilization descending, unplaced cuts sorted by length
  descending.

## When to use it

- To compare a deterministic tightest-fit baseline with FFD.
- When the workload is **dominated by pairs of mid-sized cuts** — BFD
  aggressively collects two-piece bins, which is often the shape that
  wastes the most capacity under FFD.
- As a **baseline for diagnosing local search regressions** — if local
  search is not producing a better solution than raw BFD, something is
  wrong with the improvement loop.

## When to avoid it

- When you have **very few distinct sizes** and a large quantity — the
  first-fit bin found is always a tight fit because every piece is the
  same size, so FFD and BFD produce identical output and FFD is a tiny
  bit faster.
- When you want **proven optimality** on a small instance. Use
  [column generation](column-generation.md) or [Auto](auto.md).

## Rust entry point

```rust
use bin_packing::one_d::{OneDAlgorithm, OneDOptions, OneDProblem, solve_1d};

let solution = solve_1d(
    problem,
    OneDOptions {
        algorithm: OneDAlgorithm::BestFitDecreasing,
        ..Default::default()
    },
)?;
```

Source: [`crates/bin-packing/src/one_d/heuristics.rs`](../../crates/bin-packing/src/one_d/heuristics.rs)
(see `solve_bfd`, `pack_ordered`, `choose_existing_bin` — the
`PlacementStrategy::BestFit` arm is what distinguishes BFD from FFD).

Effective option defaults are recorded in the [generated reference](../reference.md).
