# Multistart Local Search (`local_search`)

`OneDAlgorithm::LocalSearch` — a randomized multistart construction with a
bin-elimination repair pass. Seeds from both [FFD](first-fit-decreasing.md)
and [BFD](best-fit-decreasing.md), then runs `multistart_runs` restarts on
jittered piece orderings, and attempts to eliminate the lightest bins by
redistributing their contents. Reproducible under `OneDOptions.seed`.

## Mechanism

### Phase 1 — baseline

1. Expand demands into `baseline_pieces`, sorted descending.
2. Run FFD against `baseline_pieces`, producing a baseline solution.
3. If a single-stock FFD layout places every cut and meets the
   [material bound](column-generation.md#pattern-model), return it with
   `exact = true`. Try the repair below if there is a gap. A successful
   repair that meets the bound also ends the search. Otherwise run BFD.
4. Keep whichever baseline is better under the 1D comparator (see
   [overview](README.md#solution-ranking)). Record whether FFD or BFD won
   in a persistent `"started from ..."` note.

### Two-bar repair

First fit can leave one short cut on an extra bar even when the order
fits. With usable length 7 and kerf 1, the cuts 3, 2, 2, 1, 1, 1 fit as
(3, 1, 1) and (2, 2, 1). First fit starts with (3, 2), then (2, 1, 1),
leaving one cut. Shifting that cut alone cannot fix the packing.

For a single stock type, combine the last bar with two earlier bars.
When stock runs out, try all outstanding cuts in place of the last bar.
Pad every cut and the usable capacity by one kerf. If the combined load
is T and the padded capacity is C, one subset must weigh between T − C
and C inclusive. Its complement then fits on the second bar.
[Lean proves both directions](../../proofs/Optimality.lean) assuming the
two lists together are a permutation of the original cuts.

The [bounded search](../../crates/bin-packing/src/one_d/exchange.rs) fixes
a longest cut on the first bar by symmetry, skips equivalent lengths
and keeps a bit for each chosen cut. It considers at most 24 cuts at
a time. A shared budget of 4,096 bar-pair and subset trials limits all
rounds combined, regardless of the numeric stock length. A failed
search keeps the previous layout and leaves the count open.

### Phase 2 — multistart improvement loop

For `run in 0..multistart_runs.max(1)`:

1. **Perturb the piece order.** `perturb_piece_order` does three things:
   1. Shuffle the piece list uniformly.
   2. Re-sort descending. This restores the decreasing-size prior that
      makes construction heuristics work, but on a freshly shuffled tie
      ordering — two pieces of identical length can now end up in either
      order, whereas the raw baseline always uses `demand_index` as the
      tiebreaker.
   3. Do `max(n / 4, 1)` random swaps between piece pairs whose lengths
      differ by at most `5`. This injects near-miss reorderings that a
      pure shuffle-then-sort wouldn't produce.
2. **Pack** the perturbed order with best-fit on even runs and first-fit
   on odd runs, alternating between the two placement strategies. This
   turns the single `run` index into two independent trajectories.
3. If the packing placed every piece (no inventory-induced overflow),
   run the **bin-elimination repair pass** (see Phase 3).
4. Compare the candidate against the running best under the 1D comparator.
   If it improves, swap it in and record an `"accepted improved run N"`
   note.

### Phase 3 — bin-elimination repair

`eliminate_bins` runs up to `improvement_rounds` rounds. Each round:

1. Compute the room on each bar after reserving the next kerf. Skip any
   donor with a cut longer than the largest available space.
2. Try the remaining donors in ascending order of cut count, breaking
   ties by their original position. For each trial, simulate best-fit
   placement of the largest cuts first on a copy of the free lengths.
   Each accepted cut reserves the receiving bar's next kerf.
3. Only when every cut has a destination, move those cuts and remove
   the empty bar. Preserve the order of the other bars.

A round with no successful elimination ends the repair.

## Randomness and reproducibility

- The RNG is `rand::rngs::SmallRng`.
- `OneDOptions.seed = Some(u64)` is plumbed through `seeded_rng`.
- `OneDOptions.seed = None` falls back to the fixed constant
  `0x4249_4E50_4143_4B30` (ASCII `"BINPACK0"`), so every run is still
  reproducible across processes — the no-seed path is *defaulted*, not
  *nondeterministic*.
- Identical `(problem, options, seed)` triples produce bit-identical
  output.

## Complexity

- **Time**: O(`multistart_runs.max(1)` × `n²`) for the construction phase,
  plus O(`multistart_runs.max(1)` × `improvement_rounds` × n²) worst case
  for the repair pass. In practice the repair loop converges quickly because
  most eliminations become infeasible after two or three passes.
- **Space** is O(n) per restart. Trial storage holds lengths and indices.

## Ranking and solution fields

- `OneDSolution.algorithm = "local_search"`
- When FFD or the two-bar repair attains the material bound, `exact = true`, `lower_bound`
  equals the bar count and `metrics.iterations = 1`.
- Otherwise `exact = false`, `lower_bound = None` and
  `metrics.iterations = multistart_runs.max(1) + 2`, including both baselines.
- `metrics.notes` identifies the baseline, the reason for any early
  return and each restart that improved the solution.
- Layouts sorted by utilization descending, unplaced cuts sorted by
  length descending.

## Options that matter

- **`multistart_runs`** — number of perturbed restarts.
- **`improvement_rounds`** — upper bound on
  two-bar repair rounds and, separately, bin-elimination passes per
  successful restart. Zero disables both repairs.
- **`seed`** — optional `u64` for reproducible output.

## When to use it

- When you want **better packing than FFD / BFD** without paying the
  setup cost of the exact backend. Measure gains on the target workload.
- When you want **reproducible nondeterminism** — pass a `seed` and you
  get reproducible output within the same backend/toolchain, but different seeds can recover different
  local optima that a pure-greedy approach would miss.
- On **moderately large instances** (100–10,000 pieces). The algorithm
  scales smoothly with `multistart_runs` so you can tune the time budget.

## When to avoid it

- On **tiny instances** (≤ 30 pieces with ≤ 10 distinct types) where
  [column generation](column-generation.md) can prove optimality
  outright.
- On **huge instances** (`n > 100,000`) where even
  `multistart_runs.max(1) × n²` is prohibitive. Drop to raw
  [FFD](first-fit-decreasing.md) or
  [BFD](best-fit-decreasing.md) and call them directly.

## Rust entry point

```rust
use bin_packing::one_d::{OneDAlgorithm, OneDOptions, OneDProblem, solve_1d};

let solution = solve_1d(
    problem,
    OneDOptions {
        algorithm: OneDAlgorithm::LocalSearch,
        multistart_runs: 32,
        improvement_rounds: 50,
        seed: Some(42),
        ..Default::default()
    },
)?;
```

Source: [`crates/bin-packing/src/one_d/heuristics.rs`](../../crates/bin-packing/src/one_d/heuristics.rs)
(see `solve_local_search`, `perturb_piece_order`, `eliminate_bins`,
`plan_reinsertion`).

Effective option defaults are recorded in the [generated reference](../reference.md).
