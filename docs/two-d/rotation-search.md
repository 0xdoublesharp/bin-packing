# Rotation Search (`rotation_search`)

`TwoDAlgorithm::RotationSearch` — an exhaustive (or sampled) rotation
assignment search over rotatable demand types. Enumerates all 2^k
rotation assignments for k rotatable demand types, or samples
`max(multistart_runs, 1)` random assignments when k exceeds
`min(auto_rotation_search_max_types, 16)`. Each assignment fixes rotations and
packs via [MaxRects Best-Area-Fit](max-rects.md#max_rects--best-area-fit-baf).
Reproducible under `TwoDOptions.seed`.

## Mechanism

1. **Identify rotatable demand types.** A demand type is rotatable when
   `can_rotate == true` AND `width != height` (square items gain nothing
   from rotation). Let k = the number of such types.
2. **Choose enumeration mode:**
   - If `k <= auto_rotation_search_max_types` and
     `k <= 16` (a hard ceiling even if the option is raised), enumerate all 2^k rotation assignments exhaustively.
   - Otherwise, sample `max(multistart_runs, 1)` random assignments.
3. **For each rotation assignment** (a bitmask over the k types):
   1. **Apply the rotation mask.** For each rotatable type, bit `i = 1`
      means fix that row's copies to the rotated orientation; bit `i = 0`
      fixes the original orientation. Original dimensions and `can_rotate`
      permissions remain available for output readback; a private
      `fixed_rotation` override controls placement.
   2. **Sort items** by area descending (the standard MaxRects baseline).
   3. **Run MaxRects Best-Area-Fit** on the fixed-orientation item list.
4. **Return the best candidate** under the 2D solution comparator.
   `metrics.notes` records whether the search was exhaustive or sampled,
   plus the size of the assignment space or the number of samples.

## Sharing work across assignments

Rotation preserves area and longest side, so the stable MaxRects sort puts
the rows in the same order for every assignment. Exhaustive search can
branch when it reaches a rotatable row and share everything packed so far.
For a run of identical parts, a heap ranks sheets by fit and sheet index.
After a placement only the winning sheet needs a new score. The search
caches each sheet's best move, including failed fits, and the geometry
that results from applying it.

Once no existing sheet can take the next copy, every new sheet follows
the same sequence of moves until the row runs out. The solver fills one
new sheet, repeats its state for each identical full run and follows
parent links back to the prefix needed for the last partial sheet.
The copies still occupy separate sheet slots, so later rows can change
them independently and the original sheet-index tie order is preserved.

This path requires one stock type, enough inventory for one sheet per
piece, 3–16 rotatable rows, at most 32 rows and at most 4,096 pieces.
With that inventory a complete assignment exists. The search skips
orientations that exceed physical stock dimensions and branches that
would open more sheets than the best complete layout. Equal counts still
compete on waste and both reusable offcut metrics. The earliest mask wins
an exact tie. An ordinary MaxRects run recreates its full output.

With zero kerf, any empty rectangle lies inside at least one MaxRects
free rectangle. Splitting preserves it in a child on a separating side,
and containment pruning preserves it inside the larger rectangle.
Equal sheet counts fix waste, so the search can skip detailed offcut
scoring when every free rectangle is strictly smaller than the incumbent's
largest usable drop. Equal areas still require the full comparison.

The cache starts releasing completed branches above 4,096 nodes or
262,144 geometry entries. The active path can add up to one node per
piece. If retaining the geometry would exceed 524,288 entries, or if
aggregate waste or cost might overflow, the ordinary batch sweep takes
over. Other stock configurations also use that sweep. The tree runs
sequentially. With multiple Rayon workers, the solver keeps the parallel
sweep if more than half the pieces occur at or after the last rotation
decision and their total order area fits within one sheet's area.

## Why rotation assignment matters

Deterministic MaxRects with `can_rotate = true` evaluates both
orientations per item per candidate placement. This greedy per-item
choice is locally optimal but globally short-sighted: committing one
item to a rotated orientation early may cascade into worse free-rect
splits for all subsequent items.

Rotation search separates the rotation decision from the placement
decision. By fixing each instance's private rotation override up front,
the packer sees one orientation per instance while preserving its original
source dimensions and rotation permission. Searching across all 2^k assignments (or a large random sample)
explores the global rotation landscape that greedy per-placement
rotation cannot reach.

## Exhaustive vs sampled mode

- **Exhaustive** (`k <= min(auto_rotation_search_max_types, 16)`):
  covers every possible combination. For k = 16 this is 65,536
  assignments. Selects the best assignment
  among these per-type fixed-orientation BAF constructions. This does not
  enumerate arbitrary layouts or mixed orientations within a repeated row.
- **Sampled** (above the effective exhaustive threshold): generates
  `max(multistart_runs, 1)` random masks via `SmallRng` seeded from
  `options.seed` (or a fixed constant). With one stock type and enough
  inventory for one sheet per part, the solver fixes each row that fits
  in only one physical orientation. All other bits keep their seeded
  values. Sampling does not guarantee optimality.

## Options

- **`auto_rotation_search_max_types`** — threshold for
  exhaustive vs sampled mode, capped at 16. [Auto](auto.md) includes
  rotation search regardless of whether assignments are exhaustive or sampled.
- **`multistart_runs`** — number of random samples in
  sampled mode. Ignored in exhaustive mode.
- **`seed`** — `Option<u64>`. Used in sampled mode to seed the RNG.
  `None` falls back to the built-in constant `0x524F_5441_5445_5253`;
  `Some(s)` makes the run fully reproducible across processes.

## Complexity

- **Exhaustive mode:** up to 2^k assignments for k rotatable demand
  types. Sharing prefixes reduces repeated work, but the worst case
  still grows exponentially in k.
- **Sampled mode:** O(max(multistart_runs, 1) × n²). Linear in the sample
  count.
- **Space:** at most 32 completed trial results are retained per ordered
  batch. Trial geometry/free-space storage depends on its MaxRects construction.
  Parallel batches retain deterministic first-seen tie and error ordering.

## Output

- `TwoDSolution.algorithm = "rotation_search"`.
- `guillotine = false` — MaxRects BAF does not produce
  guillotine-compatible layouts.
- `metrics.notes` contains the mode description and the exhaustive
  assignment space size or sample count.

## When to use it

- When your workload has **many rotatable rectangular items** and you
  suspect that the greedy per-placement rotation choice is suboptimal.
- When you want to **explore the rotation landscape** more thoroughly
  than MaxRects or MultiStart can on their own.
- As part of **Auto**, which includes rotation search in its default
  ensemble.

## When to avoid it

- When your workload has **few or no rotatable items** — the search
  space is trivial and rotation search reduces to a single MaxRects run.
- When **all items are square** — rotation has no effect and the search
  degenerates.
- When you need **guillotine cuts**. Use [Auto](auto.md) with
  `guillotine_required = true` or call a [Guillotine](guillotine.md)
  variant directly.
- When you need **the absolute fastest path**. Call MaxRects BAF
  directly.

## Rust entry point

```rust
use bin_packing::two_d::{TwoDAlgorithm, TwoDOptions, TwoDProblem, solve_2d};

let solution = solve_2d(
    problem,
    TwoDOptions {
        algorithm: TwoDAlgorithm::RotationSearch,
        auto_rotation_search_max_types: 16,
        seed: Some(42),
        ..Default::default()
    },
)?;
```

Source: [`crates/bin-packing/src/two_d/rotation_search.rs`](../../crates/bin-packing/src/two_d/rotation_search.rs)
(see `solve_rotation_search`, `apply_rotation_mask`, `rotatable_demand_indices`).

Effective option defaults are recorded in the [generated reference](../reference.md).
