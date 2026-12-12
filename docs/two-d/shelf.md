# Shelf family (NFDH / FFDH / BFDH)

The shelf family packs items into horizontal "shelves" — rows of fixed
height determined by the tallest item placed on them. Items are sorted by
height descending and placed onto shelves from left to right; when a
shelf fills up, a new shelf is opened below the current stack of shelves. The
resulting layout is always guillotine-compatible: each shelf corresponds
to a horizontal cut across the sheet, and items inside a shelf are
separated by vertical cuts.

All three shelf variants share the same packing mechanics. They differ
**only in which shelf is considered when placing the next item**:
Next-Fit, First-Fit, or Best-Fit. The common "Decreasing Height" prefix
refers to the item-sort order, which is identical across the three.

Reference: Coffman, Garey, Johnson, and Tarjan, *Performance Bounds for
Level-Oriented Two-Dimensional Packing Algorithms* (1980). The original
formal analysis of NFDH and FFDH, followed by the BFDH variant in the
subsequent literature.

## Common mechanism

1. **Expand and sort items** by declared height descending, with area as a
   tiebreaker and width as the third key. Area widens to `u64` before
   multiplying.
2. **Try an existing shelf.** Place the item after the last item in a
   compatible row, leaving one kerf between them.
3. **Try a new shelf.** If no row accepts the item, try starting a row
   on an open sheet. Leave one kerf below the preceding row. The first
   item sets the height of the new row in its chosen orientation.
4. **Try a fresh sheet.** The [new-sheet rule](#new-sheet-selection)
   selects available stock and starts its first row at the origin. If no
   suitable stock remains, add the item to `unplaced`.

**All three variants check the shelf structure** on every sheet. The
solver verifies row and placement bounds and the required kerf gaps before
setting `TwoDSolution.guillotine`. Verified BFDH and FFDH layouts can
compete in the [through-cut ensemble](auto.md#guillotine-required-ensemble-guillotine_required--true).

## Shelf acceptance

A part in an allowed orientation must fit the row height. It must also
satisfy `used_width + kerf + part_width ≤ effective_sheet_width` when the
row already has an item. The first part in a row pays no leading gap.

When multiple orientations satisfy both checks, the orientation
producing the smaller `remaining_width` after placement wins, with
height as a tiebreaker.

## Variants

### `next_fit_decreasing_height` — NFDH

**Existing-shelf selector:** only the **most recently opened shelf on
the most recently opened sheet** is a candidate. Once a new shelf is
opened, the previous shelf is closed forever — no item is ever placed
on it again, even if it had room.

**New-shelf selector:** only the most recently opened sheet is
eligible to receive a new shelf. When that sheet runs out of vertical
space, NFDH opens a fresh sheet and the current-shelf pointer moves
again.

NFDH checks only the current shelf. Closing earlier rows can leave
usable space behind.

**Output algorithm name:** `"next_fit_decreasing_height"`.

### `first_fit_decreasing_height` — FFDH

**Existing-shelf selector:** scan every open shelf on every open sheet
in creation order. Place the item on the **first** shelf that accepts
it.

**New-shelf selector:** if no existing shelf accepts the item, scan
open sheets and pick the first one that has enough remaining vertical
space to host a new shelf at the item's height.

FFDH can reuse a shelf that NFDH closed earlier. The extra scan may
improve utilization. Either method can win on an individual order.

**Output algorithm name:** `"first_fit_decreasing_height"`.

### `best_fit_decreasing_height` — BFDH

**Existing-shelf selector:** collect every shelf across every sheet
that accepts the item in some orientation, then pick the one with
**smallest `remaining_width`** after placement. Ties favor the shorter oriented
part, then earlier sheet and shelf indices.

**New-shelf selector:** among open sheets eligible for a new shelf,
pick the one that would leave the smallest `remaining_width` after
the new shelf is placed.

BFDH prioritizes filling each row across its width. A shorter part can
leave space above it that the row cannot reuse. The unrestricted
fallback includes BFDH. The through-cut fallback also includes FFDH.

**Output algorithm name:** `"best_fit_decreasing_height"`.

## New-sheet selection

For mixed stock, the solver projects how many of the remaining parts each
available sheet and orientation could take using a shelf layout. It prefers
more placements, then less unused area after the first item, lower cost,
and earlier stock order. With one stock type the projection is skipped.
Area uses the effective sheet dimensions and `u64` arithmetic.

## Complexity

Sorting n parts costs O(n log n). NFDH checks one existing shelf. FFDH
can stop at the first fit and BFDH can scan all shelves. After a placement
on an existing shelf, updating the sheet's maximum remaining width can
also scan its rows. Single-stock placement takes at most O(n × S) time
for S shelves, plus the final structural check. Mixed stock adds the cost
of projections when opening sheets. Storage is O(n + S) for parts and
shelves, plus stock counters.

## Output

- `TwoDSolution.algorithm` = `"next_fit_decreasing_height"`,
  `"first_fit_decreasing_height"`, or `"best_fit_decreasing_height"`.
- `guillotine = true` when every sheet passes the structural check.
- `metrics.iterations = 1`, `metrics.explored_states = n`.
- `notes = ["decreasing-height shelf packing heuristic"]`.

## When to use the shelf family

- When you want a simple row-based baseline for large orders.
- When items are **strongly sorted by height** — NFDH and FFDH shine
  when the first few items define a tall shelf and subsequent items
  fit comfortably under the resulting row.
- When **guillotine compatibility is required** and a row layout suits
  the stock. Cut the shelves horizontally, separate each row into columns,
  then trim individual pieces to height as needed.

## When to avoid it

- When **item heights are highly variable**. A single tall item at
  the start of a shelf leaves unused vertical space around every subsequent
  shorter item in that shelf. MaxRects and Guillotine beam search will pack
  significantly denser on non-uniform-height workloads.
- When you need **the tightest possible packing** and are willing to
  trade time. The shelf family has strictly weaker approximation
  guarantees than MaxRects and the Guillotine family.

## Rust entry point

```rust
use bin_packing::two_d::{TwoDAlgorithm, TwoDOptions, TwoDProblem, solve_2d};

let solution = solve_2d(
    problem,
    TwoDOptions {
        algorithm: TwoDAlgorithm::BestFitDecreasingHeight,
        ..Default::default()
    },
)?;
assert!(solution.guillotine);
```

All three variants:

- `TwoDAlgorithm::NextFitDecreasingHeight` → `next_fit_decreasing_height`
- `TwoDAlgorithm::FirstFitDecreasingHeight` → `first_fit_decreasing_height`
- `TwoDAlgorithm::BestFitDecreasingHeight` → `best_fit_decreasing_height`

Source: [`crates/bin-packing/src/two_d/shelf.rs`](../../crates/bin-packing/src/two_d/shelf.rs)
(see `solve_nfdh`, `solve_ffdh`, `solve_bfdh`, `ShelfStrategy`,
`choose_existing_shelf`, `choose_new_shelf`, `compare_existing_candidates`).

Effective option defaults are recorded in the [generated reference](../reference.md).
