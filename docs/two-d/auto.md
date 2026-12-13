# Default sheet solver (`auto`)

The default solver looks for a layout whose quality can be proven directly.
If the proof covers only the sheet count, it compares that layout with
the ensemble using the [ordinary ranking](#ranking). To stop on a minimum
sheet count alone, use [adaptive packing](adaptive.md).

## Geometric shortcuts

These constructions apply to a single stock type. Their output names are
diagnostic labels, not input algorithm selectors. For a gap of `k`, pad
every part and the effective sheet by `k` on the right and bottom. Two
disjoint padded rectangles have the required separation on at least one
axis. Removing the padding leaves the factory edges free.

### Repeated rectangles (`regular_bands`)

For one demand, a horizontal band can hold either a row of unrotated
parts or a row of rotated parts. For padded sheet height `H`, let the
two row heights be `p,q` and the counts per row be `u,v`. The best mix
maximizes

```text
u x + v floor((H − p x) / q),   0 ≤ x ≤ floor(H / p).
```

The expression is linear between jumps of the floor. Its maximum on a
plateau occurs at an endpoint. Index those endpoints by jump number and
reduce the new slope modulo the divisor, as in the Euclidean algorithm.
This takes logarithmic arithmetic work rather than one trial per row.
The same calculation handles columns and finds the longest attainable
sum of padded sides on each axis.

Those two longest sums bound the capacity of any layout, including one
that interlocks. Keep each pair's original separating order on one axis.
Compact along these orders. Every new endpoint is a sum of padded side
lengths and every pair remains separated. The product of the longest
sums divided by padded part area, rounded down, is thus an upper bound
on parts per sheet. If the bands achieve the resulting lower bound on
sheets, their count is optimal. With only one fitting orientation the
grid reaches its exact per-sheet capacity.

When rotations leave a gap between these counts, Auto applies the
[Barnes pallet-loading bound](https://www.sciencedirect.com/science/article/pii/S0377221700001636)
to the compacted padded sheet. For each padded side `p`, take remainders
`x = width % p` and `y = height % p`. At least
`min(x*y, (p-x)*(p-y))` cells must remain empty. The solver deducts
the larger of the two waste estimates before dividing by the padded
part area. A 6 × 6 sheet fits eight rotatable 4 × 1 bars. Area alone
allows nine, but the period of four forces four empty cells.

A complete fill settles the offcut ranking. Otherwise, for unclipped
parts, concentrating waste on the final sheet bounds both the largest
offcut and the sum of squared offcut areas. Auto returns early only if
the layout reaches those bounds. Bands are guillotine-compatible.

### Dense layouts (`contour`)

**Split Contour** searches for a one-sheet layout. Before placing a piece,
it splits the open space below and beside it to estimate unavoidable waste.
When this layout wins, the solution reports `algorithm = "contour"`.

Auto tries this search for 2–24 pieces using between 7/8 and all of one
padded sheet, without edge relief. It tracks the remaining region as a
histogram and divides each axis by the common divisor of its allowed
lengths.
At the highest open point, a perfect tiling must put a corner at the
left edge of that open run. With spare area, the solver can also discard
a gap up to the next neighboring level, charging it against that area.

Each remaining piece may contribute zero or one of its legal side lengths
to a line through the opening. Two 128-bit masks track these sums, one per
axis. When both normalized dimensions are below 128, zero-filled shifts
retain every sum that could fit. On larger sheets cyclic shifts store the
sums modulo 128. Either way, each update reads the old mask for both
orientations, so a piece contributes at most once.

For a segment of length `L`, find the smallest nonnegative `d` for which
`L − d` has a set bit. This bounds the empty length from below. For example,
widths 71, 73, and 74 can cover at most 74 units of a 90-unit gap. The
exact mask detects 16 units of waste. A cyclic mask also sees the sum
218 at bit 90, so it gives a safe but weaker bound of zero.

Multiply these deficits by the widths of the vertical strips. A monotone
stack computes the corresponding sum for connected horizontal intervals
in one pass over the histogram. The larger sum bounds the empty area.
Adding them could count the same hole twice. A bound above the remaining
spare area eliminates the whole partial layout.

Before making a placement, Auto can combine the directions by splitting
the open run into disjoint columns. Suppose the run is `W × H`, its right
neighbor has height `R` (zero at the edge), and the proposed top-left
tile measures `w × h`. Write `dx` and `dy` for the two deficits above.
Keep the vertical charges outside the run and add

```text
w · dy(H − h) + max((W − w) · dy(H), min(h, H − R) · dx(W − w))
```

The first term counts holes below the tile. To its right, the tile and
the next step isolate a strip of rows. Their holes can overlap those
found by the right columns, so only the larger charge counts. For example,
placing a 3 × 3 square in a 5 × 5 corner with only 3-unit lengths
available gives a lower bound of 10 from either direction alone. Splitting
gives 6 below plus 6 to the right. The check takes constant time per
candidate using the masks already computed for the open region.

The first sweep visits at most `4n` states, including failures. Each
unfinished piece needs at least one visit, so branches that cannot finish
within the budget stop early. If there is spare area and the first sweep
fails beyond the root, a perpendicular sweep gets at most `2n` more states.
It breaks contact ties by preferring less projected waste, then larger area.
An interior gap in one direction can become a single removable step in
the other. Swapping axes for the sweep preserves each piece's rotation rules.
The construction costs O(n² log n) time with O(n²) temporary storage.
A successful one-sheet layout proves the minimum count. Failure leaves
the ensemble available. A cut-tree check on the padded footprints
determines guillotine compatibility. For a perfect padded tiling,
no empty square has side greater than the kerf. With zero kerf or a
larger minimum offcut side, all offcut scores are therefore zero. With
positive kerf and the default offcut threshold, Auto still compares
the contour layout with the ensemble.

The corner construction builds on [Huang and Korf's work on perfect
packing and subset sums](https://arxiv.org/abs/1402.0557). The bounded
residue and area tests here use no coordinate-sized grid.
[Lean proves the histogram and split bounds](../../proofs/Contour.lean)
for normalized, disjoint placements satisfying the free-space and boundary
conditions. The visit limit and placement order remain heuristic.

### Joining parts into full sheets (`slicing_cover`)

Auto divides the total padded part area by the padded sheet area and
rounds up. A complete layout using exactly that many sheets proves the
minimum count. The search considers a single stock type without edge
relief and uses each part in its supplied orientation.

First divide the quantities and target sheet count by their common
divisor. The solver can repeat the resulting batch without splitting a
copy. Divide padded lengths by the common divisor on each axis. Factor
the average area per sheet on this grid and try the widest fitting
rectangle, allowing unused material beyond the rectangle.

On grids up to 256 × 256 with at most 128 copies per batch, two bit
masks identify complementary lengths that can meet along a straight
cut. The solver works up from the pieces, then traces possible cuts
back down from the target. It expands only rectangles that could
participate in a full sheet. Each copy gets its own bit. Two rectangles
can join only when their copy sets are disjoint. The last step chooses
a set of sheets covering every copy exactly once, starting with the part
that has the fewest compatible sheets.

The search limits the number of cuts, pairs, stored layouts, and cover
choices. It also favors balanced cuts on larger jobs. A miss leaves the
ordinary search available, including any allowed rotations. A complete
cover with waste still competes on offcut quality. A zero-waste cover
settles the full ranking.

## Repeated parts on several sheets (`slicing_patterns`)

After either ensemble, Auto can use the same [slicing patterns](../three-d/auto.md#slicing-patterns)
as the box solver. It gives each padded rectangle and the padded sheet
depth one. Rotations keep that depth fixed, so every separating cut
projects to a horizontal or vertical cut. Removing padding restores
the physical dimensions and the required gap. For a valid padded
slicing tree, [Lean proves stock containment and pairwise clearance](../../proofs/Optimality.lean).
The cut planner separately reconstructs the cut sequence in the
regression test. The pattern search itself leaves optimality open.

Auto tries this on one stock type without edge relief, with 2–8 demand
rows and 16–4,096 parts. The shared catalogue limits still apply, including
a padded sheet area of at most 2⁴⁵ and at most 127 parts per sheet by
padded area. A count proof skips the attempt. The new layout must fit
the available stock, place every part and either resolve a shortage or
use fewer sheets. Existing ties keep their offcut ranking. The label
`slicing_patterns` identifies a winning layout in the output.

If through-cuts are optional, the full catalogue can also supply four
arms of a [pinwheel](../three-d/auto.md#interlocking-patterns). This can
place four 4 × 6 rectangles on a 10 × 10 sheet around a 2 × 2 hole.
A first through-cut would limit the same sheet to three rectangles.
The solver keeps the padding for blade clearance and reports this
construction as `interlocking_patterns` with `guillotine = false`.

## Nested strip packing (`strip_knapsack`)

Auto also tries building strips along either axis for 24–1,024 parts
on one stock type with at least two demand rows and no edge relief.
This is useful when parts have similar heights but many different widths.

1. Start a strip with the tallest remaining part. Search the next 32
   parts for a combination with high covered padded area within the
   remaining width. All of them are at most as tall as the anchor.
2. Start a sheet with the tallest remaining strip. Use the same subset
   algorithm to fill the remaining height with whole strips.
3. Repeat with the coordinate axes exchanged. This changes the cut
   direction and preserves grain. A part rotates only when its original
   orientation cannot fit and rotation is allowed.

Each subset uses a 32-bit mask and at most 257 table entries. Divide
large spans and fitting lengths by their common divisor first. If the
span still exceeds 256 units, round the available space down and each
required length up to fit the table. Try unselected parts again in
the true remaining space. The rounded search can miss combinations,
but every selected subset fits.
The solver replays original dimensions with the blade gap. Each sheet
has a slicing layout. Only a complete plan that saves a sheet or
resolves a shortage can replace the current result.

## Default ensemble (`guillotine_required = false`)

For more than 16 parts on one stock type without edge relief, the solver
starts with four MaxRects variants. Up to 256 parts, it can also try a
slicing tree and a best-fit shelf layout. If a complete layout still
exceeds the bound, it can try multistart and rotation search. It can
stop when any candidate proves a minimum sheet count.

On a complete layout of up to 128 parts that still exceeds the bound,
the solver can also try rebuilding a slicing layout if saving one sheet
would leave at most eight parts per sheet on average. The ordinary
ranking selects the winner. Through-cuts are optional here.

The unrestricted fallback evaluates up to eleven constructions in the
following tie-breaking order. It skips multistart when there are no
geometric ties to break, and rotation search when no part has two
distinct legal orientations. Either would repeat the first MaxRects run.

1. [`max_rects`](max-rects.md#max_rects--best-area-fit-baf) — Best-Area-Fit MaxRects. Seed the `best` slot.
2. [`max_rects_best_short_side_fit`](max-rects.md#max_rects_best_short_side_fit--best-short-side-fit-bssf) — BSSF MaxRects.
3. [`max_rects_best_long_side_fit`](max-rects.md#max_rects_best_long_side_fit--best-long-side-fit-blsf) — BLSF MaxRects.
4. [`max_rects_contact_point`](max-rects.md#max_rects_contact_point--contact-point) — Contact-point MaxRects.
5. [`skyline`](skyline.md#skyline--skyline-bottom-left) — Skyline Bottom-Left.
6. [`skyline_min_waste`](skyline.md#skyline_min_waste--skyline-minimum-waste) — Skyline Minimum-Waste.
7. [`best_fit_decreasing_height`](shelf.md#best_fit_decreasing_height--bfdh) — BFDH shelf.
8. [`guillotine_best_short_side_fit`](guillotine.md#guillotine_best_short_side_fit--bssf--beamboth) — Guillotine BSSF (beam-both).
9. [`guillotine_shorter_leftover_axis`](guillotine.md#guillotine_shorter_leftover_axis--baf--slas) — Guillotine BAF+SLAS.
10. [`multi_start`](multi-start.md) — Multistart MaxRects (honors `seed`).
11. [`rotation_search`](rotation-search.md) — Exhaustive or sampled rotation assignment search (honors `seed`).

The ensemble is deliberately curated to cover several failure modes:

- **MaxRects BAF** is the strongest general-purpose baseline.
- **BSSF** and **BLSF** bracket the workload by leftover-edge direction.
- **Contact-point** catches irregular workloads where the area-fit
  metrics don't produce tightly-hugging layouts.
- **Skyline and skyline-min-waste** catch workloads where a 1D-over-x
  representation outperforms 2D free-rect tracking.
- **BFDH** is the fast shelf baseline — a cheap safety net on simple
  workloads. Shelf layouts are structurally verified for two-stage kerfed
  guillotine cuttability in O(N log S) time and report `solution.guillotine = true`
  when valid.
- **Two Guillotine variants** extend the above with non-MaxRects
  geometry, often winning on workloads with many similar-size items.
- **MultiStart** gives the ensemble access to non-greedy BAF runs that
  explore the tie-ordering neighborhood.
- **RotationSearch** explores the global rotation assignment landscape,
  catching workloads where greedy per-placement rotation is suboptimal.

The unrestricted fallback omits the following variants. Some also run in
the through-cut ensemble.

- [`max_rects_bottom_left`](max-rects.md#max_rects_bottom_left--bottom-left-bl) — dominated by BAF / BSSF on bin count, kept for visualization purposes.
- [`guillotine`](guillotine.md#guillotine--best-area-fit--beamboth) (BAF+BeamBoth) — close to `guillotine_best_short_side_fit` in practice.
- [`guillotine_best_long_side_fit`](guillotine.md#guillotine_best_long_side_fit--blsf--beamboth), [`guillotine_longer_leftover_axis`](guillotine.md#guillotine_longer_leftover_axis--baf--llas), [`guillotine_min_area_split`](guillotine.md#guillotine_min_area_split--baf--minarea), [`guillotine_max_area_split`](guillotine.md#guillotine_max_area_split--baf--maxarea) — niche split heuristics; select explicitly if your workload needs them.
- [`next_fit_decreasing_height`](shelf.md#next_fit_decreasing_height--nfdh), [`first_fit_decreasing_height`](shelf.md#first_fit_decreasing_height--ffdh) — typically dominated by BFDH.

You can always bypass Auto and invoke these explicitly via
`TwoDAlgorithm::<Variant>`.

## Guillotine-required ensemble (`guillotine_required = true`)

For more than 16 parts on one stock type without edge relief, Auto
starts with a slicing tree, then tries two shelf methods and three
narrow beam searches while the count remains open. For other jobs the
fallback evaluates seven [Guillotine variants](guillotine.md) and two
shelf constructions. It keeps only verified through-cut layouts.

1. `guillotine` — BAF + BeamBoth.
2. `guillotine_best_short_side_fit` — BSSF + BeamBoth.
3. `guillotine_best_long_side_fit` — BLSF + BeamBoth.
4. `guillotine_shorter_leftover_axis` — BAF + SLAS.
5. `guillotine_longer_leftover_axis` — BAF + LLAS.
6. `guillotine_min_area_split` — BAF + MinArea.
7. `guillotine_max_area_split` — BAF + MaxArea.
8. `best_fit_decreasing_height` — BFDH shelf (kept when structurally verified guillotine).
9. `first_fit_decreasing_height` — FFDH shelf (kept when structurally verified guillotine).

Auto skips the MaxRects, Skyline, MultiStart, and RotationSearch families.
Repeated bands, slicing patterns, strips, and slicing trees are cuttable
by construction. A contour layout qualifies only if the cut-tree check
succeeds.

## Adaptive spaces and slicing-tree repair (`adaptive_spaces_2d`)

For a single stock type without edge kerf relief and 2–4,096 parts, the
solver can try to improve a layout that still exceeds the [sheet-count
bound](bounds.md). It removes and repacks groups of sheets, favoring
emptier ones. A complete layout can replace a partial result. To replace
a complete layout, the repair must save a sheet.

- **Through-cuts.** The solver can rebuild up to five sheets at a time.
  Each node of a slicing tree stores its occupied size `(w, h)` and the
  available room `(aw, ah)` allowed by the rest of the tree. A padded part
  `(pw, ph)` fits beside the node exactly when `w + pw <= aw && ph <= ah`.
  Exchanging axes gives the test for stacking it above the node.
  The [Lean model](../../proofs/Slack.lean) proves the test and shows that
  the tree yields a guillotine layout.
- **Unrestricted layouts.** With up to 400 demand rows, a skyline search
  tries both sheet directions and prioritizes parts stranded in earlier
  attempts. The solver can then rebuild up to three sheets at a time using
  MaxRects. It checks four coordinates together in a single `u128` word
  when their sizes permit it.

See [through-cut compatibility](README.md#guillotine_required-and-twodsolutionguillotine)
for the meaning of the `guillotine` flag.

## Ranking

Every candidate is compared against the current best via
`TwoDSolution::is_better_than`, which enforces the 2D lexicographic
comparator:

```
(unplaced.len(), sheet_count, total_waste_area, total_cost,
 Reverse(max_usable_drop_area), Reverse(total_sum_sq_usable_drop_areas))
```

See [2D overview — ranking](README.md#solution-ranking). The two
consolidation keys (drop area, sum-of-squares) only reorder candidates
that are already equal on every primary key. The comparator is stable:
if two candidates produce identical tuples, the earlier one in the
ensemble order wins.

## Options inherited from the ensemble members

- **`beam_width`** — passed to every Guillotine variant
  in the ensemble.
- **`multistart_runs`** — passed to `multi_start`. Not
  used by the single-run families.
- **`auto_rotation_search_max_types`** — passed to
  `rotation_search`; controls the exhaustive-vs-sampled threshold.
- **`seed`** controls multistart, sampled rotation search, and randomized
  repair moves. An omitted seed uses fixed internal defaults. The adaptive
  entry points use zero when the seed is omitted.

The `guillotine_required` flag is consumed directly by Auto itself to
route the dispatch path.

## Complexity

After the geometric checks, the general fallback tries up to eleven
constructions for unrestricted layouts or nine for through-cuts. The
single-stock paths above can stop sooner. With the `parallel` feature,
native multicore hosts can evaluate independent candidates concurrently.
WebAssembly evaluates them sequentially. Ensemble order breaks ties.

## When to use it

- As the **default**. `TwoDOptions::default().algorithm` is Auto.
  It compares eligible layouts and can stop at a proven sheet count
  on larger single-stock jobs. Offcut quality can still vary.
- When you want **the best answer in the configured Auto portfolio** without
  having to profile your workload against each variant.
- When you need **guillotine compatibility** — set
  `guillotine_required = true` and Auto restricts its fallback to the Guillotine
  ensemble for you.

## When to bypass it

- When you have **profiled your workload** and know a specific variant
  is consistently better. Measure the runtime saved on the actual workload.
- When you need a smaller search workload. A direct call to [Shelf BFDH](shelf.md)
  or a MaxRects variant avoids the ensemble. Neither selection gives an
  application-level wall-clock deadline; enforce that outside the solver.

## Rust entry point

```rust
use bin_packing::two_d::{TwoDOptions, TwoDProblem, solve_2d};

// Default: Auto is selected for you.
let solution = solve_2d(problem, TwoDOptions::default())?;

// Auto with guillotine-required mode:
let solution = solve_2d(
    problem,
    TwoDOptions {
        guillotine_required: true,
        seed: Some(42),
        ..Default::default()
    },
)?;
assert!(solution.guillotine);
```

Source: [`crates/bin-packing/src/two_d/mod.rs`](../../crates/bin-packing/src/two_d/mod.rs)
(see `solve_2d`, `solve_auto`, `solve_auto_guillotine`).

Effective option defaults are recorded in the [generated reference](../reference.md).
