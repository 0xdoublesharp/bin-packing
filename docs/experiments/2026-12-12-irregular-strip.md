# Two-sided polygon nesting on a strip

𝄪 Kite is a Rust experiment for a rectangular strip with one open dimension.
It improves the mixed polygon puzzle and often improves on 𝄪 Ibis, the v0.7.0
contact search. PackingSolver's tree search still uses less total length on
the broader sample, even with a short limit. Keep the [new method](../irregular.md#two-sided-strip-search)
opt-in.

## What changed

A placement usually changes only part of the exposed edge of a group. Represent
that edge as pairs of integer coordinates, one pair per transverse band. Keep
the two sides of a step separate. Build groups from both ends and index them
by their counts of each part. With 14 pieces, two groups of seven can meet
only if their counts add up to the original order.

For fixed opposing edges, the tightest join is the largest value of
`left(y) + right(y)`. Each band is linear, so checking both ends suffices.
With at most 32 bands this takes at most 64 additions per pair, independent
of how many vertices the original parts had. The expensive decision is which
groups to retain. The search favors small enclosed area and shallow notches,
and can discard an edge that would have fit a later part well.

[Skyline tree search](https://fontanf.github.io/packingsolver/internals/irregular/tree_search.html)
and [semi-discrete nesting](https://www.sciencedirect.com/science/article/pii/S0377221721008936)
are relevant prior work. This experiment evaluates a combination of two
directions, complementary counts, and piecewise linear edge matching.
It establishes neither priority nor a global optimum.

## One development case

The [public mixed input](https://github.com/fontanf/packingsolver/blob/8a311e8711b88ec99c167c614390bd06218ec6b8/data/irregular/tests/open_dimension_x_mixed_shapes.json)
has four L shapes, four triangles, three trapezoids, and three rectangles.
The fixed height is 20. All three methods placed all 14 pieces.

| Method | Length used | Material fill |
| --- | ---: | ---: |
| 𝄪 Ibis | 30.0000 | 71.83% |
| PackingSolver, 2 s limit | 24.8701 | 86.65% |
| 𝄪 Kite | 24.2007 | 89.05% |

𝄪 Kite used 19.3% less length than 𝄪 Ibis and 2.7% less than this PackingSolver
run. Its median solve time was 6.65 ms against 32.90 ms for 𝄪 Ibis. The area
bound is 431 / 20 = 21.55. We do not know how close a feasible layout can get
to that bound. The input guided development. The search consumes no reference
placements.

On the [earlier 24 cases](2026-10-28-irregular-comparison.md), the mixed job
improved and the other 23 primary scores tied 𝄪 Ibis. This regression set
uses the older 376b8d1 fixture selection. The mixed input has identical bytes
at both upstream commits. The new path returned
only three of those 24 results, including two simple open-dimension ties.

## 24 separate fabrication orders

The [generator](../../scripts/irregular-strip-fixtures.py) fixed 248 parts
across four orders each of gussets, tapered ribs, speaker baffles, brackets,
sockets, and signs before scoring. The orders vary allowed angles, stock
heights, and clearances. They are synthetic and are now regression cases.
Every measured result in the table places every part. The two Rust rows
and the tree search row come from the first corrected tree sweep. The
general search rows come from separate runs. Cutting off a non-anytime
search after 50 ms can interrupt work mid-pass. Use the dedicated tree
search as the fast comparison.

| Method | Total length (mm) ↓ | Median job (ms) ↓ | 𝄪 Kite wins / ties / losses |
| --- | ---: | ---: | ---: |
| 𝄪 Ibis | 13,603.0 | 39.24 | 14 / 8 / 2 |
| 𝄪 Kite, including five contact fallbacks | 12,396.6 | 7.07 | — |
| PackingSolver, general non-anytime search cut off at 50 ms | 17,291.9 | 56.07 | 23 / 0 / 1 |
| PackingSolver tree search, 50 ms limit | 10,821.5 | 10.63 | 5 / 4 / 15 |
| PackingSolver, 2 s limit | 10,354.0 | 2,000.11 | 0 / 4 / 20 |

Against 𝄪 Ibis, 𝄪 Kite saved 8.9% of total length. Weighting each length by
its actual stock height gives 8.6% less cropped area. Summing per-order median
times gives 326 ms versus 981 ms. Three ties came from the two-sided search
and five came from falling back to 𝄪 Ibis. Rib
order 08 grew from 878.28 to 1,025.33 mm (+16.7%) and sign order 23 grew by
0.6%. The exposed edge cannot represent a cavity behind it or a part inside
a hole. Three of the four bracket jobs fell back to contact search.

### A stronger fast comparison

With a queue of eight, PackingSolver's tree search used 12.7% less total
length than 𝄪 Kite. 𝄪 Kite was faster on the median job, but adding up the
individual job medians favored PackingSolver (290 ms versus 326 ms).
A second sweep produced the same lengths and rankings, with median times of
10.37 and 7.08 ms and sums of 291 and 325 ms, respectively. The smallest
𝄪 Kite win, order 17, was just 0.016 mm.

The independent checker initially rejected a PackingSolver result on order 02.
Nearly parallel edges caused cancellation in an intersection test, even though
their bounding boxes were disjoint. The checker now rejects impossible
intersections by bounding box and uses exact rational arithmetic near a zero
determinant. Both sweeps above include all 24 orders after the correction.

### Where to look next

- All four speaker baffle jobs tied on length. Their median times were
  7.15 ms for 𝄪 Kite, 13.16 ms for PackingSolver tree search, and 61.19 ms
  for 𝄪 Ibis. These orders include polygonal openings and braces.
- Brackets and sockets account for 1,084 of the 1,575 mm net gap to the fast
  tree search (69%). The four fallbacks in these two families account for
  929 mm. First investigate why the strip search misses those jobs. Then
  test whether reopening a deep notch at the join improves the remaining
  orders. Use fresh orders and real model slices to test any new approach.

## Checks and replay

The [Lean lemmas](../../proofs/Strip.lean) establish both the endpoint sum
for joining and the endpoint difference for sliding against a fixed profile.
They assume the profiles are given. They do not prove polygon conversion,
the Rust search, or optimality. The existing sloped-polygon certificate checker
also accepted the mixed 𝄪 Kite result and both Rust methods' 48 serialized
fabrication results. All chosen rotations on those orders were quarter turns
or multiples thereof. The Python checker independently reconstructs material,
spacing, counts, and extents from the original shapes for all solvers.

Measurements used one shared Apple Silicon host and three timed solves per
method and order. Rust alternated its two methods and started a new process
with one in-process warmup **before each measured solve**. Its release timer
includes cloning, solving, and internal validation. Both methods used a beam
of eight. 𝄪 Ibis allows 32,768 construction probes, 4,096 improvement probes,
and 128 translations per orientation and bin. 𝄪 Kite allows up to 4,096
retained fronts and 32 transverse bands.

PackingSolver [8a311e8](https://github.com/fontanf/packingsolver/commit/8a311e8711b88ec99c167c614390bd06218ec6b8)
ran in release mode with HiGHS and `not-anytime-sequential`. The reference
batch followed the Rust batch. Each order had a separate warmup process and
three fresh timed processes. Its timer can exceed the requested limit and
include work after the best result. Process startup and independent readback
are outside the internal timers. Rust benefits from a warm process, machine
load can vary between batches, and these budgets differ. These timings describe
the tested configurations. They cannot establish a general speed lead or
time to a common quality target.

Each row uses the median score and median internal time separately for each
order. Only the two-second run on order 13 varied in length (273.11, 273.11,
and 285.62 mm). All three results beat 𝄪 Kite on that job.

Build the `packingsolver_compare` example in release mode. Set `RUST` to its
path and `PEER` to the upstream `packingsolver_irregular` executable. Run the
following inside a compute job with `OUT` on Scratch and `SRC` pointing to
the upstream checkout. Pass `--baseline-binary` to use the v0.7.0 harness
instead of the current contact entry point.

```sh
python3 -B scripts/benchmark-irregular-strip.py --rust-binary "$RUST" \
  --packingsolver-binary "$PEER" --time-limit 0.05 --tree-queue 8 \
  --output "$OUT/tree.json"
python3 -B scripts/benchmark-irregular-strip.py --rust-binary "$RUST" \
  --packingsolver-binary "$PEER" --time-limit 2 \
  --mixed-fixture "$SRC/data/irregular/tests/open_dimension_x_mixed_shapes.json" \
  --output "$OUT/mixed.json"
```

Omit `--tree-queue` for the general search. Omit `--mixed-fixture` to run
the 24 fabrication orders. Use a new output path for each run.
