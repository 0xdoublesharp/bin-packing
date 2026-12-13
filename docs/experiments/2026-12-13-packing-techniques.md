# How the packing shortcuts work

The largest speed gain came from counting how many cuts each bar must
hold. The strongest new geometric argument made a box keep the same
rotation across hundreds of capacity tests.

A layout gives an upper bound on material use. A lower bound rules out
smaller counts. When the counts meet, we can stop and certify the minimum
for that objective. Matching another solver's count alone gives no proof.
A certificate for the count says nothing about the best shape of an offcut.

## Changes measured against the preceding development build

| Workload | Stock used, before → after | Jobs proved optimal | What changed |
|---|---:|---:|---|
| 𝄪 Lark within 𝄪 Harrier · 200 Schwerin orders | 3,998 → 3,992 bars | 194 → 200 | Reserve short cuts for the fullest bars |
| 𝄪 Goshawk · 500 CLASS orders | 7,244 → 7,244 sheets | 438 → 441 | Share a price across equal lengths |
| 𝄪 Condor · 44 THPACK9 orders | 678 → 678 bins | 35 → 37 | Combine capacity tests before choosing a rotation |

Only the first row saved material. The other two rows tell us when
spending more time searching cannot save a sheet or bin. See the
[paired comparison with PackingSolver](../benchmarks.md) for a different
question, how the library performs against an external solver.

## 1D · Count the crowded bars first

Consider 32 cuts on bars of length 40. The cuts total 355, so nine bars
look possible. At most four cuts fit per bar. Nine bars with three cuts
each only hold 27 cuts, so five bars would have to hold four cuts each.
Even the **shortest 20 cuts total 201**. Those five bars have room for
200. That single inequality rules out every nine-bar layout.

[𝄪 Lark](../one-d/auto.md#groups-of-similar-lengths) reserves just enough
short cuts for those crowded bars. It deals them out in rows, giving the
longest cut in each row to the least loaded bar. It tries up to 16 swaps
to resolve overloads and checks the real cuts, trim, and blade gaps.
If the construction fails, ordinary search still runs.

On the two [BPPLIB Schwerin sets](https://site.unibo.it/operations-research/en/research/bpplib-a-bin-packing-problem-library),
the sum of per-job medians fell from 54.51 to 4.38 ms, a **12.4×** speedup.
The median job fell from 0.141 to 0.022 ms. Eight jobs exceeded 100×,
including all six that saved a bar. The largest speedups came from avoiding
expensive search on individual jobs. The library retained all 160
[Falkenauer minima](2026-12-13-millisecond-packing.md). A separate check
on 290 generated orders with trim and kerf raised certificates from 278 to
288. Two still needed a fallback.

Other useful shortcuts solve a different part of the problem. We
[match long and short cuts](../one-d/auto.md#pairs-and-full-triples)
directly when only pairs fit. On repeated orders we take the whole
patterns from a fractional solution and search the remainder. A bit mask
can represent 64 leftover cuts. Starting with the cut that has the fewest
partners exposes impossible branches early.

## 2D · Keep the copies, shrink the price table

Imagine two 7-wide parts of different heights. When pricing widths, we
can give them one variable and add their height weights. We still let
the integer knapsack check use each physical part once. This cuts the
number of variables, especially on repeated lengths. Sharing a price
can also miss a proof that would require different prices.

[𝄪 Goshawk](../two-d/bounds.md#pricing-individual-copies) uses this
calculation alongside cutting-tree repair. It reuses deterministic work
between starts and spends more effort on jobs with a gap to the bound.
The 500-job run certified 431 within 10 ms, up from 429. One 100-part job
fell from 34.36 to 6.56 ms, and an 80-part job from 19.88 to 4.73 ms.
The third new proof took 17.33 ms. Two of the three jobs share a scaled
pattern. The sum of job medians changed from 2.25 to 2.17 seconds.

For perfect tilings we also use divisibility. If all part quantities and
the target sheet count have a common factor, we can try the smaller job
once and repeat its layout. We divide padded dimensions by their greatest
common divisors, try factor pairs of the required area, and use bit sets
to find split positions where **both** children can be built. A failed
attempt never increases the lower bound.

### Why the release chart compares 23 of 24 sheet orders

On `2d-medium-3`, 𝄪 Kestrel packed all 45 parts on ten 100 × 80 sheets.
PackingSolver 0.1.1422 returned no placements at the chart's queue size
of 16. We checked the translated sizes, counts, and rotation permissions
for all 24 part types. Changing only the queue size did not recover a
layout, even at 2,048.

Disabling just the `enlarge_both_items` preprocessing step produced
a validated ten-sheet layout at queue 16. The result depends on the
configuration. The chart keeps the original settings for every job
and omits this order from both solvers' totals and timing ratios.

## 3D · Make a rotation mean the same thing in every test

For repeated boxes we can sometimes skip search using
[modular arithmetic](../three-d/auto.md#repeated-boxes). A 7 × 8 × 9
bin has exactly the volume of seven 3 × 4 × 6 boxes. Color each cell
by the remainders of its three coordinates after division by six.
Every allowed rotation spans a full cycle of six colors on one axis.
The bin's color counts are unbalanced in a way that forces at least
six empty cells. A seventh box is impossible, and six fit in a grid.

A single volume check overlooks space that no legal box can occupy.
𝄪 Condor has nine ways to assign conservative lengths along each axis,
giving 9 × 9 × 9 = **729 capacity tests**. Separately, each test can give
the same box the benefit of a different rotation. Instead we mix the
tests, score each legal orientation across the whole mixture, then take
the cheapest orientation. The mixture is suggested by a linear program.
[Integer arithmetic checks the resulting inequality](../three-d/auto.md#pricing-rotations-together).

- On THPACK9 order 11 every box consumes more than one eighth of the
  combined capacity. A bin therefore holds at most seven boxes. The 110
  boxes need at least 16 bins, exactly the layout found. The solver's
  bound rose from 14 to 16 and time fell from 2.73 to 0.55 ms.
- On order 41, charging the four box types 3, 9, 1, and 7 points gives
  455 points of demand. Each bin can carry at most 32 points, so 14 bins
  would stop at 448. The proof of 15 took 2.13 ms, down from a 3.90 ms
  solve with a bound of 14.

Across the suite, 35 jobs were certified within 10 ms, up from 33.
Summed medians were essentially flat at 152.0 and 152.8 ms. These
improvements are in the solver's ability to prove known layouts optimal.
The [earlier study](2026-12-13-millisecond-packing.md) covers interlocking
blocks and a separate offline proof that uses cross-sections.

### How much of the 3D speed gap comes from stopping early?

In the December 13 M2 Max study of the [release workload](../benchmarks.md),
𝄪 Condor and PackingSolver used 54 bins each across 22 orders. They agreed
on the count for 20. The median speed ratio on those 20 was **624× at
final return**. That compares two different stopping policies. The
README figures use fresh timings on each release.

We reran all 22 jobs with PackingSolver's solution callback enabled.
We recorded the first time it reported a complete layout matching or
beating our returned count, then independently checked that layout.
Across the same 20 ties, the median ratio was **54× at first reported
match**. The matching layout appeared about 11% of the way through
the reference call at the median. Our final result arrived sooner on
all 20 jobs, six by over 100×.

This diagnostic used three fresh processes per solver per job, timing
the reference once and using the median of three Rust solves per round.
We took the median time per job across rounds before dividing. Callbacks
can add overhead and show when the solver reports a layout, which can be
later than when it discovers it. The test covers one fixed queue setting
on small synthetic orders. These ratios do not predict performance on an
arbitrary shipping order or establish a world record.

## Irregular shapes · Move one part and let the others slide

[𝄪 Osprey](2026-12-12-irregular-insertion.md) starts from both ends of
a strip. For a fixed order and vertical positions, each pair imposes a
minimum horizontal separation. Precomputed distances from both ends let
us try many insertion positions without repacking the entire strip.
The solver checks the reconstructed polygons at the requested clearance.
The [Lean result](../../proofs/Insertion.lean) covers the integer
separation calculation for a fixed order. It does not prove polygon
conversion or global optimality. In the earlier 36-job study, a longer
two-second PackingSolver search still saved 707 mm in total.

## Measurement notes

These are separate, paired release-build studies on a shared Apple
Silicon Mac. Each used one worker, validated layouts, and alternated
solver order. For bars we used seven repetitions per job, seed 13, and
eight starts. For sheets we used three repetitions, fixed orientations,
through-cuts, seed 13, eight candidates, and a stop at the count bound.
For boxes we used one warmup, seven repetitions, seed 0, four starts,
four improvement rounds, and beam width eight. Orders 18–20 had incomplete
rotation data and were excluded, as in the earlier study. The 10 ms
threshold is applied to each job's median after solving. These experiments
establish neither a world speed record nor a new mathematical theorem.

One exploratory method stayed out of the library. Passing messages among
compatible triples found a fast solution on an individual hard SSTriples
case but did not reliably solve the family. The large perfect sheet tilings
also remain an open search problem.
