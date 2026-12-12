# How much work do the packing bounds save?

The [same-machine comparison](2026-12-11-same-host.md) covers the later
3D catalogue reduction and all 47 THPACK9 orders.

See [research leads](2026-12-11-research-leads.md) for candidate extensions
and the limits of the recent results they draw on.

## Divisibility and periodic waste

This comparison starts with the development version from the next
section, which already used joint rotation bounds and slicing patterns.
The new version shares the two 1D baselines with local search, rounds
adjusted capacity down to a multiple of the cuts' common divisor, and
uses periodic waste bounds on repeated rectangles and boxes. Slicing
patterns also skip symmetric pairs of identical subproblems.

| Workload | Solve time in ms, before → after | Stock used, before → after | Counts meeting a bound, before → after |
| --- | ---: | ---: | ---: |
| 300 generated 1D Auto | 1,259.70 → 1,080.73 | 6,405 → 6,405 | 105 → 132 |
| 300 generated 2D adaptive | 14.87 → 9.23 | 2,298 → 2,298 | 296 → 298 |
| 44 THPACK9 3D Auto | 2,847.11 → 2,781.10 | 708 → 707 | 16 → 17 |
| 270 generated 3D Auto | 62.70 → 62.94 | 586 → 586 | 217 → 217 |

All 1,828 layouts passed independent checks of quantities, fit and
separation, including kerf where applicable. Of the 914 paired jobs, 913
tied on stock count. THPACK9 order 34 dropped from nine bins to eight,
meeting its lower bound with a slicing pattern. The 44-order total is
29 bins above [Kurpel et al., Table 4](https://www.cirrelt.ca/documentstravail/cirrelt-2018-26.pdf#page=23).
The small timing changes in 3D are within the range where machine load
can affect the comparison.

Both versions ran in one release executable on a shared M2 Max with one
Rayon worker. The timer covered the solve call. We alternated order and
summed per-job medians of three runs for 1D and 2D. The 3D inputs and
repetition counts follow the next section. The 1D controls used four
demand rows, eight restarts and seed 13, split evenly among small
single-stock, larger single-stock and larger two-stock jobs. The 2D
controls used one rotatable rectangle type, 2–35 copies and one sheet
type with each dimension from 5 to 35. Every third job used unit kerf.
These 2D results apply to repeated parts with count-based stopping.

For a separate check of the arithmetic, enumerate sides
`1 ≤ h < w ≤ 12` and sheets `w ≤ W ≤ H ≤ 30`. Among 17,435 cases, the
band construction fell short of the projection bound in 3,940. The
[Barnes bound](https://www.sciencedirect.com/science/article/pii/S0377221700001636)
tightened 1,167 and closed 899 of those gaps. The [3D version](../three-d/auto.md#repeated-boxes)
uses all eight combinations of two residues per axis. For sorted bin
sides 2–12 and box sides 1–8, with at least two distinct fitting
orientations, the grid fell short of the compacted volume bound in
10,373 cases. The new rule tightened 1,331 and closed 161. These are
capacity comparisons, independent of runtime. [Barnes's work on
higher-dimensional bricks](https://www.sciencedirect.com/science/article/pii/0012365X82902114)
is related prior work. Priority for the particular 3D formula is unknown.

## Follow-up on repeated 3D boxes and rotations

This round compares Auto with the development version measured against
v0.6.2 below. It combines slicing patterns, a six-coordinate overlap
test, a joint rotation bound and the removal of moves that cannot improve
the local search score. The timings measure these changes together.

| Jobs | Time in ms, before → after | Bins, before → after | Proven minima, before → after |
| --- | ---: | ---: | ---: |
| 44 THPACK9 | 24,253.47 → 2,859.21 | 727 → 708 | 14 → 16 |
| 80 mixed cubes | 47.21 → 14.08 | 112 → 112 | 69 → 69 |
| 80 fixed | 36.07 → 14.57 | 223 → 223 | 58 → 58 |
| 80 rotatable | 125.27 → 38.52 | 191 → 191 | 58 → 60 |
| 30 repeated | 0.041 → 0.041 | 60 → 60 | 30 → 30 |

All 628 layouts passed independent inventory, rotation, boundary and
overlap checks. Eight public jobs used fewer bins, 306 jobs tied, and
none used more. [Slicing patterns](../three-d/auto.md#slicing-patterns)
won all eight improvements. On THPACK9, Auto used 2.61% fewer bins and
took 88.2% less time. The new total remains 30 bins above the 678 in
[Kurpel et al., Table 4](https://www.cirrelt.ca/documentstravail/cirrelt-2018-26.pdf#page=23)
on the same 44 orders.

Both versions ran in one release executable with one Rayon worker on a
shared M2 Max. Solver order alternated by job and repetition. The public
suite used one timed call per solver per order with all rotations, seed
0, four starts, four improvement rounds and beam width 8. Generated
jobs used seed 13 and five calls, summing per-job medians. Input parsing
and verification ran outside the timer. Public timing is a single pass
on a suite where every order contains two to five repeated types.

## Earlier comparison of Auto with v0.6.2

Across 995 jobs, Auto took 23.2% less solve time than v0.6.2
(`5a8f99b`). It used fewer sheets on 77 jobs and tied the stock count
on the other 918. Independent geometry and inventory checks passed for
both versions on every job.

| Workload | Jobs | Seconds, v0.6.2 → first revision | Time saved | Sheets or bins, v0.6.2 → first revision |
| --- | ---: | ---: | ---: | ---: |
| Dense 2D, original sizes | 160 | 0.148 → 0.102 | 30.9% | 276 → 200 |
| 2D CLASS | 500 | 10.738 → 9.462 | 11.9% | 7,343 → 7,343 |
| 2D C | 21 | 0.658 → 0.556 | 15.6% | 41 → 40 |
| Generated 3D | 270 | 1.061 → 0.217 | 79.6% | 586 → 586 |
| 3D THPACK9 | 44 | 32.810 → 24.555 | 25.2% | 727 → 727 |

On the dense 2D jobs, one-sheet fits rose from 44 to 120. None of the
500 CLASS inputs met Split Contour's size and area requirements. In 3D,
Auto reported a proven minimum on 229 of 314 jobs, up from zero in
v0.6.2. Both versions used the same bin count on every 3D job.

The paired run linked both versions into one release binary with one
Rayon worker on an M2 Max under shared load. Solver order alternated
by job and repetition. Timings sum per-job medians of five runs on dense
and generated jobs, three on CLASS and C, and one on THPACK9. Inputs
used seed 13 except for THPACK9, whose settings appear below. Timing
excludes input preparation and validation. The 44 THPACK9 jobs account
for 72% of the baseline time, so the overall saving depends on the mix
and is sensitive to load during that single pass.

## Comparing individual changes

The next two comparisons isolate changes within the development version.
Each timing is a median of seven interleaved passes after an untimed
warmup on the same machine with one solver thread. Times measure solver
calls only. Small differences in timing are inconclusive.

## 2D one-sheet fits with Split Contour

Each of 160 split and pinwheel jobs has a known one-sheet layout with 6–12
rectangles. Half have slack. A second set stretches the same layouts to
test normalized dimensions of 129–255. These are 320 trials on 160 base
patterns. An independent raster check validates the witnesses.

| Contour variant | Original fits | Stretched fits | Total visits | Batch ms, original / stretched |
| --- | ---: | ---: | ---: | ---: |
| No waste test | 65 | 76 | 8,239 | 1.42 / 1.34 |
| Pooled strips, adapted from Korf | 77 | 83 | 7,923 | 1.77 / 2.17 |
| Cyclic sums on both sets | 82 | 85 | 7,734 | 1.21 / 1.26 |
| Exact sums with up to two words | 89 | 94 | 7,457 | 1.40 / 1.42 |
| Previous contour | 89 | 85 | 7,617 | 1.22 / 1.01 |
| Split bound and visit accounting | 103 | 89 | 6,862 | 1.41 / 1.14 |
| Split Contour including the perpendicular sweep | 119 | 104 | 8,096 | 1.43 / 1.28 |

The first five rows hold placement order and visit accounting fixed.
The previous contour uses exact shifts below 128 on both axes and cyclic
shifts otherwise. The new primary pass rejects choices before constructing
a child and reserves enough visits to finish the remaining pieces. The
last allowed visit can place the final piece. At the same `4n` limit it
preserved every previous fit, found 18 more and visited 9.9% fewer states.

The perpendicular pass spends up to `2n` extra visits on failed jobs with
slack. It found another 31 fits. Combined visits rose 6.3% against the
previous contour. The additional work buys better layouts on this set.

| Full solver | One-sheet fits | Sheets used | Batch ms, original / stretched |
| --- | ---: | ---: | ---: |
| MaxRects | 22 | 618 | 1.91 / 1.85 |
| 11-constructor ensemble | 97 | 543 | 129.63 / 124.67 |
| Previous Auto | 190 | 450 | 112.33 / 109.85 |
| Auto | 228 | 412 | 111.21 / 112.36 |

Auto found 20% more one-sheet solutions and used 8.4% fewer sheets than
previous Auto. Total solve time was similar. These dense jobs are
deliberately inside the contour's size and utilization limits.

## 3D minimum bin counts with Scale Envelope

The two versions of Auto chose identical layouts and algorithms on all
270 jobs and used 586 bins each. The hybrid bound raised the number of
certified minima from 159 to 215. Median elapsed time fell 32.3%.

| Orders | Jobs | Proven before / after | Median ms before / after |
| --- | ---: | ---: | ---: |
| Mixed cubes of sides 3 and 4 | 80 | 69 / 69 | 48.04 / 47.41 |
| Random fixed orientations | 80 | 21 / 58 | 88.25 / 36.41 |
| Same jobs with rotations | 80 | 39 / 58 | 171.10 / 124.56 |
| Repeated boxes | 30 | 30 / 30 | 0.031 / 0.031 |
| Whole batch | 270 | 159 / 215 | 307.71 / 208.42 |

The earlier bound combines volume and item-specific charges. The hybrid
tries 729 scale triples, including the already known raw volume. In 127
jobs that reached this step, it checked 3,678 triples and 3,149 upper
estimates. Pruning and early stopping together reduced 92,456 potential
evaluations to 6,827. With early stopping disabled on the 160 random
jobs, the upper estimates alone reduced 116,480 evaluations to 10,653
and matched independent enumeration on every job.

## Public controls and other solvers

Compared with the preceding development version, the same calls on
500 CLASS and 21 C instances from
[2DPackLib](https://iris.unimore.it/retrieve/e31e124f-9964-987f-e053-3705fe0a095a/Iori2021_Article_2DPackLibATwo-dimensionalCutti.pdf)
with fixed orientation gave unchanged counts of 7,343 and 40 sheets.
On 44 [Ivancic THPACK9](https://www.ibr.cs.tu-bs.de/alg/packlib/article/imm-ipbha-89.shtml)
orders, the count stayed at 727 bins and certified minima rose from 7
to 14. The replay used all rotations, seed 0, four starts, four improvement
rounds and beam width 8. Rows with missing fields excluded cases 18–20.
All 565 outputs passed an independent geometry and inventory check.

On CLASS, [Wang et al., Tables 3 and EC.3](https://www.researchgate.net/publication/396164600_A_Highly_Efficient_Numerically_Exact_Algorithm_for_Two-Dimensional_Bin-Packing_Problems)
report 7,223 sheets and 495 proven optima. Auto used 1.66% more sheets.
Their mean of 49.26 seconds includes exact search and proof work.
Auto averaged 18.9 milliseconds in the release comparison. The machines
and stopping rules differ, and the paper does not report time to first
reach Auto's sheet count.

On the 44 shared THPACK9 orders, [Kurpel et al., Tables 3 and 4](https://www.cirrelt.ca/documentstravail/cirrelt-2018-26.pdf#page=22)
used 683 bins initially and 678 in their final results without stability
constraints. Auto used 7.23% more bins than the final results. The times
in Table 3 apply to the initial layouts.

For comparison with earlier third-party runs, the original 160 dense
jobs were also replayed with kerf folded into the dimensions and a zero
kerf setting. This preserves the separation problem but changes the
physical offcut score. Auto found 120 fits, up from 96. Earlier runs of
PackingSolver found 137 and an OR-Tools CP-SAT feasibility model found
133 with a 250 ms limit each. On the 41 THPACK9 jobs with a complete
PackingSolver result under a two-second limit, Auto used fewer bins on
one and more on 18. These comparisons use different search budgets and
measure quality only. The public controls leave substantial room for
improving the layouts themselves.

## What the proofs and prior work establish

[Korf's strip test](https://cdn.aaai.org/ICAPS/2003/ICAPS03-029.pdf#page=4)
pools available material. [Huang and Korf](https://arxiv.org/pdf/1402.0557#page=12)
use a histogram of free heights. [PackingSolver](https://fontanf.github.io/packingsolver/internals/rectangle/tree_search_maximal_spaces.html)
uses reachable lengths to score leftover spaces. The contour sums the
unfillable length of disjoint gaps in each direction and takes the larger
sum. [Lean](../../proofs/Contour.lean) proves the histogram scan and both
bitset rules safe for pruning. [Split Contour](../two-d/auto.md#dense-layouts-contour)
combines directions on disjoint regions. The bounded search can still miss layouts.

[Fekete and Schepers, Lemma 20](https://arxiv.org/pdf/cs/0402044#page=13)
enlarge a selected box using the greatest feasible total containing it.
Here every edge of length `a` simultaneously receives charge `a / U(a)`,
where `U(a)` bounds the length of any chain containing that edge.
[The axis proof](../../proofs/Conditional.lean) and
[the volume proof](../../proofs/Bounds.lean) cover this rule and allowed
rotations. [Scale Envelope](../three-d/auto.md#skipping-families-of-volume-bounds)
uses the scales from Proposition 3 of the same paper. The [cube example](../three-d/auto.md#item-specific-volume-bound)
shows when it beats raw volume. Recent work by
[Guesser et al. (2026)](https://repositorio.bc.ufg.br/riserver/api/core/bitstreams/9aea16bd-a208-42cc-b482-d3799a1c9c43/content#page=5)
uses estimated volume loss to rank blocks. Here the bound lets Auto stop
when the layout proves a minimum count. Publication priority and full Rust
implementation correctness remain outside the scope of these proofs.

## Reproduction

Run with one worker in release mode. The comparison tests check geometry
independently and report counts and elapsed times.

```sh
RAYON_NUM_THREADS=1 cargo test --release --locked -p bin-packing --lib two_d::contour::ablation -- --include-ignored --nocapture --test-threads=1
RAYON_NUM_THREADS=1 cargo test --release --locked -p bin-packing --lib three_d::auto::comparison -- --include-ignored --nocapture --test-threads=1
```

The 2D test rotates method order and includes all successful and failed
attempts. The 3D `hybrid_comparison` alternates method order per job and
checks identical layouts and nondecreasing bounds on every pass. Its batch median is computed
from the total elapsed time per pass. These commands cover the individual
changes. The paired release run and third-party comparisons are separate
experiments.
