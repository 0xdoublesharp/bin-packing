# How often do we prove a minimum in 10 milliseconds?

On 704 public jobs, the library returned 636 complete layouts within
10 ms and certified the minimum count on 622 of those. The previous
build certified 587 within 10 ms. The threshold scores elapsed solve
time after the fact. A slower job runs to completion.

| Solver and workload | Jobs | Material used, before → now | Certified, before → now | Certified within 10 ms, before → now | Median ms | P95 ms |
|---|---:|---:|---:|---:|---:|---:|
| 𝄪 Harrier · Falkenauer bars | 160 | 21,253 → 21,248 | 154 → 160 | 154 → 160 | 0.22 | 1.10 |
| 𝄪 Goshawk · CLASS through-cut sheets | 500 | 7,244 → 7,244 | 420 → 438 | 406 → 429 | 0.34 | 24.46 |
| 𝄪 Condor · THPACK9 boxes | 44 | 680 → 678 | 29 → 35 | 27 → 33 | 1.05 | 8.10 |

A *certificate* here means that a complete layout met a valid lower
bound in the solver. This establishes minimum material count for that
job. We independently checked every layout, including quantities, stock
dimensions, rotations, separation, and required through-cuts. The new
bounds and assemblies have no end-to-end Lean or TLA+ proof.

## Where the results stand

**1D.** The 80 uniform jobs use 15,048 bars and the 80 triplet jobs use
6,200. The total length bound settles 159 jobs. On U250_13 the
[pair discount](../one-d/auto.md#bin-completion) proves the extra bar
is necessary. On tight orders, rounding down a fractional cutting plan
can leave a few dozen cuts. The solver puts these in a 64-bit mask and
starts with the cut that has the fewest affordable partners. The slowest
job median was 5.76 ms. Total time rose from 65.0 to 71.6 ms for the six
additional certificates. Other researchers have also studied efficient
[uniform](https://www.mdpi.com/2227-7390/9/13/1540) and
[triplet](https://www.mdpi.com/1999-4893/18/2/115) solvers.

To verify the minima, use the eight original
[OR-Library files](https://people.brunel.ac.uk/~mastjjb/jeb/orlib/binpackinfo.html).
Build the example with `cargo build --release --locked -p bin-packing --example packingsolver_compare`.
Run [the independent checker](../../scripts/research/falkenauer.py) with
the input directory and the compiled example path as arguments. It
ignores all archived answer fields, checks each cut by identity and
length, and computes its own lower bounds.

**2D.** Reusing the fixed portion of each restart and pricing dimensions
with [conservative scales](../two-d/bounds.md) reduced total time from
3.01 to 2.29 seconds. Every sheet count stayed the same. The additional
18 certificates identify more jobs where further search cannot help.
[Wang et al., Table EC.2, 2BPP-G](https://www.researchgate.net/profile/Sunkanghong-Wang/publication/396164600_A_Highly_Efficient_Numerically_Exact_Algorithm_for_Two-Dimensional_Bin-Packing_Problems/links/68e8b042f3032e2b4be805be/A-Highly-Efficient-Numerically-Exact-Algorithm-for-Two-Dimensional-Bin-Packing-Problems.pdf#page=45)
report 7,220 as a lower bound and 7,231 as a feasible total. Our 7,244
is 13 sheets above that layout and at most 24 above the optimum, or
0.34% after rounding up. This aggregate comparison puts at least 476
jobs at their minimum. It does not identify the additional jobs.

**3D.** [Interlocking patterns](../three-d/auto.md#interlocking-patterns)
saved one bin each on orders 2 and 29. The search constructs reflected
pairs at opposite corners or arranges four slicing trees around a hole.
The sheet solver also uses this geometry when through-cuts are optional.
The separate [integer count bound](../three-d/auto.md#integer-contents-of-a-single-bin)
tests what a single bin can hold before pooling capacity across the order.

All 44 bin counts match [Kurpel et al., Table 4](https://www.cirrelt.ca/documentstravail/cirrelt-2018-26.pdf#page=23)
individually. We omit orders 18–20 from the 47 because the source has
incomplete rotation fields. The paper establishes optimality for 40 of
these 44. The library also certifies order 25. Orders 30, 31, and 45
remain unresolved by that combined evidence. The same 44 jobs took 679
bins in an [earlier parallel PackingSolver3D run](2026-12-11-same-host.md#unrestricted-rotations).

### A separate 3D proof by cross-sections

On order 29 the fast solver fits 16 bins and proves a lower bound of 15.
The [offline checker](../../scripts/research/section-bound.py) proves 16.
Use the order as a single `ThreeDProblem` JSON file, with a 21 × 18 × 24
bin, all rotations, and demands in the following order.

| Box dimensions | Quantity | Proposed price |
|---|---:|---:|
| 5 × 11 × 14 | 30 | 6 |
| 9 × 12 × 10 | 28 | 9 |
| 7 × 13 × 17 | 37 | 14 |
| 10 × 10 × 8 | 23 | 6 |

Run `python3 scripts/research/section-bound.py order.json --prices 6 9 14 6 --capacity 72`.
Of 615 possible count vectors by volume, 41 exceed the proposed price
cap. For each vector, the checker bounds every rectangular cross-section
perpendicular to the two longest axes. A box intersects a fraction of
the planes equal to its length along that axis divided by the bin length.
Summing both contributions before minimizing over rotations makes each
box keep a single physical orientation. Sixteen reusable sets of integer
prices rule out all 41 vectors. Every bin therefore carries at most 72
units of price, and the order costs 1,088. Fifteen bins could carry only
1,080. This proof is outside the timed path, and the published result
already establishes the same minimum.

## Direct comparisons

We compared [PackingSolver 0.1.1422](https://pypi.org/project/packingsolver/0.1.1422/)
in sequential mode with a 250 ms limit. Only jobs completed by both in
all three rounds contribute. Faster means less time to return a result.
The ratios divide summed per-job medians. They depend on stopping rules,
wrapper overhead, and search budgets. They cannot establish time to first
reach the same quality.

| Workload and PackingSolver setting | Paired jobs | Our count | Reference count | Fewer / equal / more | Our ms | Reference ms | Ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| 𝄪 Harrier · standard sequential | 160/160 | 21,248 | 21,360 | 55 / 105 / 0 | 71.4 | 20,687 | 289.7× |
| 𝄪 Harrier · tree queue 1 | 160/160 | 21,248 | 22,321 | 154 / 6 / 0 | 72.2 | 696 | 9.6× |
| 𝄪 Goshawk · through-cut queue 16 | 389/500 | 4,563 | 4,665 | 102 / 287 / 0 | 1,263 | 30,363 | 24.0× |
| 𝄪 Condor · box queue 16 | 44/44 | 678 | 694 | 15 / 29 / 0 | 150 | 6,923 | 46.1× |

On the 80 uniform jobs both 1D solvers reached the same counts with
standard sequential settings. The time ratio on these was 78.6×.
On 54 of the 80 triplet jobs it exceeded 1,000×. Many reference
runs spent their full budget. The queue-1 control shows how much the
comparison depends on that choice. Reference counts use the median
of three runs. One triplet job varied.

The excluded 111 sheet jobs include three whose completion varied.
The library completed all 500. A faster specialist also matters. In
[earlier CLASS testing](2026-12-12-plywood-and-general-packing.md#final-comparison-with-a-shared-stopping-bound),
EpicCO at 2,500 iterations had a 0.18 ms median and used 7,273 sheets.
Published results and earlier runs serve as context only.

## Larger and generated orders

- On 30 synthetic mixed-stock orders of 64–512 cuts, 𝄪 Harrier went from
  3,775 to 3,514 bars and from 2,754 to 9.44 ms in total, about 292×.
  All 30 attained the count bound. Twenty also certified waste and price.
  The ten jobs where no pair fit ran about 2,443× faster in aggregate.
  These large gains are relative to our previous mixed-stock search.
- On 24 plywood through-cut orders, 𝄪 Goshawk kept the same 168 sheets
  and went from 826 to 617 ms in total. P95 still exceeded 100 ms.
- On 60 generated box orders, 𝄪 Condor kept the same 1,307 bins and
  took 466 ms versus 1,413 ms. Only 19 counts were certified. On six
  orders of 1,280 repeated boxes, total time fell from 3,263 to 196 ms.

## Method

The baseline was commit `024d507`. We used release builds on a shared
M2 Max, one Rayon worker, shuffled jobs, alternating order, one warm-up
per workload, and three timed solves per job. Times exclude model
construction, input parsing, serialization, and external validation.
Rust timings cover the public solve call. PackingSolver timings cover
the Python binding's optimize call. The direct comparison and before/after
runs are separate. Percentiles use per-job medians.

𝄪 Harrier used `solve_1d` with seed 13 and eight starts. The mixed-stock
control used two starts and two repair rounds. 𝄪 Goshawk used
`solve_2d_refined` with eight candidates, seed 13, and count stopping on
fixed-orientation, zero-kerf CLASS jobs with unrestricted cut stages.
𝄪 Condor used `solve_3d` with seed 0, four starts, four improvement
rounds, and beam width eight. The public suites informed development.
These results cover bars, rectangles, and cuboids. They leave polygon
nesting and arbitrary 3D geometry unmeasured.
