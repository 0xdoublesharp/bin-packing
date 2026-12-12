# Sheet counts and solve times on plywood and public benchmarks

The [final comparison](#final-comparison-with-a-shared-stopping-bound) measures
the cost of saving sheets with extra search. The earlier tables track
working builds from December 12, 2026. The 𝄪 symbol marks our configurations.
Some tests reuse the same inputs under different cutting rules. Compare
times within a table because machine load and stopping rules varied.

The [first study](2026-12-12-counterpoint.md) and the [dense packing
study](2026-12-12-dense-packing.md) cover earlier changes across bars,
sheets, and boxes.

## What changed

- **Sheets.** A slicing tree records the occupied size of each group of
  parts and the room available around it. This lets the solver insert a
  part next to a group without fixing every cut in advance. A repair pass
  can move groups between sheets. For unrestricted layouts the solver
  can instead search maximal free rectangles. Both searches require a
  complete layout on fewer sheets to replace an existing complete plan.
- **Boxes.** The solver joins pieces with matching faces in permitted
  orientations. It can use a block smaller than a bin, then try to fill
  the remaining space. A failed join leaves other searches available.
- **Bars and repeated patterns.** The 1D search tries complementary
  lengths and checks how many large pieces can fit together. The shared
  2D and 3D pattern search prices new cutting patterns and tries to
  replace three partially filled containers with two.

## Comparing the first two builds

𝄪 Finch was the baseline and 𝄪 Heron added the searches above. We
interleaved three repetitions with one Rayon worker, checked for
deterministic results, and validated geometry, blade gaps, cuts, and
inventory independently. Counts are bars, sheets, or bins as appropriate.
An up arrow marks orders that needed fewer containers. A down arrow
marks orders that needed more.

| Suite | Orders | 𝄪 Finch count | 𝄪 Heron count | Change (better / worse) | 𝄪 Finch time | 𝄪 Heron time |
|---|---:|---:|---:|---:|---:|---:|
| `guill_class` (2D guillotine CLASS) | 500 | 7,419 | **7,289** | **-130** (`122↑/0↓`) | 2.21 s | 3.00 s |
| `plywood2` (2D 4×8 ft kerfed plywood) | 48 | 339 | **332** | **-7** (`7↑/0↓`) | 0.41 s | 0.50 s |
| `public2` (2D CLASS + C unrestricted) | 521 | 7,373 | **7,328** | **-45** (`45↑/0↓`) | 1.16 s | 1.62 s |
| `core2` (2D core benchmark) | 330 | 27,694 | **27,571** | **-123** (`81↑/0↓`) | 14.72 s | **12.56 s (-14.7%)** |
| `gen2` (2D generated) | 108 | 1,593 | **1,574** | **-19** (`15↑/0↓`) | 0.89 s | 1.43 s |
| `public1` (1D Falkenauer T + U) | 160 | 21,260 | **21,253** | **-7** (`7↑/0↓`) | 0.05 s | 0.08 s |
| `core1` (1D core benchmark) | 806 | 332,256 | **332,074** | **-182** (`75↑/0↓`) | 2.49 s | 2.74 s |
| `gen1` (1D held-out) | 48 | 9,035 | **9,023** | **-12** (`10↑/0↓`) | 0.13 s | 0.16 s |
| `public3` (3D THPACK9) | 44 | 682 | **680** | **-2** (`2↑/0↓`) | 0.17 s | 0.31 s |
| `core3` (3D core benchmark) | 426 | 9,065 | **8,967** | **-98** (`76↑/2↓`) | 5.72 s | 9.99 s |
| `gen3` (3D held-out incl. wide/rot) | 156 | 1,378 | **1,346** | **-32** (`31↑/0↓`) | 1.75 s | 4.85 s |

The 2D core set used 123 fewer sheets in 14.7% less time. On the 3D
core set, the search saved 98 bins overall, used more bins on two orders,
and took 9.99 seconds versus 5.72. At this stage it still missed all 24
generated and 66 core exact sheet tilings.

## What Lean checks

- [Slack](../../proofs/Slack.lean) relates available room to legal
  insertions, checks kerf removal and part conservation, and verifies
  the packed integer comparisons for four 2D or six 3D lanes.
- [Slicing](../../proofs/Slicing.lean) checks rotation of joined blocks and
  containment when a slicing layout moves into a larger bin.
- [Optimality](../../proofs/Optimality.lean) checks a Martello–Toth lower
  bound and arithmetic used to eliminate redundant 1D choices.

These results apply to the mathematical models. They do not establish
that the Rust search finds the best layout for every input.

## Reducing 2D search time

𝄪 Swift updated only the affected tree branches, skipped unusable
slivers, reused work buffers, and abandoned repairs that could no longer
succeed. It also stopped trying rotations once a complete layout reached
the sheet bound. We repeated the paired timing experiment with one worker.
𝄪 Swift used seven more sheets overall than 𝄪 Heron and finished sooner.

| 2D suite | Orders | 𝄪 Finch sheets | 𝄪 Heron sheets | 𝄪 Swift sheets | 𝄪 Finch time | 𝄪 Heron time | 𝄪 Swift time |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Through-cut CLASS | 500 | 7,419 | 7,289 | 7,285 | 849.3 ms | 1,400.9 ms | 449.5–464.2 ms |
| Kerfed plywood | 48 | 339 | 332 | 333 | 82.7 ms | 168.9 ms | 77.4–79.5 ms |
| Unrestricted CLASS and C | 521 | 7,373 | 7,328 | 7,330 | 665.5 ms | 986.6 ms | 480.6–483.6 ms |
| Core | 330 | 27,694 | 27,571 | 27,582 | 11,391.4 ms | 8,471.1 ms | 2,100.6–2,338.9 ms |
| Generated | 108 | 1,593 | 1,574 | 1,571 | 815.3 ms | 911.1 ms | 424.2–533.0 ms |
| **Total** | **1,507** | **44,418** | **44,094** | **44,101** | **13.80 s** | **11.94 s** | **3.55–3.88 s** |

## Exact covers and the cost of retries

𝄪 Kestrel is a single call to
`solve_2d` with the default strategy. 𝄪 Merlin, 𝄪 Harrier, 𝄪 Peregrine and 𝄪 Osprey
call `two_d::adaptive::solve_2d_restarted` with limits of 2, 4, 8 and 11
passes respectively. Each starts with 𝄪 Kestrel, changes the seed by one
on each retry, exchanges the axes on even passes for single-stock jobs,
and stops when the count matches the lower bound. 𝄪 Albatross is a separate experiment with up to 32 eight-pass
batches. These names identify runs and leave the API unchanged.

𝄪 Kestrel reuses a single dual-feasible bound calculation and
uses a dot product for single-copy, fixed-orientation chunks. On small
unrestricted jobs above the bound, a separate through-cut search can compete
with the incumbent. The new [slicing cover](../two-d/auto.md#geometric-shortcuts)
factors the required area, propagates possible splits in both directions,
then tracks physical copies only for shapes that can contribute to a sheet.
A complete cover attains the padded area bound. Failure proves nothing.
Joining disjoint subsets has [prior art in guillotine packing](https://scholarworks.aub.edu.lb/items/dfd5e41b-4237-4358-b93c-e69c64b5f7c7).

Against 𝄪 Swift, 𝄪 Kestrel saved 23 sheets on `public2` and 25 on
`core2`. The other three suite totals were unchanged. That gives 44,053
sheets, 48 improved settings and zero increases over 1,507 settings.
These include the same CLASS inputs under two cutting rules. The
unrestricted public set took longer, 895 ms versus 785 ms in this run.

On all 22 core jobs with 128 pieces, nine sheets became eight with no
waste. The 22 jobs each at 320 and 800 pieces and 24 other jobs with and
without rotation remained open. This is 22 of 114 settings, representing
90 distinct cut lists. The goal of 90 minimum counts within 10 ms each
was missed. On separately generated full-sheet jobs with 3–8 sheets and
7–14 pieces per sheet on average, minimum counts rose from 0 to 50 of
50 for balanced splits and from 11 to 17 of 50 for uneven splits. Uneven
jobs took 3.13 ms on average, up from 2.38 ms. The generator assumes a
slicing solution exists.

### Matched guillotine comparison

We replayed all four builds and two outside Rust solvers on the same 500
[CLASS jobs](https://link.springer.com/article/10.1007/s11590-021-01808-y), with fixed orientation, unlimited identical stock, no blade
gap and no stage cap. Each timing summarizes per-job medians from three
randomly interleaved runs on one M2 Max thread, starting at seed 13.
Release builds used the in-process library call, excluding process startup,
JSON conversion and independent validation. External timings include instance
construction and best-solution collection. Shared machine load affects timing.
We checked demand counts, dimensions, orientation, stock and through-cuts.

| Solver | Sheets | Mean ms/job | P95 ms/job | Jobs matching our lower bound |
|---|---:|---:|---:|---:|
| 𝄪 Finch · baseline | 7,419 | 2.34 | 4.56 | 252 |
| 𝄪 Heron · quality | 7,289 | 3.41 | 7.67 | 336 |
| 𝄪 Swift · speed | 7,285 | 0.97 | 2.92 | 341 |
| 𝄪 Kestrel · 1 pass | 7,285 | 0.68 | 2.17 | 341 |
| [𝄪 Merlin · up to 2 passes](../two-d/adaptive.md) | 7,273 | 1.21 | 4.36 | 352 |
| 𝄪 Harrier · up to 4 passes | 7,262 | 2.04 | 8.03 | 360 |
| 𝄪 Peregrine · up to 8 passes | 7,254 | 3.58 | 15.50 | 368 |
| 𝄪 Osprey · up to 11 passes | 7,254 | 4.69 | 20.96 | 368 |
| [GDRR](https://github.com/JeroenGar/gdrr-2bp/tree/d5dc57193c11305f020ede624e11efadfd3f7b6f), 65 iterations | 7,424 | 0.76 | 1.46 | 249 |
| GDRR, 1,000 iterations | 7,342 | 9.41 | 18.41 | 299 |
| [EpicCO](https://github.com/ZHANG-NI/EpicCO-BinPacking/tree/df31a7a0fd209f3eb60f1c3edc9139f4ad22d415), 50 iterations | 7,354 | 0.74 | 1.36 | 292 |
| EpicCO, 2,500 iterations | 7,273 | 28.25 | 55.92 | 352 |

The external solvers ran to their iteration limits using area valuation.
Our retries stopped at the count bound. GDRR used six
removals on average, blink rate 0.01, history 500 and leftover power 2.
EpicCO used its published parameter file. 𝄪 Merlin and EpicCO at 2,500
iterations tied on 472 jobs and each won 14. 𝄪 Peregrine won 21 and lost
two. On three additional starting seeds (42, 1009 and 2026), 𝄪 Peregrine
used 7,260–7,261 sheets against EpicCO's 7,274–7,276. 𝄪 Albatross reached
7,244 at about 101 ms per job in a separate single sweep.

### What changes when both solvers stop at the count bound?

For a second comparison we modified a local copy of EpicCO to stop on
the first complete solution matching the same geometric lower bound.
We supplied the bound for free to EpicCO. 𝄪 Merlin computed it within its
timed call. We repeated the 500 jobs three times with seed 13 and checked
that every individual sheet count matched the initial comparison.

| Configuration | Sheets | Mean ms/job | Median ms/job | P95 ms/job |
|---|---:|---:|---:|---:|
| 𝄪 Kestrel | 7,285 | 0.67 | 0.26 | 2.22 |
| 𝄪 Merlin | 7,273 | 1.20 | 0.36 | 4.34 |
| 𝄪 Peregrine | 7,254 | 3.57 | 0.36 | 15.11 |
| EpicCO with early stopping, 50 iterations | 7,354 | 0.39 | 0.20 | 0.92 |
| EpicCO with early stopping, 2,500 iterations | 7,273 | 8.89 | 0.21 | 29.33 |

At the same sheet total, the mean speed ratio falls from 23.3 to 7.4.
EpicCO with early stopping finished first on 256 jobs. 𝄪 Merlin's lower
mean came from the slower jobs. Using 50 iterations reduced EpicCO's
tail latency at a cost of 69 more sheets than 𝄪 Kestrel.

### Published results and plywood

[Gardeyn and Wauters, Table 1](https://arxiv.org/pdf/2508.19306#page=17)
report 7,233 sheets. [EpicCO, Table II](https://arxiv.org/pdf/2612.02477#page=7)
reports 7,233.3 for EpicCO and 7,235.0 for PackingSolver at a 60-second
budget. These totals provide quality references only. Progress from 7,419
toward 7,233 is 72% for 𝄪 Kestrel and 89% for 𝄪 Peregrine. Neither percentage
is a guarantee of optimality.

On the separate 48 generated plywood jobs (seed 42), 𝄪 Kestrel used 333 sheets
at 1.63 ms per job and 𝄪 Peregrine used 328 at 10.45 ms. The set includes
24 through-cut jobs and 24 unrestricted jobs. Those savings depend on the
cut list and cannot be projected directly onto production orders.

### Final comparison with a shared stopping bound

[𝄪 Goshawk](../two-d/adaptive.md#refining-through-cut-layouts-in-rust) uses
`solve_2d_refined` with eight starts, through-cuts required, and count
stopping enabled. It combines conservative scales with a prefix and suffix
knapsack calculation, then repairs unresolved layouts. On crowded sheets
it preserves groups of cuts and uses late acceptance. On sparser sheets
it allows limited setbacks after two strict attempts. The settings were
developed on CLASS. The comparison measures the combination, so it cannot
isolate the contribution of any one change.

We interleaved three release runs per job and setting using the same
500 fixed-orientation CLASS jobs and timing boundaries as above, seed 13,
one M2 Max thread on a shared machine. We supplied the stronger per-job
lower bound to the same EpicCO revision outside the timer. Its local
collector stopped once a complete solution reached that count, or the
iteration budget expired. 𝄪 Goshawk paid for its bound. The other in-house
settings kept their original stopping rule. Each row summarizes the 500
per-job medians. Every returned layout passed independent demand, geometry,
and recursive through-cut checks.

| Solver | Sheets | Mean ms | Median ms | P95 ms |
|---|---:|---:|---:|---:|
| EpicCO, 50 iterations | 7,354 | 0.37 | 0.18 | 0.98 |
| 𝄪 Kestrel | 7,285 | 0.79 | 0.41 | 2.40 |
| 𝄪 Merlin | 7,273 | 1.27 | 0.44 | 4.49 |
| 𝄪 Peregrine | 7,254 | 3.70 | 0.41 | 15.74 |
| 𝄪 Goshawk | 7,244 | 6.20 | 0.41 | 29.60 |
| EpicCO, 2,500 iterations | 7,273 | 7.05 | 0.18 | 29.53 |

EpicCO at 2,500 iterations finished first on 337 jobs. 𝄪 Goshawk used
one fewer sheet on 29 and tied on 471. Against 𝄪 Peregrine it saved
10 sheets with no increases. At seeds 42, 1009, and 2026 the paired
totals were 7,248 vs 7,260, 7,248 vs 7,261, and 7,246 vs 7,260.
These runs reuse the same jobs. On 96 separate generated plywood orders
with through-cuts and blade gaps, 𝄪 Goshawk saved 10 sheets (723 vs 733)
but took 68 vs 30 ms per job in a single sweep. These are synthetic
cabinet, furniture, drawer, and millwork orders with solver seed 42.

Lean checked all 500 seed-13 packing certificates for 𝄪 Goshawk, including
194 with an area proof of minimum count. The Rust bounds identified 420
minimum counts, up from 368 for 𝄪 Peregrine. The stronger calculation alone
certifies 411 of the unchanged 𝄪 Peregrine layouts.

[Wang et al., Table EC.2, 2BPP-G](https://www.researchgate.net/profile/Sunkanghong-Wang/publication/396164600_A_Highly_Efficient_Numerically_Exact_Algorithm_for_Two-Dimensional_Bin-Packing_Problems/links/68e8b042f3032e2b4be805be/A-Highly-Efficient-Numerically-Exact-Algorithm-for-Two-Dimensional-Bin-Packing-Problems.pdf#page=45)
report a lower bound of 7,220 and a feasible total of 7,231 at two
scaling factors. The 7,244 total is 13 sheets above that published layout
total. Each nonminimal job costs at least one extra sheet. Applying the
published bound to the same 500 jobs leaves at most 24 nonminimal jobs,
so at least 476 counts are optimal. This inference cannot identify the
additional jobs. Published times use different machines and budgets.
