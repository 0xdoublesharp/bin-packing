# Same-machine benchmarks

The [README](../README.md#packing-quality-and-speed) compares four entry
points with [PackingSolver 0.1.1422](https://pypi.org/project/packingsolver/0.1.1422/).
Each row answers two questions. How much material would the layouts use?
When both solvers use the same amount, how quickly do they finish?

## Reading the figures

- **Paired** is the number of jobs both solvers completed out of the
  number attempted. The material chart reports wins, ties, and losses
  from our perspective in that order. The right side gives the totals.
  A partial layout is counted as incomplete and excluded for **both**
  solvers. Invalid geometry, a changing score, a crash, or a 60-second
  process timeout aborts chart generation.
- **Speed** uses the median of five solve times for each solver on each
  job. Divide PackingSolver's median by ours on that job, then take the
  median of the ratios. Each job gets one vote. A long job cannot dominate
  the result. The dots use a logarithmic scale centered on 1×.
- **Equal material only** repeats that calculation on ties. The sample
  size is shown beside it. A dash means there were no ties. Read small
  samples cautiously. The times below the solver names are the separate
  medians in milliseconds across all complete pairs, ours first. Dividing
  those two numbers can differ from the median of paired ratios.
- **Quality** compares whole bars, sheets, or bins. For strips it compares
  the cropped width of each order in millimetres, with differences up to
  0.000001 mm counted as ties. Totals are shown in metres. A pair of equal
  counts can still be above the optimum. The figures do not score proof
  strength, offcut value, or cut order.

## Fixed workloads

The 106 jobs are generated examples, including targeted regression cases.
The public benchmarks in the [research report](experiments/2026-12-13-packing-techniques.md)
answer a separate question about minimum counts.

| Solver | Entry point | Jobs | PackingSolver configuration |
|---|---|---:|---|
| 𝄪 Harrier | `solve_1d` | 24 | One-dimensional solver, sequential defaults |
| 𝄪 Kestrel | `solve_2d` | 24 | Rectangle tree search, queue 16 |
| 𝄪 Condor | `solve_3d` | 22 | Box tree search, queue 16 |
| 𝄪 Osprey | `solve_irregular_strip` | 36 | Irregular tree search, queue 8 |

The [regular runner](../scripts/release_bench.py) uses seed 13, eight
starts where applicable, zero kerf, and one stock type per order. Bars
cover heavy, near-half, mixed, and repeated lengths. Sheets and boxes
include the [existing generated cases](../scripts/compare-packingsolver.py)
and twelve larger orders per dimension. Both sides use the same allowed
rotations. Rectangles and boxes have no through-cut requirement.

The [strip runner](../scripts/release_strip.py) uses the six
[fabrication families](../scripts/irregular-strip-holdout.py) with seed
`fabrication-strip-v2`. It includes speaker panels and synthetic model
slices. 𝄪 Osprey uses 4,096 states, beam width eight, and 128 candidates
per part. This measures nesting the supplied shapes. It excludes slicing a
3D model and generating a toolpath.

## What travels across machines

Material counts have physical units and need no clock. The time ratio
removes a common change in speed if it affects both libraries equally.
It can still move with processor architecture, compiler, memory, and
other work on the machine. Compare ratios within a release first.

Both sides run sequentially with one worker and a fresh process per
call. One discarded pair precedes five measured pairs. The first solver
alternates by round and by job. Timers include Rust input cloning or the
Python call into PackingSolver's native optimizer. They exclude process
startup, parsing, instance construction, result serialization, and
the independent checks of quantities, dimensions, and geometry.

The reference runs in non-anytime mode with no short time limit. Each
solver finishes its configured search. The work budgets and stopping
conditions differ. Large ratios can reflect how long a solver continues
searching after finding a good layout. The timer stops when the call
returns. A different search can save more material, as the
[longer polygon runs](experiments/2026-12-12-irregular-insertion.md) illustrate.
For an example of the effect of stopping rules, see the
[3D time to first reported match](experiments/2026-12-13-packing-techniques.md#how-much-of-the-3d-speed-gap-comes-from-stopping-early).

## Refreshing the figures

Run `python3 -B scripts/check-docs.py --write` as part of
[release preparation](releasing.md). A version bump or change to the
solver, toolchain, dependency lock, measurement code, or fixtures
triggers a fresh run. The machine needs Rust, Python 3.11 or newer, and
`uv` on macOS or Linux, arm64 or x86-64. The runner builds the locked
release example and installs a hash-checked wheel into a temporary Python
3.12 environment. It uses the configured Scratch workspace and local
compute broker when present. Raw samples stay out of the repository.

Use `python3 -B scripts/release_graphics.py --development` for a labeled
development snapshot or `--refresh` to repeat a release measurement.
For a new version, `check-docs.py --write` reuses only a matching pair
of release figures. If the version already has a local Git tag, it labels
new measurements as development builds. Use `--development` explicitly
in a checkout without tags when measuring work after a release.

Normal checks and pull requests do not run the benchmark. The release
workflow rejects missing, stale, or development figures before starting
the native release matrix and rechecks them before publishing. Each GitHub
release includes both SVGs.
