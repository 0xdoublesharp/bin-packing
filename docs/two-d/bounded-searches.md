# Bounded Rust packing searches

These opt-in Rust functions preserve ordinary entry points and are not variants
of `TwoDAlgorithm` or JavaScript exports. Bounds, candidate restrictions and
incumbent retention are part of their contracts. Metrics describe work done;
Only bounded grid refinement can prove an unrestricted minimum sheet count on eligible jobs.

## Bounded grid refinement

`two_d::solve_2d_grid_refined(problem, options, limits)` starts with the
requested solver. For one uncapped stock type, zero kerf and unrestricted
cuts, it can prove or improve the sheet count on small integer grids.
Lengths are divided by their common divisor. Search tries all legal
orientations and grid positions, skipping interchangeable sheets and
checking each completed placement in the original units. The default
limits are 12 pieces, 24 cells per axis and 50,000 placement attempts.
Hard limits are 16 pieces, 32 cells and 200,000 attempts.

The report distinguishes an ineligible job from an exhausted search.
Exhaustion retains the baseline and any proven lower bound. This search
is separate from [adaptive through-cut refinement](adaptive.md).

## Whole-sheet pattern recombination

`two_d::solve_2d_recombined(problem, options)` collects complete physical sheet
layouts from the Auto portfolio, then chooses whole patterns with exact source
quantities and hard stock caps. It retains the best portfolio incumbent. Repeated
demand labels are indexed internally; `options.algorithm` is replaced by the
portfolio's algorithms.

Recombination supports 16 demand types, 16 stocks, 96 parts and 256 patterns.
Its state budget is `min(max(beam_width, 1) * 512, 25_000)`. Above those pool/input
limits it falls back to ordinary Auto, up to a hard public limit of 128 parts.
Beam width and multistart runs must be at most 32, including fallback. A restricted
pool cannot establish global optimality. Memoization is disabled when possible
cost sums are not exactly representable integers.

## Remaining-demand placement and mixed rotations

`two_d::solve_2d_demand_aware(problem, options)` scores at most 16 MaxRects
geometric candidates per placement using remaining-demand opportunity loss.
Overlapping free rectangles are not summed as independent capacity.

`two_d::solve_2d_mixed_rotations(problem, options)` tries bounded vectors of
rotated-copy counts within repeated demand rows, including seeded item orders.
It attempts at most 128 packing/order trials. Exhausting those count vectors
still does not enumerate every layout.

Both retain the requested ordinary baseline and return it unchanged for
guillotine-required jobs. Bounds are 128 parts, 64 demands, eight stocks and
eight rotatable types; beam width is 1–32 and multistart runs 1–16. Unspecified
seeds become zero. Stock names must be unique. For these searches and pattern
recombination, largest stock area times total quantity must fit in `u64`.

## Layout candidates

`two_d::solve_2d_indexed(&problem, options)` records a stock index per layout,
a demand row and copy number per placement, and the source of each unplaced
group. Labels can repeat. Separate demand rows distinguish parts with
different downstream requirements. Copies of the same row are interchangeable.

`two_d::solve_2d_candidates(&problem, options, &limits)` tries the requested
solver first and then deterministic alternatives. It returns distinct complete
layouts in trial order. The default is eight top-level solves. Set
`CandidateOptions2D.max_solves` to any value from 1 to 12. An individual solver
can try multiple constructions. With `guillotine_required`, only through-cut
layouts qualify.

Each omitted cap (`max_sheet_count`, `max_waste_area`, `max_material_cost`)
inherits the corresponding value from a complete baseline. With an incomplete
baseline only explicit caps apply. Empty results mean the bounded search
found no qualifying layout. The caller chooses how to score the shortlist.

To check external layouts, use `two_d::geometry::evaluate_layouts`. It resolves
source rows, checks geometry and inventory, and recalculates packing metrics.
