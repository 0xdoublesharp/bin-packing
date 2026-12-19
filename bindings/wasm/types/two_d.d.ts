/* tslint:disable */
/* eslint-disable */
//
// Hand-written TypeScript definitions for the 2D-only WASM entry points.

/** Algorithm selector for `solve2d`. */
export type TwoDAlgorithm =
  | 'auto'
  | 'max_rects'
  | 'max_rects_best_short_side_fit'
  | 'max_rects_best_long_side_fit'
  | 'max_rects_bottom_left'
  | 'max_rects_contact_point'
  | 'skyline'
  | 'skyline_min_waste'
  | 'guillotine'
  | 'guillotine_best_short_side_fit'
  | 'guillotine_best_long_side_fit'
  | 'guillotine_shorter_leftover_axis'
  | 'guillotine_longer_leftover_axis'
  | 'guillotine_min_area_split'
  | 'guillotine_max_area_split'
  | 'next_fit_decreasing_height'
  | 'first_fit_decreasing_height'
  | 'best_fit_decreasing_height'
  | 'multi_start'
  | 'rotation_search';

export interface Sheet2D {
  name: string;
  width: number;
  height: number;
  cost?: number;
  quantity?: number | null;
  kerf?: number;
  /** When true, the trailing placement may extend up to one kerf past
   *  the sheet's right and bottom edges, modeling a cut that runs off
   *  the stock. Does not relax individual part size limits. Default: false. */
  edge_kerf_relief?: boolean;
}

export interface RectDemand2D {
  name: string;
  width: number;
  height: number;
  quantity: number;
  can_rotate?: boolean;
}

export interface TwoDProblem {
  sheets: Sheet2D[];
  demands: RectDemand2D[];
}

export interface TwoDOptions {
  algorithm?: TwoDAlgorithm;
  multistart_runs?: number;
  beam_width?: number;
  guillotine_required?: boolean;
  min_usable_side?: number;
  auto_rotation_search_max_types?: number;
  seed?: number | null;
}

export interface Placement2D {
  name: string;
  x: number;
  y: number;
  width: number;
  height: number;
  rotated: boolean;
}

export interface SheetLayout2D {
  sheet_name: string;
  width: number;
  height: number;
  cost: number;
  placements: Placement2D[];
  /** May round above Number.MAX_SAFE_INTEGER. */
  used_area: number;
  /** May round above Number.MAX_SAFE_INTEGER. */
  waste_area: number;
  /** May round above Number.MAX_SAFE_INTEGER. */
  kerf_area: number;
  /** May round above Number.MAX_SAFE_INTEGER. */
  largest_usable_drop_area: number;
  /** May round above Number.MAX_SAFE_INTEGER. */
  sum_sq_usable_drop_areas: number;
}

export interface SolverMetrics2D {
  iterations: number;
  explored_states: number;
  notes: string[];
}

export interface TwoDSolution {
  algorithm: string;
  /** Geometric separation with kerf. Use a saw planner to verify finishing trims. */
  guillotine: boolean;
  sheet_count: number;
  /** May round above Number.MAX_SAFE_INTEGER. */
  total_waste_area: number;
  /** May round above Number.MAX_SAFE_INTEGER. */
  total_kerf_area: number;
  total_cost: number;
  /** May round above Number.MAX_SAFE_INTEGER. */
  max_usable_drop_area: number;
  /** May round above Number.MAX_SAFE_INTEGER. */
  total_sum_sq_usable_drop_areas: number;
  layouts: SheetLayout2D[];
  unplaced: RectDemand2D[];
  metrics: SolverMetrics2D;
}

/**
 * Solve a 2D rectangular bin-packing problem. Accepts a plain JS object and
 * returns the solution as a plain JS object. Throws on validation errors,
 * infeasible demands, or unsupported solver configurations.
 */
export function solve2d(
  problem: TwoDProblem,
  options?: TwoDOptions | null,
): TwoDSolution;

/** Return the package version string. */
export function version(): string;

/** Integer constraints in the sheet's original coordinate frame. */
export interface Defect2D {
  x: number;
  y: number;
  width: number;
  height: number;
}
export interface SheetConstraints2D {
  trim_left?: number;
  trim_right?: number;
  trim_top?: number;
  trim_bottom?: number;
  defects?: Defect2D[];
}
export interface ConstrainedProblem2D {
  problem: TwoDProblem;
  constraints?: SheetConstraints2D[];
}
export type PackingObjective2D = 'bin_count' | 'total_cost';
export interface ConstrainedOptions2D {
  objective?: PackingObjective2D;
  beam_width?: number;
  max_states?: number;
}
export interface ConstrainedSolution2D {
  solution: TwoDSolution;
  stock_indices: number[];
  demand_indices: number[][];
  explored_states: number;
  search_truncated: boolean;
}
/** Trims/defects, finite inventory and count-first or cost-first construction. */
export function solve2dConstrained(problem: ConstrainedProblem2D, options?: ConstrainedOptions2D | null): ConstrainedSolution2D;
export interface AdaptiveOptions2D {
  /** Omit algorithm or set it to 'auto'. An omitted seed starts at zero. */
  solver?: TwoDOptions;
  /** From 1 to 11 (default 11). Restarted and refined count full searches. */
  max_candidates?: number;
  /** Stop at a proven minimum sheet count (default true). */
  stop_on_count_bound?: boolean;
}
export interface AdaptiveSolution2D {
  solution: TwoDSolution;
  /** Lower bound on the sheets needed for all parts. May exceed lowerBound2d(problem). */
  lower_bound: number;
  /** All demands are placed at the minimum sheet count. Offcuts and cost are uncertified. */
  count_optimal: boolean;
  candidates_run: number;
  stopped_on_bound: boolean;
  candidate_limit_reached: boolean;
}
/** Try individual packing strategies until the sheet count is proven or the budget runs out. */
export function solve2dAdaptive(problem: TwoDProblem, options?: AdaptiveOptions2D | null): AdaptiveSolution2D;
/** Repeat the full search with different seeds, keeping the best layout. */
export function solve2dRestarted(problem: TwoDProblem, options?: AdaptiveOptions2D | null): AdaptiveSolution2D;
/** Add stronger bounds and layout repair to the restarted search on eligible through-cut jobs. */
export function solve2dRefined(problem: TwoDProblem, options?: AdaptiveOptions2D | null): AdaptiveSolution2D;
/** Conservative sheet-count bound, relaxing inventory and blade gaps. */
export function lowerBound2d(problem: TwoDProblem): number;

/** Native explicit objectives. Bounds certify only the primary objective. */
export type PackingObjective = 'bin_count' | 'total_cost' | 'knapsack' | 'feasibility'
  | 'open_dimension_x' | 'open_dimension_y' | 'open_dimension_z' | 'open_dimension_xy';
export interface OptimizationProblem<P> {
  packing: P;
  /** Finite nonnegative value per source demand; empty defaults to one. */
  profits?: number[];
  /** Mandatory source copies under knapsack; empty defaults to zero. */
  minimum_quantities?: number[];
}
export interface OptimizationOptions {
  objective?: PackingObjective;
  max_evaluations?: number;
  packing_max_states?: number;
  beam_width?: number;
  /** Nonnegative JavaScript safe integer. */
  seed?: number;
}
export interface OptimizationReport {
  objective: PackingObjective;
  complete: boolean;
  minimums_satisfied: boolean;
  selected_quantities: number[];
  total_profit: number;
  evaluations: number;
  packing_states: number;
  search_truncated: boolean;
  open_extents: number[];
  primary_value: number;
  primary_bound: number | null;
  bound_is_upper: boolean;
  primary_optimal: boolean;
}
export interface OptimizedSolution<S, P> {
  effective_problem: P;
  solution: S;
  stock_indices: number[];
  demand_indices: number[][];
  report: OptimizationReport;
}

export type OptimizationProblem2D = OptimizationProblem<ConstrainedProblem2D>;
export type OptimizedSolution2D = OptimizedSolution<TwoDSolution, ConstrainedProblem2D>;
export function solve2dOptimized(problem: OptimizationProblem2D, options?: OptimizationOptions | null): OptimizedSolution2D;
export type StagedAxis2D = 'vertical' | 'horizontal';
export type FirstStageAxis2D = 'any' | StagedAxis2D;
export type StagedCutType2D = 'exact' | 'non_exact' | 'homogeneous' | 'roadef2018';
export interface StagedRules2D {
  max_stages?: number | null;
  first_axis?: FirstStageAxis2D;
  cut_type?: StagedCutType2D;
  minimum_distance_1_cuts?: number;
  maximum_distance_1_cuts?: number | null;
  minimum_distance_2_cuts?: number;
  maximum_distance_2_cuts?: number | null;
  maximum_number_1_cuts?: number | null;
  maximum_number_2_cuts?: number | null;
  minimum_waste_length?: number;
  cut_through_defects?: boolean;
}
export interface StagedProblem2D {
  packing: ConstrainedProblem2D;
  rules?: StagedRules2D;
  groups?: (number | null)[];
}
export interface StagedOptions2D {
  objective?: PackingObjective2D;
  beam_width?: number;
  max_states?: number;
}
export interface StagedRegion2D { x: number; y: number; width: number; height: number }
export type StagedAction2D =
  | { kind: 'cut'; axis: StagedAxis2D; offset: number; children: number[] }
  | { kind: 'part'; demand_index: number; rotated: boolean }
  | { kind: 'waste' };
export interface StagedNode2D { region: StagedRegion2D; action: StagedAction2D }
/** Prepared trimmed stock starts at node zero; all finishing cuts remain explicit. */
export interface StagedTree2D { first_axis: StagedAxis2D; nodes: StagedNode2D[] }
export interface StagedPart2D { layout_index: number; node_index: number }
export interface StagedSolution2D {
  solution: TwoDSolution;
  stock_indices: number[];
  demand_indices: number[][];
  unplaced_quantities: number[];
  trees: StagedTree2D[];
  production_order: StagedPart2D[];
  explored_states: number;
  search_truncated: boolean;
}
export type OptimizationProblemStaged2D = OptimizationProblem<StagedProblem2D>;
export type OptimizedSolutionStaged2D = OptimizedSolution<StagedSolution2D, StagedProblem2D>;
/** Construct and independently validate a bounded staged guillotine cut tree. */
export function solve2dStaged(problem: StagedProblem2D, options?: StagedOptions2D | null): StagedSolution2D;
export function solve2dStagedOptimized(problem: OptimizationProblemStaged2D, options?: OptimizationOptions | null): OptimizedSolutionStaged2D;

export interface IndexedSolution2D {
  solution: TwoDSolution;
  stock_indices: number[];
  demand_indices: number[][];
  copy_indices: number[][];
  unplaced_indices: number[];
}
export interface CandidateOptions2D {
  max_solves?: number;
  max_sheet_count?: number | null;
  max_material_cost?: number | null;
  max_waste_area?: number | null;
}
export interface TwoDRefineOptions {
  max_items?: number;
  max_scaled_side?: number;
  max_attempts?: number;
}
export type RefinementSkipReason2D = 'multiple_sheet_types' | 'capped_inventory'
  | 'nonzero_kerf' | 'guillotine_required' | 'too_many_items' | 'grid_too_large'
  | 'zero_budget' | 'incomplete_baseline';
export interface RefinementReport2D {
  baseline_sheet_count: number;
  attempted_placements: number;
  sheet_count_lower_bound: number | null;
  minimum_sheet_count_proven: boolean;
  budget_exhausted: boolean;
  skip_reason: RefinementSkipReason2D | null;
}
export interface RefinedSolution2D {
  solution: TwoDSolution;
  refinement: RefinementReport2D;
}
export function solve2dIndexed(problem: TwoDProblem, options?: TwoDOptions | null): IndexedSolution2D;
export function solve2dCandidates(problem: TwoDProblem, options?: TwoDOptions | null, limits?: CandidateOptions2D | null): IndexedSolution2D[];
export function solve2dGridRefined(problem: TwoDProblem, options?: TwoDOptions | null, limits?: TwoDRefineOptions | null): RefinedSolution2D;
