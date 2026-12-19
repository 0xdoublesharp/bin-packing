//! Public configuration and reports for bounded refinement.
use serde::{Deserialize, Serialize};

use super::super::TwoDSolution;

/// Limits for the optional finite grid search. Values above the documented hard
/// maxima return an error; zero values are valid and disable eligible work.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TwoDRefineOptions {
    /// Maximum expanded pieces. Default 12, hard maximum 16.
    #[serde(default = "default_max_items")]
    pub max_items: usize,
    /// Maximum normalized sheet side. Default 24, hard maximum 32.
    #[serde(default = "default_max_scaled_side")]
    pub max_scaled_side: u32,
    /// Global attempted placement budget, including overlap rejections.
    /// Default 50,000, hard maximum 200,000.
    #[serde(default = "default_max_attempts")]
    pub max_attempts: usize,
}
const fn default_max_items() -> usize {
    12
}
const fn default_max_scaled_side() -> u32 {
    24
}
const fn default_max_attempts() -> usize {
    50_000
}
impl Default for TwoDRefineOptions {
    fn default() -> Self {
        Self {
            max_items: default_max_items(),
            max_scaled_side: default_max_scaled_side(),
            max_attempts: default_max_attempts(),
        }
    }
}

/// Why bounded refinement returned the existing solver's result without search.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
#[serde(rename_all = "snake_case")]
pub enum RefinementSkipReason2D {
    /// More than one sheet type was supplied.
    MultipleSheetTypes,
    /// Sheet inventory is capped.
    CappedInventory,
    /// The sheet has nonzero cutting kerf.
    NonzeroKerf,
    /// The options require guillotine-compatible layouts.
    GuillotineRequired,
    /// Expanded demand exceeds the configured item limit.
    TooManyItems,
    /// A normalized sheet side exceeds the configured side limit.
    GridTooLarge,
    /// The attempted placement budget is zero.
    ZeroBudget,
    /// The baseline left some required pieces unplaced.
    IncompleteBaseline,
}

/// Evidence about minimum sheet count, separate from existing solution metrics.
/// A proof applies only to sheet count, never to offcuts or cut scheduling.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RefinementReport2D {
    /// Number of sheets in the existing solver's incumbent.
    pub baseline_sheet_count: usize,
    /// Placements tried across all target sheet counts, including rejections.
    pub attempted_placements: usize,
    /// Valid area bound, strengthened by exhausted infeasible searches.
    /// Absent when refinement is skipped.
    pub sheet_count_lower_bound: Option<usize>,
    /// Whether the returned complete solution meets the proven lower bound.
    pub minimum_sheet_count_proven: bool,
    /// Whether search needed another attempt after consuming the budget.
    /// Finishing exactly at the limit does not exhaust the search.
    pub budget_exhausted: bool,
    /// Structured reason for skipping refinement, if any.
    pub skip_reason: Option<RefinementSkipReason2D>,
}

/// A solution with unchanged numeric metrics and a separate refinement report.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct RefinedSolution2D {
    /// Best checked candidate or the existing solver's incumbent.
    pub solution: TwoDSolution,
    /// Search limits, work and sheet-count proof status.
    pub refinement: RefinementReport2D,
}

#[cfg(test)]
mod tests {
    use super::TwoDRefineOptions;

    #[test]
    fn refine_options_reject_unknown_fields() {
        assert!(serde_json::from_str::<TwoDRefineOptions>("{}").is_ok());
        assert!(serde_json::from_str::<TwoDRefineOptions>(r#"{"maxItems": 8}"#).is_err());
    }
}
