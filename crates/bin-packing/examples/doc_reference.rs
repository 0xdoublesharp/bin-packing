//! Emit actual serialized defaults for the generated documentation reference.

use bin_packing::{irregular, one_d, optimization, three_d, two_d};
use serde_json::json;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let defaults = json!({
        "OneDOptions": one_d::OneDOptions::default(),
        "TwoDOptions": two_d::TwoDOptions::default(),
        "ThreeDOptions": three_d::ThreeDOptions::default(),
        "OptimizationOptions": optimization::OptimizationOptions::default(),
        "ConstrainedOptions2D": two_d::constrained::ConstrainedOptions2D::default(),
        "ConstrainedOptions3D": three_d::constrained::ConstrainedOptions3D::default(),
        "AdaptiveOptions2D": two_d::adaptive::AdaptiveOptions2D::default(),
        "StagedOptions2D": two_d::staged::StagedOptions2D::default(),
        "StagedRules2D": two_d::staged::StagedRules2D::default(),
        "LoadingOptions3D": three_d::loading::LoadingOptions3D::default(),
        "IrregularOptions": irregular::IrregularOptions::default(),
        "CandidateOptions2D": two_d::CandidateOptions2D::default(),
        "TwoDRefineOptions": two_d::TwoDRefineOptions::default(),
    });
    println!("{}", serde_json::to_string(&defaults)?);
    Ok(())
}
