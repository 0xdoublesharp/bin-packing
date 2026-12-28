use bin_packing::one_d::{CutDemand1D, OneDProblem, Stock1D};

/// Use the same cut lists for Criterion timings and Lean layout certificates.
pub fn bar_order(rows: usize) -> OneDProblem {
    OneDProblem {
        stock: vec![Stock1D {
            name: "bar".to_string(),
            length: 144,
            kerf: 1,
            trim: 2,
            cost: 1.0,
            available: None,
        }],
        demands: (0..rows)
            .map(|index| CutDemand1D {
                name: format!("piece_{index}"),
                length: 12 + ((index * 7) % 36) as u32,
                quantity: 1 + (index % 3),
            })
            .collect(),
    }
}
