use bin_packing::two_d::{RectDemand2D, Sheet2D, TwoDProblem};

/// Use the same panel orders for Criterion timings and Lean layout certificates.
pub fn sheet_order(rows: usize, kerf: u32) -> TwoDProblem {
    TwoDProblem {
        sheets: vec![Sheet2D {
            name: "sheet".to_string(),
            width: 120,
            height: 96,
            cost: 1.0,
            quantity: None,
            kerf,
            edge_kerf_relief: false,
        }],
        demands: (0..rows)
            .map(|index| RectDemand2D {
                name: format!("panel_{index}"),
                width: 10 + ((index * 5) % 28) as u32,
                height: 8 + ((index * 11) % 20) as u32,
                quantity: 1 + (index % 2),
                can_rotate: index % 3 != 0,
            })
            .collect(),
    }
}
