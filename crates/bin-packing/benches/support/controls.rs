//! Deterministic orders for timing the solver separately from input cloning.

use bin_packing::one_d::{CutDemand1D, OneDProblem, Stock1D};
use bin_packing::three_d::{Bin3D, BoxDemand3D, RotationMask3D, ThreeDProblem};
use bin_packing::two_d::{RectDemand2D, Sheet2D, TwoDProblem};

/// Each of six pairs consumes 5,985 mm plus one 3 mm gap, exactly the
/// usable length. The six long cuts each require their own bar.
pub fn short_bars() -> OneDProblem {
    let stock =
        Stock1D { name: "bar".into(), length: 6000, trim: 12, kerf: 3, cost: 1.0, available: None };
    let demands = [3440, 3470, 3600, 3650, 3800, 4000]
        .into_iter()
        .flat_map(|length| [length, 5985 - length])
        .map(|length| CutDemand1D { name: length.to_string(), length, quantity: 1 })
        .collect();
    OneDProblem { stock: vec![stock], demands }
}

fn sheet(width: u32, height: u32, kerf: u32, quantity: Option<usize>) -> Sheet2D {
    Sheet2D {
        name: "sheet".into(),
        width,
        height,
        kerf,
        cost: 1.0,
        edge_kerf_relief: false,
        quantity,
    }
}

/// Total area exceeds three sheets. Each rectangle fits a 606 × 403 cell,
/// so a guillotine grid of four columns and three rows with 3 mm gaps
/// gives a four-sheet witness even with rotation disabled.
pub fn millimetre_panels(can_rotate: bool) -> TwoDProblem {
    let demands = (0..48)
        .map(|i| RectDemand2D {
            name: i.to_string(),
            width: 467 + (73 * i + 7) % 140,
            height: 314 + (59 * i + 11) % 90,
            can_rotate,
            quantity: 1,
        })
        .collect();
    TwoDProblem { sheets: vec![sheet(2440, 1220, 3, None)], demands }
}

/// The first pair cannot separate on either axis, even after rotating
/// the second part. Put one on each sheet. Above the 57 × 58 rectangle
/// there is room for three rows of four fillers in a 72 × 39 block.
pub fn dense_sheet(quantity: Option<usize>) -> TwoDProblem {
    let fillers = (0..12).map(|i| (15 + 2 * (i % 4), 12 + i / 4, i % 3 != 0));
    let demands = [(57, 62, false), (57, 58, true)]
        .into_iter()
        .chain(fillers)
        .enumerate()
        .map(|(i, (width, height, can_rotate))| RectDemand2D {
            name: i.to_string(),
            width,
            height,
            can_rotate,
            quantity: 1,
        })
        .collect();
    TwoDProblem { sheets: vec![sheet(100, 100, 0, quantity)], demands }
}

/// The first three boxes exceed the bin width and height in every pair,
/// so their depth intervals must be disjoint. They sum to 110. Stack the
/// last two of these boxes in a second bin and place the twelve fillers
/// in a 90 × 93 × 41 layer above the first box in the first bin.
pub fn dense_bin(quantity: Option<usize>) -> ThreeDProblem {
    let bin =
        Bin3D { name: "bin".into(), width: 100, height: 100, depth: 100, cost: 1.0, quantity };
    let fixed = RotationMask3D::XYZ;
    let flat = fixed.union(RotationMask3D::YXZ);
    let masks = [fixed, RotationMask3D::UPRIGHT, RotationMask3D::ALL];
    let fillers =
        (0..12).map(|i| (21 + i % 4, 29 + 2 * (i / 4), 37 + (7 * i) % 5, masks[i as usize % 3]));
    let demands = [(40, 100, 40, fixed), (70, 100, 40, flat), (70, 100, 30, flat)]
        .into_iter()
        .chain(fillers)
        .enumerate()
        .map(|(i, (width, height, depth, allowed_rotations))| BoxDemand3D {
            name: i.to_string(),
            width,
            height,
            depth,
            allowed_rotations,
            quantity: 1,
        })
        .collect();
    ThreeDProblem { bins: vec![bin], demands }
}
