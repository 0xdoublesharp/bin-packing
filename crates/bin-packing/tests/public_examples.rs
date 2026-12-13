#[cfg(feature = "one-d")]
#[test]
fn bars() -> bin_packing::Result<()> {
    use bin_packing::one_d::{
        CutDemand1D, OneDAlgorithm, OneDOptions, OneDProblem, Stock1D, solve_1d,
    };

    let problem = OneDProblem {
        stock: vec![Stock1D {
            name: "96in bar".into(),
            length: 96,
            kerf: 1,
            trim: 0,
            cost: 1.0,
            available: None,
        }],
        demands: vec![
            CutDemand1D { name: "rail".into(), length: 45, quantity: 2 },
            CutDemand1D { name: "brace".into(), length: 30, quantity: 2 },
        ],
    };

    let solution =
        solve_1d(problem, OneDOptions { algorithm: OneDAlgorithm::Auto, ..Default::default() })?;

    assert_eq!(solution.stock_count, solution.layouts.len());
    assert!(!solution.layouts.is_empty());
    assert!(solution.unplaced.is_empty());
    Ok(())
}

#[cfg(feature = "two-d")]
#[test]
fn sheets() -> bin_packing::Result<()> {
    use bin_packing::two_d::{
        RectDemand2D, Sheet2D, TwoDAlgorithm, TwoDOptions, TwoDProblem, solve_2d,
    };

    let problem = TwoDProblem {
        sheets: vec![Sheet2D {
            name: "plywood".into(),
            width: 96,
            height: 48,
            cost: 1.0,
            quantity: None,
            kerf: 2,
            edge_kerf_relief: false,
        }],
        demands: vec![
            RectDemand2D {
                name: "panel-a".into(),
                width: 24,
                height: 18,
                quantity: 4,
                can_rotate: true,
            },
            RectDemand2D {
                name: "panel-b".into(),
                width: 12,
                height: 12,
                quantity: 6,
                can_rotate: true,
            },
        ],
    };

    let solution = solve_2d(
        problem,
        TwoDOptions { algorithm: TwoDAlgorithm::Auto, seed: Some(42), ..Default::default() },
    )?;

    assert_eq!(solution.sheet_count, solution.layouts.len());
    assert!(!solution.layouts.is_empty());
    assert!(solution.unplaced.is_empty());
    Ok(())
}

#[cfg(feature = "three-d")]
#[test]
fn crates() -> bin_packing::Result<()> {
    use bin_packing::three_d::{
        Bin3D, BoxDemand3D, RotationMask3D, ThreeDAlgorithm, ThreeDOptions, ThreeDProblem, solve_3d,
    };

    let problem = ThreeDProblem {
        bins: vec![Bin3D {
            name: "pallet".into(),
            width: 120,
            height: 100,
            depth: 80,
            cost: 1.0,
            quantity: None,
        }],
        demands: vec![
            BoxDemand3D {
                name: "carton-a".into(),
                width: 30,
                height: 25,
                depth: 20,
                quantity: 6,
                allowed_rotations: RotationMask3D::ALL,
            },
            BoxDemand3D {
                name: "carton-b".into(),
                width: 20,
                height: 15,
                depth: 10,
                quantity: 8,
                allowed_rotations: RotationMask3D::UPRIGHT,
            },
        ],
    };

    let solution = solve_3d(
        problem,
        ThreeDOptions { algorithm: ThreeDAlgorithm::Auto, seed: Some(42), ..Default::default() },
    )?;

    assert_eq!(solution.bin_count, solution.layouts.len());
    assert!(!solution.layouts.is_empty());
    assert!(solution.unplaced.is_empty());
    Ok(())
}

#[cfg(feature = "two-d")]
#[test]
fn adaptive_bound() -> Result<(), bin_packing::BinPackingError> {
    use bin_packing::two_d::{
        RectDemand2D, Sheet2D, TwoDOptions, TwoDProblem,
        adaptive::{AdaptiveOptions2D, solve_2d_refined, solve_2d_restarted},
    };

    let job = TwoDProblem {
        sheets: vec![Sheet2D {
            name: "stock".into(),
            width: 4,
            height: 4,
            cost: 1.0,
            quantity: None,
            kerf: 0,
            edge_kerf_relief: false,
        }],
        demands: [(3, 1), (2, 2), (3, 2)]
            .into_iter()
            .enumerate()
            .map(|(i, (width, height))| RectDemand2D {
                name: format!("part{i}"),
                width,
                height,
                quantity: 1,
                can_rotate: false,
            })
            .collect(),
    };
    let options = AdaptiveOptions2D {
        solver: TwoDOptions { guillotine_required: true, ..Default::default() },
        max_candidates: 2,
        ..Default::default()
    };
    let restarted = solve_2d_restarted(job.clone(), options.clone())?;
    let refined = solve_2d_refined(job, options)?;

    assert_eq!((restarted.lower_bound, restarted.solution.sheet_count), (1, 2));
    assert_eq!((refined.lower_bound, refined.solution.sheet_count), (2, 2));
    assert!(refined.count_optimal);
    Ok(())
}
