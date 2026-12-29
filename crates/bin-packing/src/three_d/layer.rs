//! Horizontal layer-building 3D packing (George & Robinson 1980).
//!
//! The bin is decomposed into a stack of horizontal layers whose heights are
//! chosen from the items themselves: the first item assigned to a layer
//! fixes the layer's thickness at its oriented `y_extent`, and every
//! subsequent item must fit under that thickness. Within a layer, the items
//! lie on the layer floor and are packed by delegating to the shared 2D
//! placement engine (`crate::two_d::place_into_sheet`) on a synthetic
//! sheet whose extents are `(bin.width, bin.depth)`.
//!
//! Five variants share one engine, differing only in the inner 2D backend:
//! `auto`, `max_rects`, `skyline`, `guillotine`, and
//! `best_fit_decreasing_height`. The guillotine variant additionally sets
//! `solution.guillotine = true` on the returned solution.
//!
//! # Known limitation (v1)
//!
//! Layer height is fixed by the *first* (thickest) item assigned to the
//! layer. Items shorter than that thickness sit on the layer floor and the
//! slab above them — up to `layer_height - item.y_extent` per item — is
//! unused. There is no cross-layer infill in v1. Instances with highly
//! mixed y-extents will waste vertical space; prefer `extreme_points*`,
//! `deepest_bottom_left_fill`, or the volume-sorted heuristics when
//! y-axis utilisation matters.

use super::common::{BinPlacements, build_solution, surface_area_u64, volume_u64};
use super::model::{
    Bin3D, ItemInstance3D, Placement3D, Rotation3D, SolverMetrics3D, ThreeDOptions, ThreeDProblem,
    ThreeDSolution,
};
use crate::two_d::{ItemInstance2D, Placement2D, TwoDAlgorithm, TwoDOptions, place_into_sheet};
use crate::{BinPackingError, Result};

/// Solve with layer-building and the `auto` 2D inner backend.
///
/// See the module-level documentation for the known v1 limitation on
/// per-layer y-slab waste.
///
/// # Errors
///
/// Propagates [`crate::BinPackingError::Unsupported`] when the multi-bin
/// loop would exceed [`super::model::MAX_BIN_COUNT_3D`] and any error
/// bubbled up from the inner 2D solver.
pub(super) fn solve_layer_building(
    problem: &ThreeDProblem,
    _options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    solve_with_inner(problem, None, TwoDAlgorithm::Auto, "layer_building")
}

/// Solve with layer-building and the `max_rects` 2D inner backend.
///
/// See the module-level documentation for the known v1 limitation on
/// per-layer y-slab waste.
///
/// # Errors
///
/// See [`solve_layer_building`].
pub(super) fn solve_layer_building_max_rects(
    problem: &ThreeDProblem,
    _options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    solve_with_inner(problem, None, TwoDAlgorithm::MaxRects, "layer_building_max_rects")
}

/// Solve with layer-building and the `skyline` 2D inner backend.
///
/// See the module-level documentation for the known v1 limitation on
/// per-layer y-slab waste.
///
/// # Errors
///
/// See [`solve_layer_building`].
pub(super) fn solve_layer_building_skyline(
    problem: &ThreeDProblem,
    _options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    solve_with_inner(problem, None, TwoDAlgorithm::Skyline, "layer_building_skyline")
}

/// Solve with layer-building and the `guillotine` 2D inner backend.
///
/// Sets `solution.guillotine = true` on the returned solution. See the
/// module-level documentation for the known v1 limitation on per-layer
/// y-slab waste.
///
/// # Errors
///
/// See [`solve_layer_building`].
pub(super) fn solve_layer_building_guillotine(
    problem: &ThreeDProblem,
    _options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    solve_with_inner(problem, None, TwoDAlgorithm::Guillotine, "layer_building_guillotine")
}

/// Solve with layer-building and the `best_fit_decreasing_height` 2D shelf
/// inner backend.
///
/// See the module-level documentation for the known v1 limitation on
/// per-layer y-slab waste.
///
/// # Errors
///
/// See [`solve_layer_building`].
pub(super) fn solve_layer_building_shelf(
    problem: &ThreeDProblem,
    _options: &ThreeDOptions,
) -> Result<ThreeDSolution> {
    solve_with_inner(problem, None, TwoDAlgorithm::BestFitDecreasingHeight, "layer_building_shelf")
}

/// For single-stock portfolios, a complete incumbent wins every tie.
/// Its count is therefore a strict upper limit on useful layer layouts.
pub(super) fn challenge(
    problem: &ThreeDProblem,
    options: &ThreeDOptions,
    best: Option<&ThreeDSolution>,
) -> Result<ThreeDSolution> {
    let limit = best.filter(|s| problem.bins.len() == 1 && s.unplaced.is_empty());
    if options.guillotine_required {
        solve_with_inner(problem, limit, TwoDAlgorithm::Guillotine, "layer_building_guillotine")
    } else {
        solve_with_inner(problem, limit, TwoDAlgorithm::Auto, "layer_building")
    }
}

/// Identity and three Fekete–Schepers scales, in units of the floor
/// dimension. At a breakpoint retain x. Otherwise round the scaled
/// charge down to keep the bound conservative.
fn floor_charges(extent: u32, capacity: u32) -> [u64; 4] {
    let x = u64::from(extent);
    let c = u64::from(capacity);
    let charge = |k: u64| {
        let scaled = (k + 1) * x;
        if scaled.is_multiple_of(c) { x } else { (scaled / c) * c / k }
    };
    [x, charge(1), charge(2), charge(3)]
}

/// Bound the height needed by a *layered* completion in O(16n) time
/// and constant space. The pending list is sorted by decreasing height.
/// At each distinct h, the accumulated footprints need at least L layers
/// of height >= h. Each increase in L forces additional height h, even
/// if the strongest footprint scale changes between thresholds. These
/// restrictions concern only this constructor and never certify a global
/// minimum. A footprint charge is at most 2^30 on validated single stock,
/// and quantities total at most u32::MAX.
fn layers_exceed_height(
    pending: &[OrientedItem],
    bin: &Bin3D,
    remaining_height: u32,
    unopened: usize,
) -> bool {
    let available = u64::from(remaining_height) + unopened as u64 * u64::from(bin.height);
    let capacity = surface_area_u64(bin.width, bin.depth);
    let mut totals = [[0u64; 4]; 4];
    let mut previous = 0;
    let mut required = 0;
    for group in pending.chunk_by(|a, b| a.y_extent == b.y_extent) {
        let h = group[0].y_extent;
        for item in group {
            let xs = floor_charges(item.x_extent, bin.width);
            let zs = floor_charges(item.z_extent, bin.depth);
            for (row, x) in totals.iter_mut().zip(xs) {
                for (total, z) in row.iter_mut().zip(zs) {
                    *total += x * z;
                }
            }
        }
        let layers = totals.iter().flatten().copied().max().unwrap_or(0).div_ceil(capacity);
        required += (layers - previous) * u64::from(h);
        let slots = u64::from(remaining_height / h) + unopened as u64 * u64::from(bin.height / h);
        if required > available || layers > slots {
            return true;
        }
        previous = layers;
    }
    false
}

/// Shared engine backing every `solve_layer_building*` entry point.
///
/// `inner` selects the 2D placement backend used to pack each layer's
/// footprint; `name` is the algorithm string stamped on the returned
/// solution. Items are oriented "as flat as possible" (minimum y-extent),
/// sorted by min y-extent descending, and then greedily swept into layers
/// whose height is fixed by the first item assigned to each layer. A new
/// bin is opened whenever the next layer would overflow the current bin's
/// height or when the 2D backend cannot place any remaining item in the
/// current layer.
fn solve_with_inner(
    problem: &ThreeDProblem,
    incumbent: Option<&ThreeDSolution>,
    inner: TwoDAlgorithm,
    name: &'static str,
) -> Result<ThreeDSolution> {
    // 1. Orient every item "as flat as possible" — chose the rotation that
    //    minimises the y-extent among rotations that fit at least one
    //    declared bin, tiebreaking by `Rotation3D` declaration order. Build
    //    a `Vec<OrientedItem>` so we can re-sort and drain.
    let mut oriented: Vec<OrientedItem> = problem
        .expanded_items()
        .into_iter()
        .map(|item| {
            let flat = flattest_orientation(&item, &problem.bins);
            OrientedItem {
                item,
                rotation: flat.rotation,
                x_extent: flat.x,
                y_extent: flat.y,
                z_extent: flat.z,
            }
        })
        .collect();

    // 2. Sort by min y-extent desc, with a stable tiebreak that orders the
    //    remaining axes by decreasing area so similar-thickness items cluster.
    oriented.sort_by(|a, b| {
        b.y_extent.cmp(&a.y_extent).then_with(|| {
            let area_a = surface_area_u64(a.x_extent, a.z_extent);
            let area_b = surface_area_u64(b.x_extent, b.z_extent);
            area_b.cmp(&area_a)
        })
    });

    // 3. Multi-bin loop. `pending` is the queue of items yet to be placed.
    let mut pending: Vec<OrientedItem> = oriented;
    let mut bin_placements: Vec<BinPlacements> = Vec::new();
    let mut bin_quantity_used: Vec<usize> = vec![0; problem.bins.len()];
    let mut unplaced: Vec<ItemInstance3D> = Vec::new();

    let two_d_options = TwoDOptions::default();

    while !pending.is_empty() {
        // Pick the smallest bin type (by volume) that can fit the first
        // pending item in its chosen orientation. Tiebreak on `Bin3D`
        // declaration order. Honour `Bin3D.quantity` caps.
        let Some(bin_index) =
            pending.iter().find_map(|item| select_bin_for_item(problem, item, &bin_quantity_used))
        else {
            // An exhausted stock type need not block items fitting other types.
            // Only stop when no remaining item has a compatible bin.
            for item in pending.drain(..) {
                unplaced.push(item.item);
            }
            break;
        };

        super::common::check_bin_count_cap(bin_placements.len())?;

        bin_quantity_used[bin_index] = bin_quantity_used[bin_index].saturating_add(1);
        let bin = &problem.bins[bin_index];

        let mut bin_ok_placements: Vec<Placement3D> = Vec::new();
        let mut layer_y_offset: u32 = 0;

        // Keep stuffing layers into this bin until something forces us to
        // open a new bin.
        loop {
            // Keep incompatible items pending for other bin types. The first
            // eligible item is tallest because pending retains its sort order.
            let remaining_height = bin.height.saturating_sub(layer_y_offset);
            let mut eligible = pending
                .iter()
                .enumerate()
                .filter(|(_, item)| {
                    item.y_extent <= remaining_height && bin_contains_item(bin, item)
                })
                .peekable();
            let Some((_, first)) = eligible.peek() else {
                break;
            };
            let layer_height = first.y_extent;
            if let Some(best) = incumbent {
                let opened = bin_placements.len() + 1;
                if opened >= best.bin_count
                    || layers_exceed_height(
                        &pending,
                        bin,
                        remaining_height,
                        best.bin_count - opened - 1,
                    )
                {
                    return Ok(best.clone());
                }
            }

            // Build the synthetic 2D input. The 2D `height` axis maps
            // onto the 3D depth axis.
            let items_2d = layer_items(eligible, bin, inner);

            let (placements_2d, _leftover_2d) =
                place_into_sheet(&items_2d, bin.width, bin.depth, inner, &two_d_options)?;

            if !recover_layer(
                &placements_2d,
                &mut pending,
                &mut layer_y_offset,
                layer_height,
                bin.height,
                &mut bin_ok_placements,
            )? {
                break;
            }
        }

        // A compatible first item was selected and recover_layer
        // rejects a floor solver that makes no progress on a fresh bin.
        debug_assert!(!bin_ok_placements.is_empty());
        bin_placements.push((bin_index, bin_ok_placements));
    }

    let notes = vec![format!(
        "{name}: {} bin(s), {} unplaced; per-layer y-slab above short items is not infilled (v1)",
        bin_placements.len(),
        unplaced.len(),
    )];

    let metrics = SolverMetrics3D {
        iterations: 1,
        explored_states: 0,
        extreme_points_generated: 0,
        branch_and_bound_nodes: 0,
        notes,
    };

    let guillotine = matches!(inner, TwoDAlgorithm::Guillotine);
    build_solution(name, &problem.bins, bin_placements, unplaced, metrics, guillotine)
}

/// O(n) in eligible items. With fixed orientations and one sheet, the
/// stable 2D sorts keep each consecutive run together. After a failed copy
/// every further copy in that run fails in the same state, including on
/// each guillotine beam branch. Keep one beyond the area bound so Auto
/// cannot switch to a complete-sheet shortcut. This preserves the ranking
/// within a fixed portfolio. The smaller list may change which 2D methods
/// meet the dispatch thresholds.
/// Revisit this if single-stock 2D selection starts looking ahead at the
/// remaining demand or Auto randomizes ties between identical footprints.
fn layer_items<'a>(
    eligible: impl Iterator<Item = (usize, &'a OrientedItem)> + Clone,
    bin: &Bin3D,
    inner: TwoDAlgorithm,
) -> Vec<ItemInstance2D> {
    // Auto's multistart can shuffle transposed footprints tied on area
    // and longest side. Preserve its entire random-key sequence if both
    // wide and tall footprints are present.
    let trim = inner != TwoDAlgorithm::Auto
        || eligible.clone().all(|(_, item)| item.x_extent >= item.z_extent)
        || eligible.clone().all(|(_, item)| item.x_extent <= item.z_extent);
    let floor = surface_area_u64(bin.width, bin.depth);
    let mut previous = None;
    let mut run_area = 0_u64;
    let mut items = Vec::new();
    for (idx, item) in eligible {
        let footprint = (item.x_extent, item.z_extent);
        if previous != Some(footprint) {
            previous = Some(footprint);
            run_area = 0;
        }
        if trim && run_area > floor {
            continue;
        }
        run_area = run_area.saturating_add(surface_area_u64(item.x_extent, item.z_extent));
        items.push(ItemInstance2D {
            fixed_rotation: None,
            name: format!("__layer_item_{idx}__"),
            width: item.x_extent,
            height: item.z_extent,
            can_rotate: false,
        });
    }
    items
}

/// Commit a layer and report whether another layer can be attempted.
/// An empty layer can finish a partially filled bin. An empty first layer
/// would repeat the same work forever.
fn recover_layer(
    placements_2d: &[Placement2D],
    pending: &mut Vec<OrientedItem>,
    layer_y_offset: &mut u32,
    layer_height: u32,
    bin_height: u32,
    bin_ok_placements: &mut Vec<Placement3D>,
) -> Result<bool> {
    if placements_2d.is_empty() {
        if bin_ok_placements.is_empty() {
            return Err(BinPackingError::InvalidSolution {
                reason: "layer backend could not place any compatible item in an empty bin".into(),
            });
        }
        return Ok(false);
    }
    // Map each synthetic 2D placement name back to the exact
    // pending item index. Demand names are not required to be
    // unique, so name-based occurrence matching is not safe here.
    let mut consumed_mask = vec![false; pending.len()];
    for p2d in placements_2d {
        let idx = parse_layer_item_index(&p2d.name)
            .filter(|&i| i < pending.len() && !consumed_mask[i])
            .ok_or_else(|| BinPackingError::InvalidSolution {
                reason: "layer backend returned an unknown or repeated item".into(),
            })?;
        consumed_mask[idx] = true;
        bin_ok_placements.push(build_placement(p2d, &pending[idx], *layer_y_offset));
    }

    let mut retain_cursor: usize = 0;
    pending.retain(|_| {
        let keep = !consumed_mask[retain_cursor];
        retain_cursor += 1;
        keep
    });
    *layer_y_offset = layer_y_offset.saturating_add(layer_height);
    Ok(*layer_y_offset < bin_height)
}

/// Convert a 2D placement on the bin floor into a 3D placement at the
/// layer's `y` offset. Uses the item's pre-computed flat orientation for
/// the y-extent and rotation fields.
fn build_placement(p2d: &Placement2D, oi: &OrientedItem, layer_y_offset: u32) -> Placement3D {
    Placement3D {
        name: oi.item.name.clone(),
        x: p2d.x,
        y: layer_y_offset,
        z: p2d.y,
        width: p2d.width,
        height: oi.y_extent,
        depth: p2d.height,
        rotation: oi.rotation,
    }
}

/// Pick the smallest-volume bin type that can physically contain `item` in
/// its flat orientation and still has remaining quantity. Ties break on
/// `Bin3D` declaration order.
fn select_bin_for_item(
    problem: &ThreeDProblem,
    item: &OrientedItem,
    bin_quantity_used: &[usize],
) -> Option<usize> {
    let mut best: Option<(usize, u64)> = None;
    for (bin_index, bin) in problem.bins.iter().enumerate() {
        if let Some(cap) = bin.quantity
            && bin_quantity_used[bin_index] >= cap
        {
            continue;
        }
        if !bin_contains_item(bin, item) {
            continue;
        }
        let volume = volume_u64(bin.width, bin.height, bin.depth);
        match best {
            None => best = Some((bin_index, volume)),
            Some((_, current_volume)) if volume < current_volume => {
                best = Some((bin_index, volume));
            }
            Some(_) => {}
        }
    }
    best.map(|(index, _)| index)
}

fn parse_layer_item_index(name: &str) -> Option<usize> {
    name.strip_prefix("__layer_item_")
        .and_then(|rest| rest.strip_suffix("__"))
        .and_then(|index| index.parse::<usize>().ok())
}

/// Whether the bin can hold the item under its flat orientation.
fn bin_contains_item(bin: &Bin3D, item: &OrientedItem) -> bool {
    item.x_extent <= bin.width && item.y_extent <= bin.height && item.z_extent <= bin.depth
}

/// The "flattest" orientation of an item — the rotation that minimises the
/// `y` extent. Ties break on [`Rotation3D`] declaration order.
struct FlatOrientation {
    rotation: Rotation3D,
    x: u32,
    y: u32,
    z: u32,
}

fn flattest_orientation(item: &ItemInstance3D, bins: &[Bin3D]) -> FlatOrientation {
    let mut best: Option<FlatOrientation> = None;
    let mut fallback: Option<FlatOrientation> = None;
    for (rotation, x, y, z) in item.orientations() {
        let candidate = FlatOrientation { rotation, x, y, z };
        let replace_fallback = match &fallback {
            None => true,
            Some(current) => y < current.y,
        };
        if replace_fallback {
            fallback = Some(FlatOrientation { rotation, x, y, z });
        }
        if !bins.iter().any(|bin| x <= bin.width && y <= bin.height && z <= bin.depth) {
            continue;
        }
        let take = match &best {
            None => true,
            Some(current) => y < current.y,
        };
        if take {
            best = Some(candidate);
        }
    }
    // `orientations()` always yields at least one rotation because the
    // demand-level validator rejects empty rotation masks.
    match best.or(fallback) {
        Some(flat) => flat,
        None => FlatOrientation {
            rotation: Rotation3D::Xyz,
            x: item.width,
            y: item.height,
            z: item.depth,
        },
    }
}

/// An item paired with its flat orientation.
#[derive(Clone)]
struct OrientedItem {
    item: ItemInstance3D,
    rotation: Rotation3D,
    x_extent: u32,
    y_extent: u32,
    z_extent: u32,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::three_d::model::{
        Bin3D, BoxDemand3D, RotationMask3D, ThreeDAlgorithm, ThreeDOptions, ThreeDProblem,
    };

    fn problem_one_box() -> ThreeDProblem {
        ThreeDProblem {
            bins: vec![Bin3D {
                name: "b".into(),
                width: 10,
                height: 10,
                depth: 10,
                cost: 1.0,
                quantity: None,
            }],
            demands: vec![BoxDemand3D {
                name: "a".into(),
                width: 4,
                height: 4,
                depth: 4,
                quantity: 1,
                allowed_rotations: RotationMask3D::ALL,
            }],
        }
    }

    #[test]
    fn every_small_floor_chain_preserves_all_four_capacities() {
        fn enumerate(c: u32, room: u32, min: u32, used: [u64; 4]) {
            assert!(used.into_iter().all(|v| v <= u64::from(c)));
            for next in min..=room {
                let charge = floor_charges(next, c);
                let sums = std::array::from_fn(|i| used[i] + charge[i]);
                enumerate(c, room - next, next, sums);
            }
        }
        for capacity in 1..=22 {
            enumerate(capacity, capacity, 1, [0; 4]);
        }
    }

    #[test]
    fn height_cutoff_combines_footprint_bounds_and_per_bin_slots() {
        let problem = problem_one_box();
        let bin = &problem.bins[0];
        let item = problem.expanded_items().pop().expect("one box");
        let tall =
            OrientedItem { item, rotation: Rotation3D::Xyz, x_extent: 6, y_extent: 6, z_extent: 6 };
        // Three such squares occupy just 108 units of floor area, but at
        // most one fits per layer and at most one tall layer fits per bin.
        let trio = vec![tall.clone(); 3];
        assert!(layers_exceed_height(&trio, bin, 10, 1));
        assert!(!layers_exceed_height(&trio, bin, 6, 2));
        // One tall and two short layers need exactly ten height units.
        let short = OrientedItem { y_extent: 2, ..tall.clone() };
        let mixed = [tall, short.clone(), short];
        assert!(layers_exceed_height(&mixed, bin, 9, 0));
        assert!(!layers_exceed_height(&mixed, bin, 10, 0));
    }

    #[test]
    fn bounded_layer_search_keeps_every_strict_improvement() {
        for seed in 0..12 {
            let mut problem = problem_one_box();
            problem.demands = (0..6)
                .map(|i| BoxDemand3D {
                    name: i.to_string(),
                    width: 2 + (i * 7 + seed) % 9,
                    height: 2 + (i * 5 + seed) % 7,
                    depth: 3 + (i * 3 + seed) % 6,
                    quantity: 2,
                    allowed_rotations: if i % 2 == 0 {
                        RotationMask3D::ALL
                    } else {
                        RotationMask3D::XYZ
                    },
                })
                .collect();
            for guillotine_required in [true, false] {
                let opts = ThreeDOptions { guillotine_required, ..Default::default() };
                let seed = super::super::guillotine::solve_guillotine_3d(&problem, &opts)
                    .expect("beam seed");
                let ordinary = challenge(&problem, &opts, None).expect("complete layer search");
                let bounded =
                    challenge(&problem, &opts, Some(&seed)).expect("bounded layer search");
                if ordinary.is_better_than(&seed) {
                    assert_eq!(ordinary, bounded);
                } else {
                    assert!(bounded == seed || bounded == ordinary);
                }
            }
        }
    }

    #[test]
    fn trimming_a_run_preserves_partial_sheet_order_and_indices() {
        let problem = problem_one_box();
        let bin = &problem.bins[0];
        let item = problem.expanded_items().pop().expect("one item");
        let square =
            OrientedItem { item, rotation: Rotation3D::Xyz, x_extent: 4, y_extent: 4, z_extent: 4 };
        let mut pending = vec![OrientedItem { x_extent: 6, ..square.clone() }; 10];
        pending.push(square);
        let full: Vec<_> = pending
            .iter()
            .enumerate()
            .map(|(idx, item)| ItemInstance2D {
                name: format!("__layer_item_{idx}__"),
                width: item.x_extent,
                height: item.z_extent,
                fixed_rotation: None,
                can_rotate: false,
            })
            .collect();
        for inner in [
            TwoDAlgorithm::Auto,
            TwoDAlgorithm::MaxRects,
            TwoDAlgorithm::Skyline,
            TwoDAlgorithm::Guillotine,
            TwoDAlgorithm::BestFitDecreasingHeight,
        ] {
            let trimmed = layer_items(pending.iter().enumerate(), bin, inner);
            assert_eq!(trimmed.len(), 6);
            assert_eq!(trimmed[5], full[10]);
            let pack = |items: &[ItemInstance2D]| {
                place_into_sheet(items, bin.width, bin.depth, inner, &TwoDOptions::default())
                    .expect("pack layer")
                    .0
            };
            assert_eq!(pack(&trimmed), pack(&full), "{inner:?}");
        }
        // A transposed tie can make multistart depend on the input length.
        pending[10].z_extent = 6;
        let tied = layer_items(pending.iter().enumerate(), bin, TwoDAlgorithm::Auto);
        assert_eq!(tied.len(), pending.len());
    }

    #[test]
    fn layer_building_places_single_box() {
        let solution = solve_layer_building(&problem_one_box(), &ThreeDOptions::default())
            .expect("solve layer_building");
        assert!(solution.unplaced.is_empty(), "unexpected unplaced: {:?}", solution.unplaced);
        assert_eq!(solution.bin_count, 1);
        assert_eq!(solution.algorithm, "layer_building");
        assert!(!solution.guillotine);
        assert_eq!(solution.layouts.len(), 1);
        let layout = &solution.layouts[0];
        assert_eq!(layout.placements.len(), 1);
        let placement = &layout.placements[0];
        assert_eq!(placement.y, 0);
        assert_eq!(placement.width, 4);
        assert_eq!(placement.height, 4);
        assert_eq!(placement.depth, 4);
    }

    #[test]
    fn layer_building_preserves_items_for_other_bin_types() {
        let problem = ThreeDProblem {
            bins: [(1, 4, Some(1)), (3, 1, None)]
                .map(|(width, height, quantity)| Bin3D {
                    name: width.to_string(),
                    width,
                    height,
                    depth: 1,
                    cost: 1.0,
                    quantity,
                })
                .to_vec(),
            demands: [(1, 4, 2), (3, 1, 1)]
                .map(|(width, height, quantity)| BoxDemand3D {
                    name: "same".into(),
                    width,
                    height,
                    depth: 1,
                    quantity,
                    allowed_rotations: RotationMask3D::XYZ,
                })
                .to_vec(),
        };
        let result = solve_layer_building(&problem, &ThreeDOptions::default()).expect("solve");
        assert_eq!(result.bin_count, 2);
        assert_eq!(result.unplaced.len(), 1);
        assert_eq!(result.unplaced[0].height, 4);
        assert_eq!(result.total_waste_volume, 0);
    }

    #[test]
    fn layer_building_opens_second_bin_when_full() {
        // A 5x5x5 bin with only a single 5x5x5 cube worth of floor space
        // plus a cap on one layer. Asking for two cubes forces a second bin.
        let problem = ThreeDProblem {
            bins: vec![Bin3D {
                name: "b".into(),
                width: 5,
                height: 5,
                depth: 5,
                cost: 1.0,
                quantity: None,
            }],
            demands: vec![BoxDemand3D {
                name: "a".into(),
                width: 5,
                height: 5,
                depth: 5,
                quantity: 2,
                allowed_rotations: RotationMask3D::XYZ,
            }],
        };
        let solution =
            solve_layer_building(&problem, &ThreeDOptions::default()).expect("solve multi bin");
        assert!(solution.unplaced.is_empty());
        assert_eq!(solution.bin_count, 2);
    }

    #[test]
    fn layer_building_respects_non_xyz_rotation() {
        // Declared (w=10, h=10, d=3) in a (10x3x10) bin. The XYZ rotation
        // has y_extent = 10 > bin.height = 3 and cannot fit; the flattest
        // orientation is `Xzy` which produces extents (10, 3, 10) — a
        // rotation different from identity — and does fit. The test
        // exercises the rotation-lookup path that maps 2D placements
        // back to 3D rotations.
        let problem = ThreeDProblem {
            bins: vec![Bin3D {
                name: "b".into(),
                width: 10,
                height: 3,
                depth: 10,
                cost: 1.0,
                quantity: None,
            }],
            demands: vec![BoxDemand3D {
                name: "a".into(),
                width: 10,
                height: 10,
                depth: 3,
                quantity: 1,
                allowed_rotations: RotationMask3D::ALL,
            }],
        };
        let solution = solve_layer_building(&problem, &ThreeDOptions::default())
            .expect("solve non-xyz rotation");
        assert!(solution.unplaced.is_empty());
        assert_eq!(solution.bin_count, 1);
        let placement = &solution.layouts[0].placements[0];
        assert_ne!(placement.rotation, Rotation3D::Xyz);
        assert_eq!(placement.height, 3, "item should lie flat along the y-axis");
    }

    #[test]
    fn layer_building_chooses_flattest_orientation_that_fits_a_bin() {
        let problem = ThreeDProblem {
            bins: vec![Bin3D {
                name: "b".into(),
                width: 1,
                height: 6,
                depth: 1,
                cost: 1.0,
                quantity: None,
            }],
            demands: vec![BoxDemand3D {
                name: "a".into(),
                width: 6,
                height: 1,
                depth: 1,
                quantity: 1,
                allowed_rotations: RotationMask3D::ALL,
            }],
        };
        let solution = solve_layer_building(&problem, &ThreeDOptions::default())
            .expect("solve bin-feasible rotation");
        assert!(solution.unplaced.is_empty());
        let placement = &solution.layouts[0].placements[0];
        assert_eq!((placement.width, placement.height, placement.depth), (1, 6, 1));
    }

    #[test]
    fn layer_building_variants_emit_expected_algorithm_names() {
        let problem = ThreeDProblem {
            bins: vec![Bin3D {
                name: "b".into(),
                width: 10,
                height: 10,
                depth: 10,
                cost: 1.0,
                quantity: None,
            }],
            demands: vec![BoxDemand3D {
                name: "a".into(),
                width: 3,
                height: 3,
                depth: 3,
                quantity: 4,
                allowed_rotations: RotationMask3D::ALL,
            }],
        };
        let cases = [
            ("layer_building", ThreeDAlgorithm::LayerBuilding),
            ("layer_building_max_rects", ThreeDAlgorithm::LayerBuildingMaxRects),
            ("layer_building_skyline", ThreeDAlgorithm::LayerBuildingSkyline),
            ("layer_building_guillotine", ThreeDAlgorithm::LayerBuildingGuillotine),
            ("layer_building_shelf", ThreeDAlgorithm::LayerBuildingShelf),
        ];
        for (expected_name, algorithm) in cases {
            let solution = crate::three_d::solve_3d(
                problem.clone(),
                ThreeDOptions { algorithm, ..Default::default() },
            )
            .expect("dispatch layer variant");
            assert_eq!(solution.algorithm, expected_name);
            assert!(solution.unplaced.is_empty(), "{expected_name}");
            assert!(solution.bin_count >= 1, "{expected_name}");
        }
    }

    #[test]
    fn layer_building_guillotine_sets_guillotine_flag() {
        let problem = ThreeDProblem {
            bins: vec![Bin3D {
                name: "b".into(),
                width: 10,
                height: 10,
                depth: 10,
                cost: 1.0,
                quantity: None,
            }],
            demands: vec![BoxDemand3D {
                name: "a".into(),
                width: 3,
                height: 3,
                depth: 3,
                quantity: 2,
                allowed_rotations: RotationMask3D::ALL,
            }],
        };
        let solution = solve_layer_building_guillotine(&problem, &ThreeDOptions::default())
            .expect("solve guillotine");
        assert!(solution.guillotine);
        assert_eq!(solution.algorithm, "layer_building_guillotine");

        let not_guillotine = solve_layer_building(&problem, &ThreeDOptions::default())
            .expect("solve non-guillotine");
        assert!(!not_guillotine.guillotine);
    }

    #[test]
    fn empty_internal_rotation_mask_retains_original_dimensions() {
        let p = problem_one_box();
        let mut item = p.expanded_items().pop().expect("box");
        item.allowed_rotations = RotationMask3D::NONE;
        (item.width, item.height, item.depth) = (3, 4, 5);
        let flat = flattest_orientation(&item, &p.bins);
        assert_eq!((flat.rotation, flat.x, flat.y, flat.z), (Rotation3D::Xyz, 3, 4, 5));
    }

    #[test]
    fn layer_recovery_checks_progress_and_pending_identity() {
        let item = problem_one_box().expanded_items().pop().expect("single cube");
        let mut pending = vec![
            OrientedItem {
                item,
                rotation: Rotation3D::Xyz,
                x_extent: 4,
                y_extent: 4,
                z_extent: 4,
            };
            2
        ];
        let floor = Placement2D {
            name: "__layer_item_0__".into(),
            x: 0,
            y: 0,
            width: 4,
            height: 4,
            rotated: false,
        };
        let mut y = 0;
        assert!(recover_layer(&[], &mut pending, &mut y, 4, 8, &mut vec![]).is_err());
        let unknown = Placement2D { name: "__layer_item_2__".into(), ..floor.clone() };
        assert!(recover_layer(&[unknown], &mut pending, &mut y, 4, 8, &mut vec![]).is_err());
        assert!(
            recover_layer(&[floor.clone(), floor.clone()], &mut pending, &mut y, 4, 8, &mut vec![])
                .is_err()
        );
        assert_eq!(y, 0);
        let mut output = vec![];
        assert!(
            recover_layer(std::slice::from_ref(&floor), &mut pending, &mut y, 4, 8, &mut output)
                .expect("first layer")
        );
        assert!(!recover_layer(&[], &mut pending, &mut y, 4, 8, &mut output).expect("end bin"));
        assert_eq!((pending.len(), output.len(), y), (1, 1, 4));
        assert!(
            !recover_layer(&[floor], &mut pending, &mut y, 4, 8, &mut output).expect("full bin")
        );
        assert_eq!((pending.len(), output.len(), y), (0, 2, 8));
    }

    #[test]
    fn later_smaller_bin_wins_when_both_accept_the_footprint() {
        let mut p = problem_one_box();
        p.bins.push(Bin3D { name: "small".into(), width: 4, ..p.bins[0].clone() });
        let solution = solve_layer_building(&p, &ThreeDOptions::default()).expect("solve");
        assert_eq!(solution.layouts[0].bin_name, "small");
    }

    #[test]
    fn a_shortage_does_not_bound_the_number_of_layers() {
        let mut p = problem_one_box();
        p.bins[0].quantity = Some(1);
        p.demands[0].quantity = 9;
        let opts = ThreeDOptions::default();
        let partial = solve_layer_building(&p, &opts).expect("partial");
        assert!(!partial.unplaced.is_empty());
        p.bins[0].quantity = None;
        let complete = challenge(&p, &opts, Some(&partial)).expect("unlimited");
        assert!(complete.unplaced.is_empty());
        assert_eq!(complete.bin_count, 2);
    }

    #[test]
    fn one_bin_incumbent_does_not_rule_out_less_waste_with_other_stock() {
        let mut p = problem_one_box();
        let opts = ThreeDOptions::default();
        let seed = solve_layer_building(&p, &opts).expect("large stock");
        p.bins.push(Bin3D {
            name: "exact".into(),
            width: 4,
            height: 4,
            depth: 4,
            ..p.bins[0].clone()
        });
        let result = challenge(&p, &opts, Some(&seed)).expect("mixed stock");
        assert_eq!(result.bin_count, 1);
        assert_eq!(result.total_waste_volume, 0);
        assert!(result.is_better_than(&seed));
    }
}
