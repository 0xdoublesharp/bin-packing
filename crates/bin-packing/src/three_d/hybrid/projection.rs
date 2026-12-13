//! A separating inequality in the space of fitting rotations.
//!
//! A bin has a nonnegative count for each orientation. Its vector x must
//! satisfy A x <= 1 in every one of the 729 conservative volumes. Maximize
//! a proposed reward on x, allowing fractional copies. The dual suggests
//! a nonnegative mixture of rows of A. No LP result is used as a bound:
//! we replay that mixture in integers, then minimize *after* summing for
//! each orientation. Thus a copy cannot change rotation between tests.

use super::{ENVELOPE, Table, Triple, charge};

const DIRECTIONS: usize = ENVELOPE * ENVELOPE * ENVELOPE;
const PIVOTS: usize = 96;
const UNIT: u32 = 1 << 24;

fn triple(id: usize) -> Triple {
    [id / (ENVELOPE * ENVELOPE), id / ENVELOPE % ENVELOPE, id % ENVELOPE]
}

/// Compact simplex dictionary: one column per rotation, with a slack
/// entering the same column when a constraint binds. The objective row
/// therefore names at most n nonzero dual weights. For n <= 30 rotations
/// each pivot costs O(729 n); storage is O(729 n). A numerical failure
/// or a pivot limit can only weaken the proposed projection.
fn propose(table: &Table, prices: &[u64]) -> Vec<(Triple, u32)> {
    let n = table.rotations.len();
    let stride = n + 1;
    let mut rows = vec![0.0; DIRECTIONS * stride];
    for (id, row) in rows.chunks_exact_mut(stride).enumerate() {
        let direction = triple(id);
        for (cell, rotation) in row.iter_mut().zip(&table.rotations) {
            *cell = charge(rotation, direction) as f64 / table.capacity as f64;
        }
        // Tiny deterministic slack breaks degenerate ratio ties. This
        // affects the search only. Integer replay uses the true capacity.
        row[n] = 1.0 + id as f64 / (1_u64 << 33) as f64;
    }
    let mut gain = vec![0.0; stride];
    let mut start = 0;
    let largest = prices.iter().copied().max().unwrap_or(0).max(1);
    // When all relative rewards round to one, try the stronger question
    // of how many boxes of *any* kind fit together.
    let count = prices.iter().all(|p| 2 * p > largest);
    for (&(end, _), &price) in table.rows.iter().zip(prices) {
        let reward = if count { 1.0 } else { price as f64 / largest as f64 };
        gain[start..end].fill(reward);
        start = end;
    }
    let mut basic: Vec<_> = (0..DIRECTIONS).collect();
    let mut cols: Vec<_> = (DIRECTIONS..DIRECTIONS + n).collect();
    let mut pivot = vec![0.0; stride];
    for _ in 0..PIVOTS {
        let Some(col) =
            (0..n).filter(|&i| gain[i] > 1e-9).max_by(|&i, &j| gain[i].total_cmp(&gain[j]))
        else {
            break;
        };
        let mut ratio = f64::INFINITY;
        let mut leaving = None;
        for (i, row) in rows.chunks_exact(stride).enumerate() {
            if row[col] > 1e-9 && row[n] / row[col] < ratio {
                ratio = row[n] / row[col];
                leaving = Some(i);
            }
        }
        let Some(leave) = leaving else { break };
        let source = &rows[leave * stride..(leave + 1) * stride];
        let inv = source[col].recip();
        for (v, x) in pivot.iter_mut().zip(source) {
            *v = x * inv;
        }
        pivot[col] = inv;
        for (i, row) in rows.chunks_exact_mut(stride).chain([gain.as_mut_slice()]).enumerate() {
            if i == leave {
                row.copy_from_slice(&pivot);
            } else if row[col] != 0.0 {
                let factor = row[col];
                row[col] = 0.0;
                for (v, x) in row.iter_mut().zip(&pivot) {
                    *v -= factor * x;
                }
            }
        }
        std::mem::swap(&mut basic[leave], &mut cols[col]);
    }
    let scale = gain[..n].iter().map(|v| -v).fold(1.0, f64::max);
    cols.into_iter()
        .zip(gain)
        .filter_map(|(id, v)| {
            let weight = ((-v / scale).clamp(0.0, 1.0) * f64::from(UNIT)).round() as u32;
            (id < DIRECTIONS && weight > 0).then(|| (triple(id), weight))
        })
        .collect()
}

/// Return exact row charges and their shared capacity. Each product is
/// below 2^75. At most 30 weights of at most 2^24 give sums below 2^104,
/// so a dot product with five seven-bit counts also fits comfortably.
pub(super) fn project(table: &Table, prices: &[u64]) -> (Vec<u128>, u128) {
    let weights = propose(table, prices);
    let limit = table.capacity * weights.iter().map(|&(_, w)| u128::from(w)).sum::<u128>();
    let mut start = 0;
    let mut costs = Vec::with_capacity(table.rows.len());
    for &(end, _) in &table.rows {
        let least = table.rotations[start..end]
            .iter()
            .map(|r| weights.iter().map(|&(d, w)| charge(r, d) * u128::from(w)).sum::<u128>())
            .min()
            .unwrap_or(0);
        costs.push(least);
        start = end;
    }
    (costs, limit)
}
