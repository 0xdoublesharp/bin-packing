//! Search the nine-by-nine-by-nine product family of conservative scales
//! from Fekete & Schepers, Proposition 3, plus the identity on each axis.
//!
//! Give every *orientation* a pointwise envelope M(x) = max_k f_k(x).
//! Replacing an axis by M can only raise an orientation's product, hence
//! also the minimum over fitting rotations and the quantity-weighted sum.
//! One such sum bounds all nine choices for that axis. Two envelopes bound
//! 81 products. These are upper bounds on scores, never packing certificates.

mod patterns;
mod projection;

use super::ThreeDProblem;
use super::conditional::fitting;

// Bound extra work and space even on inputs having one row per copy.
// At most 512 * 6 * 3 * 10 * 4 = 360 KiB of orientation data.
const MAX_ROWS: usize = 512;
const ENVELOPE: usize = 9;
const SCALE: u64 = 840; // lcm(1, ..., 8)
type Charges = [u32; ENVELOPE + 1];
type Triple = [usize; 3];

fn charge([w, h, d]: &[Charges; 3], [i, j, k]: Triple) -> u128 {
    u128::from(u64::from(w[i]) * u64::from(h[j])) * u128::from(d[k])
}

// The comparison harness runs on one thread. Keep its counters separate
// from other tests, with no counter or branch in library builds.
#[cfg(test)]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Probes {
    pub(super) searches: usize,
    pub(super) products: usize,
    pub(super) envelopes: usize,
}

#[cfg(test)]
thread_local! {
    static PROBES: std::cell::Cell<Probes> =
        const { std::cell::Cell::new(Probes { searches: 0, products: 0, envelopes: 0 }) };
}

#[cfg(test)]
pub(super) fn take_probes() -> Probes {
    PROBES.take()
}

// Common denominator 840*C. At a breakpoint (k+1)*x/C integral, the
// scale is x/C itself, otherwise floor((k+1)*x/C)/k. Every numerator
// is at most 840 * 32768, so the table fits in u32 without rounding.
fn charges(edge: u32, capacity: u32) -> Charges {
    let x = u64::from(edge);
    let c = u64::from(capacity);
    let mut values = [(SCALE * x) as u32; ENVELOPE + 1];
    let mut maximum = values[0];
    for (k, value) in values[..ENVELOPE].iter_mut().enumerate().skip(1) {
        let k = k as u64;
        let scaled = (k + 1) * x;
        let rounded = (scaled / c) * c;
        if rounded != scaled {
            *value = (rounded * (SCALE / k)) as u32;
        }
        maximum = maximum.max(*value);
    }
    values[ENVELOPE] = maximum;
    values
}

struct Table {
    rotations: Vec<[Charges; 3]>,
    // Exclusive end of each row's fitting rotations and its multiplicity.
    rows: Vec<(usize, usize)>,
    capacity: u128,
}

impl Table {
    fn new(problem: &ThreeDProblem) -> Option<Self> {
        let [bin] = problem.bins.as_slice() else { return None };
        let n = problem.demands.len();
        if n > MAX_ROWS {
            return None;
        }
        let mut rotations = Vec::with_capacity(6 * n);
        let mut rows = Vec::with_capacity(n);
        for item in &problem.demands {
            let mut seen = [[0; 3]; 6];
            let start = rotations.len();
            for size in fitting(bin, item) {
                let count = rotations.len() - start;
                if seen[..count].contains(&size) {
                    continue;
                }
                seen[count] = size;
                let [w, h, d] = size;
                rotations.push([
                    charges(w, bin.width),
                    charges(h, bin.height),
                    charges(d, bin.depth),
                ]);
            }
            if rotations.len() == start {
                return None;
            }
            rows.push((rotations.len(), item.quantity));
        }
        let capacity = [bin.width, bin.height, bin.depth]
            .map(|c| u128::from(SCALE * u64::from(c)))
            .into_iter()
            .product();
        Some(Self { rotations, rows, capacity })
    }

    // A triple has at most 75 bits, its sum over u32::MAX copies at most 107.
    fn load(&self, i: usize, j: usize, k: usize) -> u128 {
        #[cfg(test)]
        {
            let mut probes = PROBES.get();
            if k == ENVELOPE {
                probes.envelopes += 1;
            } else {
                probes.products += 1;
            }
            PROBES.set(probes);
        }
        let mut sum = 0;
        let mut start = 0;
        for &(end, quantity) in &self.rows {
            let mut least = u128::MAX;
            for rotation in &self.rotations[start..end] {
                least = least.min(charge(rotation, [i, j, k]));
            }
            sum += least * quantity as u128;
            start = end;
        }
        sum
    }

    fn improve(&self, i: usize, j: usize, k: usize, bound: &mut u64) {
        debug_assert!(i < ENVELOPE && j < ENVELOPE && k < ENVELOPE);
        let load = self.load(i, j, k);
        if load > self.capacity * u128::from(*bound) {
            *bound = load.div_ceil(self.capacity) as u64;
        }
    }

    // Find the most expensive scale for one tentative rotation per row.
    // These fixed choices only guide the search. They never certify a bound.
    fn response(&self, selected: &[usize], mut threshold: u128) -> Option<Triple> {
        let score = |triple| {
            selected
                .iter()
                .zip(&self.rows)
                .map(|(&index, &(_, q))| charge(&self.rotations[index], triple) * q as u128)
                .sum::<u128>()
        };
        let mut best = None;
        for i in 0..ENVELOPE {
            if score([i, ENVELOPE, ENVELOPE]) <= threshold {
                continue;
            }
            for j in 0..ENVELOPE {
                if score([i, j, ENVELOPE]) <= threshold {
                    continue;
                }
                for k in 0..ENVELOPE {
                    let load = score([i, j, k]);
                    if load > threshold {
                        threshold = load;
                        best = Some([i, j, k]);
                    }
                }
            }
        }
        best
    }

    // Lift each rotation into a vector of conservative volumes. All
    // coordinates must use the SAME rotation for a physical copy. Sum
    // coordinates before minimizing, then divide by the pooled capacity.
    // Each round is a valid proof, including repeats. At most 111 bits
    // for 16 rounds and u32::MAX copies. No floating-point LP tolerance.
    fn joint_bound(&self, mut bound: u64, target: u64, reverse: bool) -> u64 {
        if self.rows.len() > 16 || self.rows.len() == self.rotations.len() {
            return bound;
        }
        let mut selected: Vec<_> = if reverse {
            self.rows.iter().map(|r| r.0 - 1).collect()
        } else {
            std::iter::once(0).chain(self.rows.iter().map(|r| r.0)).take(self.rows.len()).collect()
        };
        let mut accumulated = vec![0u128; self.rotations.len()];
        for round in 1..=16u128 {
            let Some(triple) = self.response(&selected, self.capacity * u128::from(bound)) else {
                break;
            };
            let mut start = 0;
            let mut total = 0;
            for (choice, &(end, q)) in selected.iter_mut().zip(&self.rows) {
                let mut cheapest = u128::MAX;
                for (j, cost) in accumulated[start..end].iter_mut().enumerate() {
                    *cost += charge(&self.rotations[start + j], triple);
                    if *cost < cheapest {
                        cheapest = *cost;
                        *choice = start + j;
                    }
                }
                total += cheapest * q as u128;
                start = end;
            }
            bound = bound.max(total.div_ceil(round * self.capacity) as u64);
            if bound >= target {
                break;
            }
        }
        bound
    }
}

/// Evaluate the 9³ products in O(9³ × fitting rotations) time, optionally
/// combining up to sixteen. On small repeated orders also try the bounded
/// single-bin relaxation. Stop on reaching a feasible count.
pub(super) fn strengthen<const JOINT: bool>(
    problem: &ThreeDProblem,
    mut bound: u64,
    target: u64,
) -> u64 {
    let Some(table) = Table::new(problem) else { return bound };
    #[cfg(test)]
    {
        let mut probes = PROBES.get();
        probes.searches += 1;
        PROBES.set(probes);
    }
    // The identity diagonal is already in the raw volume bound.
    for i in 1..ENVELOPE {
        table.improve(i, i, i, &mut bound);
        if bound >= target {
            return bound;
        }
    }
    for i in 0..ENVELOPE {
        if table.load(i, ENVELOPE, ENVELOPE) <= table.capacity * u128::from(bound) {
            continue;
        }
        for j in 0..ENVELOPE {
            if table.load(i, j, ENVELOPE) <= table.capacity * u128::from(bound) {
                continue;
            }
            for k in 0..ENVELOPE {
                if i == j && j == k {
                    continue;
                }
                table.improve(i, j, k, &mut bound);
                if bound >= target {
                    return bound;
                }
            }
        }
    }
    if JOINT {
        bound = table.joint_bound(bound, target, false);
        if bound < target
            && let Some(projected) = patterns::bound(table, target)
        {
            bound = bound.max(projected);
        }
    }
    bound
}
