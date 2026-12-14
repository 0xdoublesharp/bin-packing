//! Try a small exact cover after rounding a cutting-stock basis.
//!
//! Each bit denotes a physical cut. Spend slack on pairs or on one
//! longer pattern, and otherwise use exact triples and quadruples.
//! This deliberately incomplete catalogue is only a constructor.

use super::Cut;

#[derive(Clone, Copy)]
struct Pattern {
    bits: u64,
    loss: u32,
    // If a cut's identical predecessor is still available, take that
    // copy first. A pattern may itself contain the predecessor.
    before: u64,
}

struct Catalogue {
    patterns: Vec<Pattern>,
    by_cut: Vec<Vec<u16>>,
    repeated: u64,
}

impl Catalogue {
    /// O(n⁴) enumeration with n ≤ 64, then one O(m log m) sort.
    /// Store at most 16,384 patterns plus four 16-bit indices per pattern.
    fn build(cuts: &[Cut], cap: u32, waste: u32) -> Option<Self> {
        let n = cuts.len();
        let w = |i: usize| cuts[i].weight;
        let repeated = (1..n).filter(|&i| w(i) == w(i - 1)).fold(0u64, |bits, i| bits | (1 << i));
        let mut patterns = Vec::new();
        let mut store = |bits: u64, loss: u32| {
            if patterns.len() == 16_384 {
                return None;
            }
            let before = ((bits & repeated) >> 1) & !bits;
            patterns.push(Pattern { bits, loss, before });
            Some(())
        };
        for a in 0..n {
            for b in a + 1..n {
                let Some(rem) = cap.checked_sub(w(a) + w(b)) else { break };
                let mask = (1 << a) | (1 << b);
                if rem <= waste {
                    store(mask, rem)?;
                }
                for c in b + 1..n {
                    let Some(last) = rem.checked_sub(w(c)) else { break };
                    let triple = mask | (1 << c);
                    if last == 0 || last == waste {
                        store(triple, last)?;
                    }
                    if last < w(c) {
                        continue;
                    }
                    for d in c + 1..n {
                        let Some(loss) = last.checked_sub(w(d)) else { break };
                        if loss == 0 || loss == waste {
                            store(triple | (1 << d), loss)?;
                        }
                    }
                }
            }
        }
        patterns.sort_unstable_by_key(|p| (p.loss, p.bits.count_ones(), !p.bits));
        let mut by_cut = vec![vec![]; n];
        for (index, pattern) in patterns.iter().enumerate() {
            let mut bits = pattern.bits;
            while bits != 0 {
                by_cut[bits.trailing_zeros() as usize].push(index as u16);
                bits &= bits - 1;
            }
        }
        Some(Self { patterns, by_cut, repeated })
    }

    /// Branch on the cut with the fewest affordable patterns. Visiting
    /// a node costs at most one scan of the incidence lists plus the
    /// shortest eligible row. Each child removes at least two bits.
    fn search(
        &self,
        mask: u64,
        bars: usize,
        waste: u32,
        nodes: &mut usize,
        out: &mut Vec<u64>,
    ) -> bool {
        if bars == 0 {
            return mask == 0 && waste == 0;
        }
        let n = mask.count_ones() as usize;
        if n < 2 * bars || n > 4 * bars || *nodes == 0 {
            return false;
        }
        *nodes -= 1;
        let matches = |p: &Pattern| {
            p.before & mask == 0
                && p.bits & mask == p.bits
                && p.loss <= waste
                && (2 * (bars - 1)..=4 * (bars - 1)).contains(&(n - p.bits.count_ones() as usize))
        };
        let mut todo = mask & !(mask << 1 & self.repeated);
        let mut best = usize::MAX;
        let mut winner = 0;
        while todo != 0 {
            let i = todo.trailing_zeros() as usize;
            todo &= todo - 1;
            let hits = self.by_cut[i]
                .iter()
                .filter(|&&id| matches(&self.patterns[usize::from(id)]))
                .take(best)
                .count();
            if hits == 0 {
                return false;
            }
            if hits < best {
                best = hits;
                winner = i;
            }
        }
        for &id in &self.by_cut[winner] {
            let p = &self.patterns[usize::from(id)];
            if matches(p) && self.search(mask ^ p.bits, bars - 1, waste - p.loss, nodes, out) {
                out.push(p.bits);
                return true;
            }
        }
        false
    }
}

/// Cover sorted residual cuts with exactly the number of bars still
/// available at the lower bound. A miss leaves the usual repair intact.
pub(super) fn cover(cuts: &[Cut], cap: u32, goal: usize) -> Option<Vec<Vec<Cut>>> {
    let n = cuts.len();
    if n == 0 || n > 64 || cap > 2048 || goal < n.div_ceil(4) || goal > n / 2 {
        return None;
    }
    let capacity = cap.saturating_mul(goal as u32);
    let waste = capacity.checked_sub(cuts.iter().map(|c| c.weight).sum())?;
    let catalogue = Catalogue::build(cuts, cap, waste)?;
    let mut out = Vec::with_capacity(goal);
    if !catalogue.search(u64::MAX >> (64 - n), goal, waste, &mut 256, &mut out) {
        return None;
    }
    Some(
        out.into_iter()
            .map(|mut bits| {
                let mut bar = Vec::with_capacity(bits.count_ones() as usize);
                while bits != 0 {
                    bar.push(cuts[bits.trailing_zeros() as usize]);
                    bits &= bits - 1;
                }
                bar
            })
            .collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cuts(weights: &[u32]) -> Vec<Cut> {
        weights.iter().enumerate().map(|(id, &weight)| Cut { id, weight }).collect()
    }

    #[test]
    fn repeated_lengths_keep_distinct_identities_and_spend_only_available_slack() {
        for (pieces, bars) in [(cuts(&[1, 1, 2, 3, 4, 4, 4, 5, 5]), 3), (cuts(&[5; 64]), 32)] {
            let layout = cover(&pieces, 10, bars).expect("tight cover");
            assert_eq!(layout.len(), bars);
            assert!(layout.iter().all(|bar| bar.iter().map(|c| c.weight).sum::<u32>() <= 10));
            let mut ids: Vec<_> = layout.iter().flatten().map(|c| c.id).collect();
            ids.sort_unstable();
            assert!(ids.into_iter().eq(0..pieces.len()));
        }
        assert!(cover(&cuts(&[5; 65]), 10, 33).is_none());
        // Too many equivalent triples. The normal repair can still run.
        assert!(cover(&cuts(&[3; 60]), 9, 20).is_none());
    }

    #[test]
    fn cover_rejects_impossible_cardinalities_and_unsupported_inputs() {
        assert!(cover(&[], 10, 1).is_none());
        assert!(cover(&cuts(&[1, 1]), 2049, 1).is_none());
        assert!(cover(&cuts(&[1; 5]), 5, 1).is_none());
        assert!(cover(&cuts(&[1; 3]), 5, 2).is_none());
        assert!(cover(&cuts(&[6, 6]), 10, 1).is_none());
        // Total length fits but the longest cut cannot be paired.
        assert!(cover(&cuts(&[2, 2, 2, 9]), 10, 2).is_none());
    }

    #[test]
    fn search_rejects_leftovers_and_rolls_back_when_the_budget_runs_out() {
        let catalogue = Catalogue::build(&cuts(&[2, 3, 7, 8]), 10, 0).expect("two pairs");
        let mut out = Vec::new();
        for (mask, bars, waste) in [(1, 0, 0), (0, 0, 1), (1, 1, 0)] {
            assert!(!catalogue.search(mask, bars, waste, &mut 2, &mut out));
        }
        let extra = Catalogue::build(&cuts(&[1; 5]), 4, 0).expect("quartets");
        assert!(!extra.search(0b11111, 1, 0, &mut 1, &mut out));
        let mut nodes = 1;
        assert!(!catalogue.search(15, 2, 0, &mut nodes, &mut out));
        assert_eq!(nodes, 0);
        assert!(out.is_empty());
        assert!(catalogue.search(15, 2, 0, &mut 2, &mut out));
        out.sort_unstable();
        assert_eq!(out, [0b0110, 0b1001]);
    }
}
