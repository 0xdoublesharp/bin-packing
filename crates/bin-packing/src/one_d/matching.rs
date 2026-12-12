//! Single-stock orders with at most two cuts per bar, or a possible
//! partition into full triples. A triple search miss proves nothing.

use super::model::{
    OneDOptions, OneDProblem, OneDSolution, PackedBin, PieceInstance, SolverMetrics1D,
};

const MAX_CUTS: usize = 3_072;
const MAX_LENGTHS: usize = 768;
const MAX_TRIPLES: usize = 25_000;
const EXTRA_MOVES: usize = 512;

pub(super) fn solve(problem: &OneDProblem, options: &OneDOptions) -> Option<OneDSolution> {
    let [stock] = problem.stock.as_slice() else { return None };
    if options.auto_exact_max_types == 0
        || options.auto_exact_max_quantity == 0
        || options.exact_pattern_limit == 0
    {
        return None;
    }
    // Leave short orders to the existing portfolio. Only the triple
    // ordering passes have a search budget; pair matching is direct.
    let n = problem.total_quantity();
    if n < 32 {
        return None;
    }
    let cap = stock.adjusted_capacity();
    let weight = |i: usize| problem.demands[i].length.saturating_add(stock.kerf);
    let min = (0..problem.demands.len()).map(weight).min()?;
    if min > cap / 2 {
        return singletons(problem, n);
    }
    let pairs = min > cap / 3;
    if !pairs
        && (n > MAX_CUTS
            || !n.is_multiple_of(3)
            || min < cap.div_ceil(4)
            || stock.available.is_some_and(|limit| limit < n / 3))
    {
        return None;
    }
    if !pairs {
        let mut load = 0u64;
        for (i, cut) in problem.demands.iter().enumerate() {
            let w = weight(i);
            if w > cap / 2 {
                return None;
            }
            load += u64::from(w) * cut.quantity as u64;
        }
        if load != u64::from(cap) * (n / 3) as u64 {
            return None;
        }
    }

    let mut order: Vec<_> = (0..problem.demands.len()).collect();
    order.sort_unstable_by_key(|&i| (weight(i), i));
    if pairs {
        return match_pairs(problem, &order);
    }
    let mut weights = Vec::new();
    let mut ids = Vec::new();
    for rows in order.chunk_by(|&a, &b| weight(a) == weight(b)) {
        if weights.len() == MAX_LENGTHS {
            return None;
        }
        weights.push(weight(rows[0]));
        ids.push(
            rows.iter()
                .flat_map(|&i| std::iter::repeat_n(i, problem.demands[i].quantity))
                .collect::<Vec<_>>(),
        );
    }
    let counts: Vec<_> = ids.iter().map(Vec::len).collect();
    let index = Index::new(&weights, &counts, cap, options.exact_pattern_limit.min(MAX_TRIPLES))?;
    let bars = n / 3;
    let mut moves = 0;
    for (pass, ties) in [Ties::Largest, Ties::Smallest, Ties::ReverseTriples, Ties::SmallestReverse]
        .into_iter()
        .enumerate()
    {
        let Some(path) = index.search(&counts, bars, ties, &mut moves) else { continue };
        // Replay with the real trim and kerf rules. All cuts used once
        // and all bars full imply equality with the material bound.
        let mut bins = Vec::with_capacity(bars);
        for id in path {
            let mut bin = PackedBin::new(0);
            for v in index.triples[id] {
                add(problem, &mut bin, ids[v].pop()?)?;
            }
            if bin.remaining_length(stock) != 0 {
                return None;
            }
            bins.push(bin);
        }
        if bins.len() != bars || ids.iter().any(|group| !group.is_empty()) {
            return None;
        }
        return Some(OneDSolution::from_bins(
            "full_triples",
            true,
            Some(bars as f64),
            &problem.stock,
            &bins,
            &[],
            SolverMetrics1D {
                iterations: pass + 1,
                generated_patterns: 0,
                enumerated_patterns: index.triples.len(),
                explored_states: moves,
                notes: vec!["full triples meet the material bound".into()],
            },
        ));
    }
    None
}

fn add(problem: &OneDProblem, bin: &mut PackedBin, i: usize) -> Option<()> {
    let cut = &problem.demands[i];
    bin.add_piece(
        PieceInstance { demand_index: i, length: cut.length, name: cut.name.clone() },
        &problem.stock[0],
    )
    .then_some(())
}

/// When no two cuts fit together, first fit opens one bar per cut.
/// Sort only demand rows, preserving first-fit ties without a placement
/// index or an expanded list of copies.
fn singletons(problem: &OneDProblem, n: usize) -> Option<OneDSolution> {
    if problem.stock[0].available.is_some_and(|limit| limit < n) {
        return None;
    }
    let mut rows: Vec<_> = (0..problem.demands.len()).collect();
    rows.sort_unstable_by_key(|&i| (std::cmp::Reverse(problem.demands[i].length), i));
    let mut bins = Vec::with_capacity(n);
    for i in rows {
        for _ in 0..problem.demands[i].quantity {
            let mut bin = PackedBin::new(0);
            add(problem, &mut bin, i)?;
            bins.push(bin);
        }
    }
    Some(OneDSolution::from_bins(
        "first_fit_decreasing",
        true,
        Some(n as f64),
        &problem.stock,
        &bins,
        &[],
        SolverMetrics1D {
            iterations: 1,
            generated_patterns: 0,
            enumerated_patterns: 0,
            explored_states: 0,
            notes: vec!["each cut needs its own bar".into()],
        },
    ))
}

/// All padded cuts exceed C/3, so minimizing bars means maximizing pairs.
/// If the largest cut cannot take the smallest, it must stand alone.
/// Otherwise an optimum can pair them: their two displaced partners fit
/// together since the smallest cut's partner is no larger than the
/// largest cut and can replace it in its pair. A single
/// displaced partner can simply take the unpaired slot. O(n) after sorting.
fn match_pairs(problem: &OneDProblem, order: &[usize]) -> Option<OneDSolution> {
    let stock = &problem.stock[0];
    let mut cuts =
        order.iter().flat_map(|&i| std::iter::repeat_n(i, problem.demands[i].quantity)).peekable();
    let mut bins = Vec::new();
    while let Some(i) = cuts.next_back() {
        if stock.available.is_some_and(|limit| bins.len() >= limit) {
            return None;
        }
        let mut bin = PackedBin::new(0);
        add(problem, &mut bin, i)?;
        if let Some(j) = cuts.next_if(|&j| {
            problem.demands[j].length.saturating_add(stock.kerf) <= bin.remaining_length(stock)
        }) {
            add(problem, &mut bin, j)?;
        }
        bins.push(bin);
    }
    Some(OneDSolution::from_bins(
        "pair_matching",
        true,
        Some(bins.len() as f64),
        &problem.stock,
        &bins,
        &[],
        SolverMetrics1D {
            iterations: 1,
            generated_patterns: 0,
            enumerated_patterns: 0,
            explored_states: 0,
            notes: vec!["every bar holds at most two cuts and the matching is maximum".into()],
        },
    ))
}

type Triple = [usize; 3];

#[derive(Clone, Copy)]
enum Ties {
    Largest,
    Smallest,
    ReverseTriples,
    SmallestReverse,
}

fn distinct([a, b, c]: Triple) -> impl Iterator<Item = usize> {
    [Some(a), (a != b).then_some(b), (b != c).then_some(c)].into_iter().flatten()
}

struct Index {
    triples: Vec<Triple>,
    // need[v][m-1] lists triples using exactly m copies of length v.
    need: Vec<[Vec<usize>; 3]>,
}

impl Index {
    /// Two pointers after fixing the smallest length. O(k²) time for k
    /// distinct lengths, O(k + patterns) storage, independent of capacity.
    fn new(weights: &[u32], counts: &[usize], cap: u32, limit: usize) -> Option<Self> {
        let mut triples = Vec::new();
        let mut need: Vec<[Vec<usize>; 3]> = vec![Default::default(); weights.len()];
        for (i, &a) in weights.iter().enumerate() {
            let room = cap - a;
            let mut k = weights.len() - 1;
            for (j, &b) in weights.iter().enumerate().skip(i) {
                if b > room / 2 {
                    break;
                }
                let c = room - b;
                // c >= b and weights[j] == b, so k never crosses j.
                while weights[k] > c {
                    k -= 1;
                }
                if weights[k] != c {
                    continue;
                }
                let t = [i, j, k];
                let copies = |v| t.iter().filter(|&&u| u == v).count();
                if distinct(t).any(|v| counts[v] < copies(v)) {
                    continue;
                }
                if triples.len() == limit {
                    return None;
                }
                for v in distinct(t) {
                    need[v][copies(v) - 1].push(triples.len());
                }
                triples.push(t);
            }
        }
        Some(Self { triples, need })
    }

    /// Iterative depth-first search. Store one ID per depth, regenerating
    /// the next choice after restoring the parent. Each descent or undo
    /// costs O(k) since a fixed length leaves only one partner per second
    /// length. Retry ties between equally scarce lengths, then between
    /// equally scored triples. Exact arithmetic keeps these ties portable.
    fn search(
        &self,
        counts: &[usize],
        bars: usize,
        ties: Ties,
        moves: &mut usize,
    ) -> Option<Vec<usize>> {
        let mut state = State {
            index: self,
            left: counts.to_vec(),
            blocked: vec![0; self.triples.len()],
            degree: self.need.iter().map(|buckets| buckets.iter().map(Vec::len).sum()).collect(),
        };
        let stop = *moves + bars + EXTRA_MOVES;
        let mut path = Vec::with_capacity(bars);
        let mut after = None;
        while path.len() < bars {
            if *moves == stop {
                return None;
            }
            if let Some(id) = state.choice(ties, after) {
                *moves += 1;
                state.change(id, false);
                path.push(id);
                after = None;
            } else {
                let id = path.pop()?;
                state.change(id, true);
                after = Some(id);
            }
        }
        Some(path)
    }
}

struct State<'a> {
    index: &'a Index,
    left: Vec<usize>,
    // Number of distinct lengths for which a triple needs too many copies.
    blocked: Vec<u8>,
    // Number of currently available triples containing each length.
    degree: Vec<usize>,
}

impl State<'_> {
    /// Each decrement crosses a single multiplicity threshold. The
    /// reverse change crosses the same threshold, even for repeated cuts.
    fn change(&mut self, id: usize, undo: bool) {
        for v in self.index.triples[id] {
            if undo {
                self.left[v] += 1;
            }
            let threshold = self.left[v];
            if threshold <= 3 {
                for &t in &self.index.need[v][threshold - 1] {
                    if undo {
                        self.blocked[t] -= 1;
                    }
                    if self.blocked[t] == 0 {
                        for k in distinct(self.index.triples[t]) {
                            if undo {
                                self.degree[k] += 1;
                            } else {
                                self.degree[k] -= 1;
                            }
                        }
                    }
                    if !undo {
                        self.blocked[t] += 1;
                    }
                }
            }
            if !undo {
                self.left[v] -= 1;
            }
        }
    }

    fn choice(&self, ties: Ties, after: Option<usize>) -> Option<usize> {
        let key = (0..self.left.len()).filter(|&v| self.left[v] > 0).min_by(|&a, &b| {
            (self.degree[a] * self.left[b]).cmp(&(self.degree[b] * self.left[a])).then_with(|| {
                if matches!(ties, Ties::Smallest | Ties::SmallestReverse) {
                    a.cmp(&b)
                } else {
                    b.cmp(&a)
                }
            })
        })?;
        // Minimize the sum of available triples per remaining copy. Use
        // exact ratios, with the lexicographic triple ID breaking ties.
        // Numerators <= 3 * 25000 * 3072², denominators <= 3072³.
        let score = |id: usize| {
            let t = self.index.triples[id];
            let [a, b, c] = t.map(|v| self.degree[v] as u64);
            let [x, y, z] = t.map(|v| self.left[v] as u64);
            (a * y * z + b * x * z + c * x * y, x * y * z, id)
        };
        let compare = |&(a, b, i): &(u64, u64, usize), &(c, d, j): &(u64, u64, usize)| {
            (u128::from(a) * u128::from(d)).cmp(&(u128::from(c) * u128::from(b))).then_with(|| {
                if matches!(ties, Ties::ReverseTriples | Ties::SmallestReverse) {
                    j.cmp(&i)
                } else {
                    i.cmp(&j)
                }
            })
        };
        let prev = after.map(score);
        self.index.need[key]
            .iter()
            .flatten()
            .copied()
            .filter(|&id| self.blocked[id] == 0)
            .map(score)
            .filter(|s| prev.is_none_or(|p| compare(s, &p).is_gt()))
            .min_by(compare)
            .map(|(_, _, id)| id)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::one_d::{CutDemand1D, Stock1D, solve_1d};

    // The input weights and capacity already include one unit of kerf.
    fn order(cap: u32, rows: &[(u32, usize)]) -> OneDProblem {
        OneDProblem {
            stock: vec![Stock1D {
                name: "stock".into(),
                length: cap + 1,
                trim: 2,
                kerf: 1,
                cost: 2.0,
                available: None,
            }],
            demands: rows
                .iter()
                .enumerate()
                .map(|(i, &(w, quantity))| CutDemand1D {
                    name: i.to_string(),
                    length: w - 1,
                    quantity,
                })
                .collect(),
        }
    }

    #[test]
    fn full_triples_replay_equal_lengths_and_respect_stock_and_opt_outs() {
        let mut p = order(12, &[(3, 3), (4, 4), (5, 1), (6, 1)].repeat(4));
        p.stock[0].available = Some(12);
        p.demands[1].name = "0".into();
        let s = solve_1d(p.clone(), OneDOptions::default()).expect("triple packing");
        assert_eq!(s.algorithm, "full_triples");
        assert!(s.exact && s.unplaced.is_empty());
        assert_eq!(
            (s.stock_count, s.lower_bound, s.total_waste, s.total_cost),
            (12, Some(12.0), 0, 24.0)
        );
        assert_eq!(s.metrics.enumerated_patterns, 3);
        assert!(s.layouts.iter().all(|b| b.cuts.len() == 3 && b.used_length == 11));
        let mut expected: Vec<_> = p
            .demands
            .iter()
            .flat_map(|d| std::iter::repeat_n((&d.name, d.length), d.quantity))
            .collect();
        let mut actual: Vec<_> =
            s.layouts.iter().flat_map(|b| b.cuts.iter().map(|c| (&c.name, c.length))).collect();
        expected.sort_unstable();
        actual.sort_unstable();
        assert_eq!(actual, expected);
        for options in [
            OneDOptions { exact_pattern_limit: 2, ..Default::default() },
            OneDOptions { auto_exact_max_types: 0, ..Default::default() },
            OneDOptions { auto_exact_max_quantity: 0, ..Default::default() },
        ] {
            assert!(solve(&p, &options).is_none());
        }
        p.stock[0].available = Some(11);
        assert!(solve(&p, &OneDOptions::default()).is_none());
        let impossible = order(12, &[(3, 18), (5, 18)]);
        assert!(solve(&impossible, &OneDOptions::default()).is_none());
    }

    #[test]
    fn equally_scarce_triples_can_be_visited_in_either_order() {
        let counts = [1, 1, 1, 2];
        let index = Index::new(&[2, 3, 4, 5], &counts, 12, 2).expect("two competing triples");
        assert_eq!(index.triples, [[0, 3, 3], [1, 2, 3]]);
        let state = State {
            index: &index,
            left: counts.to_vec(),
            blocked: vec![0; 2],
            degree: counts.to_vec(),
        };
        assert_eq!(state.choice(Ties::Largest, None), Some(0));
        assert_eq!(state.choice(Ties::ReverseTriples, None), Some(1));
        assert_eq!(state.choice(Ties::ReverseTriples, Some(1)), Some(0));
        assert_eq!(state.choice(Ties::ReverseTriples, Some(0)), None);
    }

    #[test]
    fn triple_counts_restore_across_repeated_length_thresholds() {
        let counts = vec![3; 4];
        let index = Index::new(&[3, 4, 5, 6], &counts, 12, 3).expect("all triples");
        assert_eq!(index.triples, [[0, 0, 3], [0, 1, 2], [1, 1, 1]]);
        let mut state = State {
            index: &index,
            left: counts.clone(),
            blocked: vec![0; 3],
            degree: vec![2, 2, 1, 1],
        };
        state.change(0, false);
        assert_eq!(state.degree, [1, 2, 1, 0]);
        state.change(1, false);
        assert_eq!(state.degree, [0, 0, 0, 0]);
        state.change(1, true);
        assert_eq!(state.degree, [1, 2, 1, 0]);
        state.change(0, true);
        assert_eq!(state.left, counts);
        assert_eq!(state.degree, [2, 2, 1, 1]);
        assert_eq!(state.blocked, [0, 0, 0]);
    }

    #[test]
    fn matching_beats_length_bound_and_replays_kerf() {
        // Five sevens must stand alone. The other 28 cuts pair exactly.
        let rows = [(4, 10), (5, 8), (6, 10), (7, 5)]
            .into_iter()
            .flat_map(|(w, n)| std::iter::repeat_n((w, 1), n))
            .collect::<Vec<_>>();
        let mut p = order(10, &rows);
        p.stock[0].available = Some(19);
        let s = solve_1d(p.clone(), OneDOptions::default()).expect("pair packing");
        assert_eq!(s.algorithm, "pair_matching");
        assert!(s.exact && s.unplaced.is_empty());
        assert_eq!((s.stock_count, s.lower_bound, s.total_waste), (19, Some(19.0), 15));
        assert_eq!(s.layouts.iter().filter(|b| b.cuts.len() == 1).count(), 5);
        p.stock[0].available = Some(18);
        assert!(solve(&p, &OneDOptions::default()).is_none());
    }

    #[test]
    fn all_singletons_certify_even_above_the_search_limit() {
        // Padded load 251 suggests 26 bars. Each padded cut exceeds 5.
        let rows: Vec<_> = (0..40).map(|i| (if i < 29 { 6 } else { 7 }, 1)).collect();
        let mut p = order(10, &rows);
        let options = OneDOptions { auto_exact_max_quantity: 1, ..Default::default() };
        let s = solve_1d(p.clone(), options.clone()).expect("singletons");
        assert!(s.exact && s.unplaced.is_empty());
        assert_eq!(s.algorithm, "first_fit_decreasing");
        assert_eq!((s.stock_count, s.lower_bound), (40, Some(40.0)));
        assert!(s.layouts.iter().all(|b| b.cuts.len() == 1));
        p.stock[0].available = Some(39);
        assert!(solve(&p, &options).is_none());
        let shortage = solve_1d(p, options).expect("limited inventory");
        assert!(!shortage.exact && shortage.unplaced.len() == 1);
    }

    #[test]
    fn matching_agrees_with_all_pairings_of_four_cuts() {
        for a in 4..=10 {
            for b in a..=10 {
                for c in b..=10 {
                    for d in c..=10 {
                        let pairs = [(a + b, c + d), (a + c, b + d), (a + d, b + c)]
                            .into_iter()
                            .map(|(x, y)| usize::from(x <= 10) + usize::from(y <= 10))
                            .max()
                            .expect("three partitions");
                        let p = order(10, &[(a, 1), (b, 1), (c, 1), (d, 1)]);
                        let s = match_pairs(&p, &[0, 1, 2, 3]).expect("pairs");
                        assert_eq!(s.stock_count, 4 - pairs);
                    }
                }
            }
        }
    }
}
