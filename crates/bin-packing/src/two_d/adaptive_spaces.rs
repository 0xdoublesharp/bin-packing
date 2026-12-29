//! Try to remove a sheet by unpacking and reinserting selected parts.
//!
//! For through-cuts, a slicing tree stores each subtree's occupied size
//! bottom-up and its available room top-down. A part fits to the right
//! when its width plus the occupied width fits the available width and
//! its height fits the available height. `proofs/Slack.lean` checks this
//! local condition. Room propagation and layout emission are iterative.
//!
//! Unrestricted packing uses a skyline and a MaxRects search that tests
//! four 32-bit lanes at a time. Without edge relief, padding each part and
//! the stock by the kerf preserves the required separation.
//!
//! The ordinary search accepts ties in the remaining pool weight. The
//! opt-in refinement also permits temporary setbacks. Only a complete
//! packing with strictly fewer sheets can replace the original layout.

use crate::axis::gcd;
use std::cmp::Reverse;
use std::collections::BTreeMap;

use rand::{Rng, SeedableRng, rngs::SmallRng};

use crate::axis::area_u64;

mod refinement;

#[cfg(test)]
use super::bounds::best_dff_guide;
use super::contour;
use super::maxrects::{pack_rect_overlap_dual, pack_rect_swar, swar_contains};
use super::model::Rect;
use super::{Placement2D, SolverMetrics2D, TwoDOptions, TwoDProblem, TwoDSolution};

const MAX_PARTS: usize = 4096;
const MAX_NICHE_DEMANDS: usize = 400;
const MAX_NICHE_PROBES: usize = 32_000;
const MAX_RR_PROBES_GUILL: usize = 1_200_000;
const MAX_RR_PROBES_FREE: usize = 800_000;
const NO_NODE: u32 = u32::MAX;

/// Free rectangle paired with its 4-lane 32-bit SWAR `u128` dominance key.
#[derive(Clone, Copy)]
struct FreeRect {
    rect: Rect,
    key: u128,
}

impl FreeRect {
    #[inline(always)]
    fn new(rect: Rect) -> Self {
        Self { rect, key: pack_rect_swar(rect) }
    }
}

/// Reachable lengths in multiples of the axis GCD. A grid wider than
/// the mask can only certify the empty sum. No residue is an exact fit.
#[derive(Clone, Copy)]
struct AxisSums {
    bits: u128,
    unit: u32,
    limit: u32,
}
impl AxisSums {
    fn new(cap: u32, unit: u32) -> Self {
        let limit = cap / unit;
        Self { bits: 1, unit, limit: if limit < 128 { limit } else { 0 } }
    }
    fn add(&mut self, length: u32, copies: usize) {
        if self.limit == 0 {
            return;
        }
        let steps = length / self.unit;
        let mut left = copies.min((self.limit / steps) as usize);
        let mut chunk = 1;
        while left > 0 {
            let take = chunk.min(left);
            // take * steps <= limit < 128.
            self.bits |= self.bits << (steps as usize * take);
            left -= take;
            chunk *= 2;
        }
    }
    fn fits(self, gap: u32) -> bool {
        gap == 0
            || (gap.is_multiple_of(self.unit)
                && self.bits.checked_shr(gap / self.unit).unwrap_or(0) & 1 != 0)
    }
}

fn axis_sums(
    shapes: &[Shape],
    counts: &[usize],
    width: u32,
    height: u32,
    gx: u32,
    gy: u32,
) -> [AxisSums; 2] {
    let mut sums = [AxisSums::new(width, gx), AxisSums::new(height, gy)];
    if sums.iter().all(|s| s.limit == 0) {
        return sums;
    }
    for (sh, &copies) in shapes.iter().zip(counts) {
        if copies == 0 {
            continue;
        }
        for &(w, h, _) in &sh.orients[..sh.orient_count] {
            sums[0].add(w, copies);
            sums[1].add(h, copies);
        }
    }
    sums
}

#[derive(Clone, Copy)]
struct Shape {
    orients: [(u32, u32, bool); 2],
    orient_count: usize,
    area: u64,
    sqrt_area: u64,
    dff_blend: u64,
    sqrt_dff: u64,
    width: u32,
    height: u32,
    max_side: u32,
}

#[derive(Clone, Copy)]
struct Placed {
    row: usize,
    x: u32,
    y: u32,
    w: u32,
    h: u32,
    rotated: bool,
}

/// Cache-compact 16-byte hot geometry for a slicing-tree node (4 nodes/cache line).
#[repr(C)]
#[derive(Clone, Copy)]
struct HotNode2D {
    w: u32,
    h: u32,
    aw: u32,
    ah: u32,
}

/// Cold topology & placement metadata for a slicing-tree node.
#[derive(Clone, Copy)]
struct MetaNode2D {
    /// `0`: side-by-side in X; `1`: stacked in Y; `u8::MAX`: leaf.
    axis: u8,
    rotated: bool,
    left: u32,
    right: u32,
    parent: u32,
    row: u32,
    live_pos: u32,
}

/// 2D Lazy Slicing Tree with exact incremental pruned slack (`aw`, `ah`) updates,
/// 16-byte SoA hot geometry, and permanent dead-node elimination.
struct SlicingTree2D {
    hot: Vec<HotNode2D>,
    meta: Vec<MetaNode2D>,
    live: Vec<u32>,
    root: u32,
    cap_w: u32,
    cap_h: u32,
    cap_area: u64,
    used_area: u64,
    min_w: u32,
    min_h: u32,
    stack: Vec<(u32, u32, u32)>,
}

impl SlicingTree2D {
    fn new(cap_w: u32, cap_h: u32, min_w: u32, min_h: u32) -> Self {
        Self {
            hot: Vec::with_capacity(64),
            meta: Vec::with_capacity(64),
            live: Vec::with_capacity(32),
            root: NO_NODE,
            cap_w,
            cap_h,
            cap_area: area_u64(cap_w, cap_h),
            used_area: 0,
            min_w,
            min_h,
            stack: Vec::with_capacity(64),
        }
    }

    #[inline(always)]
    fn clear(&mut self) {
        self.hot.clear();
        self.meta.clear();
        self.live.clear();
        self.root = NO_NODE;
        self.used_area = 0;
    }

    #[inline(always)]
    fn free_area(&self) -> u64 {
        self.cap_area.saturating_sub(self.used_area)
    }

    #[inline(always)]
    fn is_live(&self, h: HotNode2D) -> bool {
        // A node already contains a part, so both available spans are
        // at least the corresponding minimum. Only slack can rule it out.
        h.aw - h.w >= self.min_w || h.ah - h.h >= self.min_h
    }

    #[inline(always)]
    fn live_add(&mut self, v: u32) {
        if self.is_live(self.hot[v as usize]) {
            self.meta[v as usize].live_pos = self.live.len() as u32;
            self.live.push(v);
        }
    }

    #[inline(always)]
    fn live_kill_if_dead(&mut self, v: u32) {
        let pos = self.meta[v as usize].live_pos;
        if pos != NO_NODE && !self.is_live(self.hot[v as usize]) {
            self.live.swap_remove(pos as usize);
            if let Some(&moved) = self.live.get(pos as usize) {
                self.meta[moved as usize].live_pos = pos;
            }
            self.meta[v as usize].live_pos = NO_NODE;
        }
    }

    /// Insert part `(w, h)` beside/above node `target` along `axis` (`0`=X, `1`=Y)
    /// and incrementally propagate tightened room ONLY to affected off-spine siblings
    /// and `target`, pruning unchanged subtrees immediately.
    fn insert(&mut self, target: u32, axis: u8, row: usize, w: u32, h: u32, rotated: bool) {
        self.used_area = self.used_area.saturating_add(area_u64(w, h));
        let leaf = self.hot.len() as u32;
        if target == NO_NODE {
            self.hot.push(HotNode2D { w, h, aw: self.cap_w, ah: self.cap_h });
            self.meta.push(MetaNode2D {
                axis: u8::MAX,
                rotated,
                left: NO_NODE,
                right: NO_NODE,
                parent: NO_NODE,
                row: row as u32,
                live_pos: NO_NODE,
            });
            self.root = leaf;
            self.live_add(leaf);
            return;
        }

        let t_hot = self.hot[target as usize];
        let old_parent = self.meta[target as usize].parent;
        let (old_aw, old_ah) = (t_hot.aw, t_hot.ah);
        let (jw, jh, leaf_aw, leaf_ah, tgt_aw, tgt_ah) = if axis == 0 {
            (t_hot.w + w, t_hot.h.max(h), old_aw - t_hot.w, old_ah, old_aw - w, old_ah)
        } else {
            (t_hot.w.max(w), t_hot.h + h, old_aw, old_ah - t_hot.h, old_aw, old_ah - h)
        };

        let join = leaf + 1;
        self.hot.push(HotNode2D { w, h, aw: leaf_aw, ah: leaf_ah });
        self.meta.push(MetaNode2D {
            axis: u8::MAX,
            rotated,
            left: NO_NODE,
            right: NO_NODE,
            parent: join,
            row: row as u32,
            live_pos: NO_NODE,
        });
        self.hot.push(HotNode2D { w: jw, h: jh, aw: old_aw, ah: old_ah });
        self.meta.push(MetaNode2D {
            axis,
            rotated: false,
            left: target,
            right: leaf,
            parent: old_parent,
            row: 0,
            live_pos: NO_NODE,
        });

        self.meta[target as usize].parent = join;
        if old_parent == NO_NODE {
            self.root = join;
        } else if self.meta[old_parent as usize].left == target {
            self.meta[old_parent as usize].left = join;
        } else {
            self.meta[old_parent as usize].right = join;
        }
        self.live_add(leaf);
        self.live_add(join);

        // Spine room invariance: no node on the modified path `join..=top` changes
        // its own `(aw, ah)`. Only `target` and off-spine siblings whose relevant
        // sibling dimension grew need tightened room pushed downward.
        self.stack.clear();
        self.stack.push((target, tgt_aw, tgt_ah));
        let mut child = join;
        let mut p = old_parent;
        while p != NO_NODE {
            let pm = self.meta[p as usize];
            let hl = self.hot[pm.left as usize];
            let hr = self.hot[pm.right as usize];
            let (nw, nh) = if pm.axis == 0 {
                (hl.w + hr.w, hl.h.max(hr.h))
            } else {
                (hl.w.max(hr.w), hl.h + hr.h)
            };
            let hp = self.hot[p as usize];
            if nw == hp.w && nh == hp.h {
                break;
            }
            self.hot[p as usize].w = nw;
            self.hot[p as usize].h = nh;
            self.live_kill_if_dead(p);
            let sib = if pm.left == child { pm.right } else { pm.left };
            if pm.axis == 0 && nw != hp.w {
                self.stack.push((sib, hp.aw - self.hot[child as usize].w, hp.ah));
            } else if pm.axis == 1 && nh != hp.h {
                self.stack.push((sib, hp.aw, hp.ah - self.hot[child as usize].h));
            }
            child = p;
            p = pm.parent;
        }

        while let Some((v, naw, nah)) = self.stack.pop() {
            // The initial push loses one positive part span. Siblings
            // are pushed only on growth, and their descendants inherit
            // that exact reduction since their own sizes did not change.
            self.hot[v as usize].aw = naw;
            self.hot[v as usize].ah = nah;
            self.live_kill_if_dead(v);
            let mv = self.meta[v as usize];
            if mv.axis == u8::MAX {
                continue;
            }
            let l = mv.left;
            let r = mv.right;
            if mv.axis == 0 {
                self.stack.push((r, naw.saturating_sub(self.hot[l as usize].w), nah));
                self.stack.push((l, naw.saturating_sub(self.hot[r as usize].w), nah));
            } else {
                self.stack.push((r, naw, nah.saturating_sub(self.hot[l as usize].h)));
                self.stack.push((l, naw, nah.saturating_sub(self.hot[r as usize].h)));
            }
        }
    }

    /// Iteratively emit physical placements from `(0, 0)`. Every emitted sheet
    /// admits a recursive guillotine cut tree by construction.
    fn emit(&mut self, out: &mut Vec<Placed>) {
        if self.root == NO_NODE {
            return;
        }
        self.stack.clear();
        self.stack.push((self.root, 0, 0));
        while let Some((v, x, y)) = self.stack.pop() {
            let h = self.hot[v as usize];
            let m = self.meta[v as usize];
            if m.axis == u8::MAX {
                out.push(Placed { row: m.row as usize, x, y, w: h.w, h: h.h, rotated: m.rotated });
                continue;
            }
            if m.axis == 0 {
                let lw = self.hot[m.left as usize].w;
                self.stack.push((m.right, x + lw, y));
                self.stack.push((m.left, x, y));
            } else {
                let lh = self.hot[m.left as usize].h;
                self.stack.push((m.right, x, y + lh));
                self.stack.push((m.left, x, y));
            }
        }
    }
}

/// Partitioned 4-lane SWAR `u128` MaxRects state for fast unrestricted sheet rebuilding.
struct SwarsMaxRects {
    free: Vec<FreeRect>,
    unchanged: Vec<FreeRect>,
    fragments: Vec<FreeRect>,
    min_w: u32,
    min_h: u32,
    max_w: u32,
    max_h: u32,
    max_area: u64,
}

impl SwarsMaxRects {
    fn new(min_w: u32, min_h: u32) -> Self {
        Self {
            free: Vec::with_capacity(64),
            unchanged: Vec::with_capacity(64),
            fragments: Vec::with_capacity(64),
            min_w,
            min_h,
            max_w: 0,
            max_h: 0,
            max_area: 0,
        }
    }

    fn reset(&mut self, cap_w: u32, cap_h: u32) {
        self.free.clear();
        self.free.push(FreeRect::new(Rect { x: 0, y: 0, width: cap_w, height: cap_h }));
        self.max_w = cap_w;
        self.max_h = cap_h;
        self.max_area = area_u64(cap_w, cap_h);
    }

    #[inline(always)]
    fn can_fit_shape(&self, sh: &Shape) -> bool {
        // Every surviving rectangle is wholly free, so its area also
        // bounds a fitting part more tightly than the total free area.
        if sh.area > self.max_area {
            return false;
        }
        sh.orients[..sh.orient_count]
            .iter()
            .any(|&(pw, ph, _)| pw <= self.max_w && ph <= self.max_h)
    }

    /// Partitioned maximal-rectangle subtraction with 4-lane SWAR `u128` dominance.
    /// Zero heap allocations per cut.
    fn cut(&mut self, used: Rect, budget: &mut usize) -> Option<()> {
        self.unchanged.clear();
        self.fragments.clear();
        let dual = pack_rect_overlap_dual(used);
        let ux2 = used.x + used.width;
        let uy2 = used.y + used.height;
        for &f in &self.free {
            let hits = swar_contains(f.key, dual);
            if !hits {
                self.unchanged.push(f);
                continue;
            }
            let r = f.rect;
            let rx2 = r.x + r.width;
            let ry2 = r.y + r.height;
            if used.x > r.x && used.x - r.x >= self.min_w {
                self.fragments.push(FreeRect::new(Rect {
                    x: r.x,
                    y: r.y,
                    width: used.x - r.x,
                    height: r.height,
                }));
            }
            if rx2 > ux2 && rx2 - ux2 >= self.min_w {
                self.fragments.push(FreeRect::new(Rect {
                    x: ux2,
                    y: r.y,
                    width: rx2 - ux2,
                    height: r.height,
                }));
            }
            if used.y > r.y && used.y - r.y >= self.min_h {
                self.fragments.push(FreeRect::new(Rect {
                    x: r.x,
                    y: r.y,
                    width: r.width,
                    height: used.y - r.y,
                }));
            }
            if ry2 > uy2 && ry2 - uy2 >= self.min_h {
                self.fragments.push(FreeRect::new(Rect {
                    x: r.x,
                    y: uy2,
                    width: r.width,
                    height: ry2 - uy2,
                }));
            }
        }
        let u_len = self.unchanged.len();
        let f_len = self.fragments.len();
        let cut_cost = (f_len.saturating_mul(u_len + f_len) / 8).max(1);
        *budget = budget.checked_sub(cut_cost)?;

        let mut kept = 0usize;
        for i in 0..f_len {
            let g = self.fragments[i];
            let covered = self.unchanged[..u_len].iter().any(|u| swar_contains(u.key, g.key));
            if !covered {
                self.fragments[kept] = g;
                kept += 1;
            }
        }
        self.fragments.truncate(kept);

        for i in 0..self.fragments.len() {
            let g = self.fragments[i];
            let dominated =
                self.fragments.iter().enumerate().any(|(j, o)| {
                    j != i && swar_contains(o.key, g.key) && (o.key != g.key || j < i)
                });
            if !dominated {
                self.unchanged.push(g);
            }
        }
        std::mem::swap(&mut self.free, &mut self.unchanged);
        let (mut mw, mut mh, mut ma) = (0u32, 0u32, 0u64);
        for f in &self.free {
            mw = mw.max(f.rect.width);
            mh = mh.max(f.rect.height);
            ma = ma.max(f.rect.area());
        }
        self.max_w = mw;
        self.max_h = mh;
        self.max_area = ma;
        Some(())
    }
}

struct NicheCtx<'a> {
    shapes: &'a [Shape],
    cap_w: u32,
    cap_h: u32,
    gx: u32,
    gy: u32,
}

type NichePackResult = (Option<Vec<Vec<Placed>>>, Vec<usize>);
type NicheScore = (bool, u8, u8, u32, u64, u64, u32);
type MaterializedSheets = Vec<(usize, Vec<Placement2D>)>;

struct NicheCandidate {
    score: NicheScore,
    row: usize,
    px: u32,
    pw: u32,
    ph: u32,
    rot: bool,
    right_side: bool,
}

#[derive(Clone, Copy)]
struct RrMove {
    k: usize,
    rule: u8,
    blink: bool,
}

/// Space-Driven Niche-Best-Fit Skyline (Wei et al. 2011) enhanced with `AxisSums`
/// exact-completion tie-breaking, transpose symmetry, cumulative-waste early abort,
/// O(n) in-place skyline merge, and SWO priority boosts.
fn pack_niche_skyline(
    ctx: &NicheCtx<'_>,
    counts_init: &[usize],
    target: usize,
    prios: &[u32],
    size_mode: u8,
    transposed: bool,
    budget: &mut usize,
) -> Option<NichePackResult> {
    let NicheCtx { shapes, cap_w: cap_w_orig, cap_h: cap_h_orig, gx: gx_orig, gy: gy_orig } = *ctx;
    let (cap_w, cap_h) =
        if transposed { (cap_h_orig, cap_w_orig) } else { (cap_w_orig, cap_h_orig) };
    let cap_area = area_u64(cap_w_orig, cap_h_orig);
    let mut counts = counts_init.to_vec();
    let mut rem_total: usize = counts.iter().sum();
    let mut total_area = 0u128;
    for (r, &c) in counts.iter().enumerate() {
        total_area += u128::from(shapes[r].area).saturating_mul(c as u128);
    }
    let max_area = u128::from(cap_area).saturating_mul(target as u128);
    if total_area > max_area {
        return Some((None, Vec::new()));
    }
    let total_slack = max_area - total_area;
    let mut waste_so_far = 0u128;
    let mut bins = Vec::with_capacity(target);
    let mut sky: Vec<(u32, u32, u32)> = Vec::with_capacity(32);
    let mut active: Vec<usize> =
        counts.iter().enumerate().filter_map(|(r, &c)| (c > 0).then_some(r)).collect();

    for _ in 0..target {
        let mut sums = axis_sums(shapes, &counts, cap_w_orig, cap_h_orig, gx_orig, gy_orig);
        if transposed {
            sums.swap(0, 1);
        }
        sky.clear();
        sky.push((0, 0, cap_w));
        let mut placed = Vec::new();
        let mut sheet_used = 0u64;

        while rem_total > 0 {
            // A new sheet starts with one segment. Coalescing always
            // retains the first segment.
            let (best_si, &(sx, sy, sw)) =
                sky.iter().enumerate().min_by_key(|&(_, &(x, y, w))| (y, w, x))?;
            if sy >= cap_h {
                break;
            }
            let max_h = cap_h - sy;
            let hl = if best_si > 0 { sky[best_si - 1].1 - sy } else { max_h };
            let hr = if best_si + 1 < sky.len() { sky[best_si + 1].1 - sy } else { max_h };

            *budget = budget.checked_sub(active.len().max(1))?;
            let mut best_cand: Option<NicheCandidate> = None;
            for &row in &active {
                if counts[row] == 0 {
                    continue;
                }
                let sh = &shapes[row];
                for &(ow, oh, rot) in &sh.orients[..sh.orient_count] {
                    let (pw, ph) = if transposed { (oh, ow) } else { (ow, oh) };
                    if pw > sw || ph > max_h {
                        continue;
                    }
                    let spectral_bonus =
                        u8::from(sums[0].fits(sw - pw) && sums[1].fits(max_h - ph));
                    for right_side in [false, true] {
                        if right_side && pw == sw {
                            continue;
                        }
                        let (px, wall_h, opp_h) =
                            if right_side { (sx + sw - pw, hr, hl) } else { (sx, hl, hr) };
                        let fit_w = pw == sw;
                        let fit_wall = ph == wall_h;
                        let fit_opp = fit_w && ph == opp_h;
                        let fit_top = sy + ph == cap_h;
                        let base_fit = if fit_w && fit_wall && fit_opp {
                            6u8
                        } else if fit_w && (fit_wall || fit_opp || fit_top) {
                            5
                        } else if fit_w {
                            4
                        } else if fit_wall || fit_top {
                            2
                        } else {
                            1
                        };
                        let primary_size = match size_mode {
                            0 => u64::from(pw),
                            1 => sh.area,
                            _ => u64::from(ph),
                        };
                        let wall_closeness = u32::MAX - wall_h.abs_diff(ph);
                        let sc = (
                            prios[row] > 0,
                            base_fit,
                            spectral_bonus,
                            prios[row],
                            primary_size,
                            sh.area,
                            wall_closeness,
                        );
                        if best_cand.as_ref().is_none_or(|b| sc > b.score) {
                            best_cand = Some(NicheCandidate {
                                score: sc,
                                row,
                                px,
                                pw,
                                ph,
                                rot,
                                right_side,
                            });
                        }
                    }
                }
            }

            if let Some(NicheCandidate { row, px, pw, ph, rot, right_side, .. }) = best_cand {
                counts[row] -= 1;
                rem_total -= 1;
                sheet_used = sheet_used.saturating_add(area_u64(pw, ph));
                let p = if transposed {
                    Placed { row, x: sy, y: px, w: ph, h: pw, rotated: rot }
                } else {
                    Placed { row, x: px, y: sy, w: pw, h: ph, rotated: rot }
                };
                placed.push(p);
                if pw == sw {
                    sky[best_si].1 = sy + ph;
                } else if !right_side {
                    sky[best_si] = (sx, sy + ph, pw);
                    sky.insert(best_si + 1, (sx + pw, sy, sw - pw));
                } else {
                    sky[best_si] = (sx, sy, sw - pw);
                    sky.insert(best_si + 1, (sx + sw - pw, sy + ph, pw));
                }
            } else {
                if sky.len() == 1 {
                    break;
                }
                let left_y = if best_si > 0 { sky[best_si - 1].1 } else { cap_h };
                let right_y = if best_si + 1 < sky.len() { sky[best_si + 1].1 } else { cap_h };
                let new_y = left_y.min(right_y).min(cap_h);
                debug_assert!(new_y > sy, "minimum has strictly higher neighbors after coalescing");
                sky[best_si].1 = new_y;
            }
            if sky.len() > 1 {
                let mut write = 0usize;
                for read in 1..sky.len() {
                    if sky[write].1 == sky[read].1 {
                        sky[write].2 += sky[read].2;
                    } else {
                        write += 1;
                        sky[write] = sky[read];
                    }
                }
                sky.truncate(write + 1);
            }
        }

        // Every active shape has an orientation that fits a fresh sheet.
        debug_assert!(!placed.is_empty());
        bins.push(placed);
        if rem_total == 0 {
            return Some((Some(bins), Vec::new()));
        }
        active.retain(|&r| counts[r] > 0);
        waste_so_far += u128::from(cap_area.saturating_sub(sheet_used));
        if waste_so_far > total_slack {
            break;
        }
    }
    Some((None, active))
}

#[derive(Clone, Copy)]
struct GuillBest {
    k1: u64,
    k2: u64,
    si: usize,
    vi: u32,
    ax: u8,
    pw: u32,
    ph: u32,
    rot: bool,
}

#[inline(always)]
fn score_guill<const RULE: u8>(rem: u32, cs: u32, len: u32, cross_span: u32) -> (u64, u64) {
    match RULE {
        0 => (area_u64(cs, len), u64::from(rem)),
        1 => (u64::from(rem.min(cs)), u64::from(rem.max(cs))),
        2 => (area_u64(cs, len).saturating_add(area_u64(rem, cross_span) / 2), u64::from(cs)),
        _ => (u64::from(rem), u64::from(cs)),
    }
}

#[inline]
fn scan_tree_guill<const RULE: u8, const BLINK: bool>(
    tree: &SlicingTree2D,
    si: usize,
    orients: &[(u32, u32, bool)],
    best: &mut Option<GuillBest>,
    rng: &mut SmallRng,
) {
    let mut b1 = best.map_or(u64::MAX, |b| b.k1);
    let mut b2 = best.map_or(u64::MAX, |b| b.k2);
    let mut best_si = best.map_or(usize::MAX, |b| b.si);
    let mut best_vi = best.map_or(NO_NODE, |b| b.vi);
    for &vi in &tree.live {
        let node = tree.hot[vi as usize];
        let sx = node.aw - node.w;
        let sy = node.ah - node.h;
        for &(pw, ph, rot) in orients {
            // Joining on one axis needs only slack there, and the full
            // available span on the other. Evaluate both cuts together so a
            // tight tree can skip a node with a single predictable branch.
            let horizontal = (pw <= sx) & (ph <= node.ah);
            let vertical = (ph <= sy) & (pw <= node.aw);
            if !(horizontal | vertical) {
                continue;
            }
            if horizontal && (!BLINK || !rng.next_u32().is_multiple_of(20)) {
                let rem = sx - pw;
                let cs = node.h.abs_diff(ph);
                let len = if ph < node.h { pw } else { node.w };
                let (k1, k2) = score_guill::<RULE>(rem, cs, len, ph);
                if (k1, k2, si, vi) < (b1, b2, best_si, best_vi) {
                    b1 = k1;
                    b2 = k2;
                    best_si = si;
                    best_vi = vi;
                    *best = Some(GuillBest { k1, k2, si, vi, ax: 0, pw, ph, rot });
                    if k1 == 0 && k2 == 0 {
                        return;
                    }
                }
            }
            if vertical && (!BLINK || !rng.next_u32().is_multiple_of(20)) {
                let rem = sy - ph;
                let cs = node.w.abs_diff(pw);
                let len = if pw < node.w { ph } else { node.h };
                let (k1, k2) = score_guill::<RULE>(rem, cs, len, pw);
                if (k1, k2, si, vi) < (b1, b2, best_si, best_vi) {
                    b1 = k1;
                    b2 = k2;
                    best_si = si;
                    best_vi = vi;
                    *best = Some(GuillBest { k1, k2, si, vi, ax: 1, pw, ph, rot });
                    if k1 == 0 && k2 == 0 {
                        return;
                    }
                }
            }
        }
    }
}

/// Outcome of a single ruin-and-recreate rebuild attempt.
enum RebuildOutcome {
    /// Accepted (`new_val <= max_left_val`); emitted into `out` and `left`.
    Accepted(u128),
    /// Provably rejected mid-rebuild (`left_val > max_left_val`); skipped emission.
    Rejected,
    /// Probe budget exhausted.
    BudgetExhausted,
}

/// Reusable per-search scratch buffers and RNG/budget state for R&R rebuilds.
struct RrScratch {
    out: Vec<Vec<Placed>>,
    left: Vec<usize>,
    rng: SmallRng,
    budget: usize,
}

/// Returns whether the part fit, or None when out of search probes.
fn try_insert(
    trees: &mut [SlicingTree2D],
    cfg: &Rr2DConfig<'_>,
    row: usize,
    mv: RrMove,
    st: &mut RrScratch,
) -> Option<bool> {
    let Rr2DConfig { cap_w, cap_h, shapes, .. } = *cfg;
    let RrMove { k, rule, blink } = mv;
    let sh = &shapes[row];
    let orients = &sh.orients[..sh.orient_count];
    let mut best: Option<GuillBest> = None;
    let mut tried_empty = false;
    for (si, tree) in trees.iter().take(k).enumerate() {
        if tree.hot.is_empty() {
            if !tried_empty {
                tried_empty = true;
                for &(pw, ph, rot) in orients {
                    let k1 = u64::MAX - 2;
                    let k2 = u64::from((cap_w - pw).min(cap_h - ph));
                    if best.as_ref().is_none_or(|b| (k1, k2) < (b.k1, b.k2)) {
                        best = Some(GuillBest { k1, k2, si, vi: NO_NODE, ax: 0, pw, ph, rot });
                    }
                }
            }
            continue;
        }
        if tree.free_area() < sh.area || tree.live.is_empty() {
            continue;
        }
        let cost = tree.live.len().saturating_mul(sh.orient_count).max(1);
        st.budget = st.budget.checked_sub(cost)?;
        match (rule, blink) {
            (0, false) => scan_tree_guill::<0, false>(tree, si, orients, &mut best, &mut st.rng),
            (0, true) => scan_tree_guill::<0, true>(tree, si, orients, &mut best, &mut st.rng),
            (1, false) => scan_tree_guill::<1, false>(tree, si, orients, &mut best, &mut st.rng),
            (1, true) => scan_tree_guill::<1, true>(tree, si, orients, &mut best, &mut st.rng),
            (2, false) => scan_tree_guill::<2, false>(tree, si, orients, &mut best, &mut st.rng),
            (2, true) => scan_tree_guill::<2, true>(tree, si, orients, &mut best, &mut st.rng),
            (_, false) => scan_tree_guill::<3, false>(tree, si, orients, &mut best, &mut st.rng),
            (_, true) => scan_tree_guill::<3, true>(tree, si, orients, &mut best, &mut st.rng),
        }
        if best.is_some_and(|b| b.k1 == 0 && b.k2 == 0) {
            break;
        }
    }
    if let Some(b) = best {
        trees[b.si].insert(b.vi, b.ax, row, b.pw, b.ph, b.rot);
        Some(true)
    } else {
        Some(false)
    }
}

/// Rebuild `k` guillotine sheets using Lazy Slicing Trees (`SlicingTree2D`),
/// aborting immediately the instant unplaced pool weight exceeds `max_left_val`
/// and deferring tree emission until acceptance is guaranteed.
fn recreate_k_guillotine(
    trees: &mut Vec<SlicingTree2D>,
    cfg: &Rr2DConfig<'_>,
    order: &[usize],
    mv: RrMove,
    max_left_val: u128,
    st: &mut RrScratch,
) -> RebuildOutcome {
    let Rr2DConfig { cap_w, cap_h, min_w, min_h, shapes, .. } = *cfg;
    let k = mv.k;
    if trees.len() < k {
        trees.resize_with(k, || SlicingTree2D::new(cap_w, cap_h, min_w, min_h));
    }
    for t in trees.iter_mut().take(k) {
        t.clear();
    }
    st.left.clear();
    let mut left_val = 0u128;
    for &row in order {
        let sh = &shapes[row];
        let Some(inserted) = try_insert(trees, cfg, row, mv, st) else {
            return RebuildOutcome::BudgetExhausted;
        };
        if !inserted {
            left_val += u128::from(sh.dff_blend);
            if left_val > max_left_val {
                return RebuildOutcome::Rejected;
            }
            st.left.push(row);
        }
    }
    if st.out.len() < k {
        st.out.resize_with(k, Vec::new);
    }
    for (dst, t) in st.out.iter_mut().take(k).zip(trees.iter_mut().take(k)) {
        dst.clear();
        t.emit(dst);
    }
    RebuildOutcome::Accepted(left_val)
}

#[derive(Clone, Copy)]
struct MaxRectsBest {
    k1: u64,
    k2: u64,
    si: usize,
    placed: Placed,
}

#[inline]
fn scan_sheet_maxrects<const RULE: u8, const BLINK: bool>(
    st: &SwarsMaxRects,
    si: usize,
    row: usize,
    sh: &Shape,
    best: &mut Option<MaxRectsBest>,
    rng: &mut SmallRng,
) {
    let mut b1 = best.map_or(u64::MAX, |b| b.k1);
    let mut b2 = best.map_or(u64::MAX, |b| b.k2);
    let orients = &sh.orients[..sh.orient_count];
    for f in &st.free {
        let r = f.rect;
        for &(pw, ph, rot) in orients {
            if pw > r.width || ph > r.height {
                continue;
            }
            if BLINK && rng.next_u32().is_multiple_of(20) {
                continue;
            }
            let dw = r.width - pw;
            let dh = r.height - ph;
            let (k1, k2) = match RULE {
                0 => (r.area() - sh.area, u64::from(dw.min(dh))),
                1 => (u64::from(dw.min(dh)), u64::from(dw.max(dh))),
                2 => (u64::from(r.y + ph), u64::from(r.x)),
                _ => (u64::from(dw.max(dh)), u64::from(dw.min(dh))),
            };
            if k1 < b1 || (k1 == b1 && k2 < b2) {
                b1 = k1;
                b2 = k2;
                *best = Some(MaxRectsBest {
                    k1,
                    k2,
                    si,
                    placed: Placed { row, x: r.x, y: r.y, w: pw, h: ph, rotated: rot },
                });
                if k1 == 0 && k2 == 0 {
                    return;
                }
            }
        }
    }
}

/// Rebuild `k` unrestricted sheets using 4-lane SWAR `u128` partitioned MaxRects,
/// aborting immediately the instant unplaced area exceeds `max_left_val`.
fn recreate_k_maxrects(
    sheets: &mut Vec<SwarsMaxRects>,
    cfg: &Rr2DConfig<'_>,
    order: &[usize],
    mv: RrMove,
    max_left_val: u128,
    st: &mut RrScratch,
) -> RebuildOutcome {
    let Rr2DConfig { cap_w, cap_h, min_w, min_h, shapes, .. } = *cfg;
    let RrMove { k, rule, blink } = mv;
    if sheets.len() < k {
        sheets.resize_with(k, || SwarsMaxRects::new(min_w, min_h));
    }
    for s in sheets.iter_mut().take(k) {
        s.reset(cap_w, cap_h);
    }
    if st.out.len() < k {
        st.out.resize_with(k, Vec::new);
    }
    for v in st.out.iter_mut().take(k) {
        v.clear();
    }
    st.left.clear();
    let mut left_val = 0u128;
    for &row in order {
        let sh = &shapes[row];
        let mut best: Option<MaxRectsBest> = None;
        let mut tried_empty = false;
        for (si, sheet) in sheets.iter().take(k).enumerate() {
            if st.out[si].is_empty() {
                if tried_empty {
                    continue;
                }
                tried_empty = true;
            } else if !sheet.can_fit_shape(sh) {
                continue;
            }
            let cost = sheet.free.len().saturating_mul(sh.orient_count).max(1);
            let Some(rem_budget) = st.budget.checked_sub(cost) else {
                return RebuildOutcome::BudgetExhausted;
            };
            st.budget = rem_budget;
            match (rule, blink) {
                (0, false) => {
                    scan_sheet_maxrects::<0, false>(sheet, si, row, sh, &mut best, &mut st.rng)
                }
                (0, true) => {
                    scan_sheet_maxrects::<0, true>(sheet, si, row, sh, &mut best, &mut st.rng)
                }
                (1, false) => {
                    scan_sheet_maxrects::<1, false>(sheet, si, row, sh, &mut best, &mut st.rng)
                }
                (1, true) => {
                    scan_sheet_maxrects::<1, true>(sheet, si, row, sh, &mut best, &mut st.rng)
                }
                (2, false) => {
                    scan_sheet_maxrects::<2, false>(sheet, si, row, sh, &mut best, &mut st.rng)
                }
                (2, true) => {
                    scan_sheet_maxrects::<2, true>(sheet, si, row, sh, &mut best, &mut st.rng)
                }
                (_, false) => {
                    scan_sheet_maxrects::<3, false>(sheet, si, row, sh, &mut best, &mut st.rng)
                }
                (_, true) => {
                    scan_sheet_maxrects::<3, true>(sheet, si, row, sh, &mut best, &mut st.rng)
                }
            }
            if best.is_some_and(|b| b.k1 == 0 && b.k2 == 0) {
                break;
            }
        }
        if let Some(MaxRectsBest { si, placed: p, .. }) = best {
            st.out[si].push(p);
            if sheets[si]
                .cut(Rect { x: p.x, y: p.y, width: p.w, height: p.h }, &mut st.budget)
                .is_none()
            {
                return RebuildOutcome::BudgetExhausted;
            }
        } else {
            left_val += u128::from(sh.area);
            if left_val > max_left_val {
                return RebuildOutcome::Rejected;
            }
            st.left.push(row);
        }
    }
    RebuildOutcome::Accepted(left_val)
}

fn single_stock(problem: &TwoDProblem) -> Option<(&super::Sheet2D, usize)> {
    let [sheet] = problem.sheets.as_slice() else { return None };
    if sheet.edge_kerf_relief {
        return None;
    }
    let count: usize = problem.demands.iter().map(|d| d.quantity).sum();
    if !(2..=MAX_PARTS).contains(&count) {
        return None;
    }
    Some((sheet, count))
}

// Both searches need the same padded orientations. Only the repair search
// needs the more expensive grid divisors and square-root weights.
fn fitting_shapes(
    problem: &TwoDProblem,
    k: u32,
    cap_w: u32,
    cap_h: u32,
) -> Option<(Vec<Shape>, u32, u32)> {
    let mut shapes = Vec::with_capacity(problem.demands.len());
    let (mut min_w, mut min_h) = (cap_w, cap_h);
    for d in &problem.demands {
        let pw = d.width.checked_add(k)?;
        let ph = d.height.checked_add(k)?;
        let mut orients = [(0, 0, false); 2];
        let mut oc = 0usize;
        if pw <= cap_w && ph <= cap_h {
            orients[oc] = (pw, ph, false);
            oc += 1;
            min_w = min_w.min(pw);
            min_h = min_h.min(ph);
        }
        if d.can_rotate && pw != ph && ph <= cap_w && pw <= cap_h {
            orients[oc] = (ph, pw, true);
            oc += 1;
            min_w = min_w.min(ph);
            min_h = min_h.min(pw);
        }
        if oc == 0 {
            return None;
        }
        let area = area_u64(pw, ph);
        shapes.push(Shape {
            orients,
            orient_count: oc,
            area,
            sqrt_area: 1,
            dff_blend: area,
            sqrt_dff: 1,
            width: pw,
            height: ph,
            max_side: pw.max(ph),
        });
    }

    Some((shapes, min_w, min_h))
}

/// Ultra-fast multi-order constructive Lazy Slicing-Tree seed for single-stock
/// 2D orders (`guillotine = true`). Runs 4 deterministic orderings in microseconds
/// and only materializes `Placement2D` strings and drop metrics for the winner.
pub(super) fn fast_slicing_seed(
    problem: &TwoDProblem,
    options: &TwoDOptions,
) -> Option<TwoDSolution> {
    let (sheet, count) = single_stock(problem)?;
    let k = sheet.kerf;
    let cap_w = sheet.width.checked_add(k)?;
    let cap_h = sheet.height.checked_add(k)?;
    let (shapes, min_w, min_h) = fitting_shapes(problem, k, cap_w, cap_h)?;

    let mut base_rows: Vec<usize> = Vec::with_capacity(count);
    for (row, d) in problem.demands.iter().enumerate() {
        base_rows.extend(std::iter::repeat_n(row, d.quantity));
    }

    let max_sheets = sheet.quantity.unwrap_or(count).min(count);
    let mut dummy_rng = SmallRng::seed_from_u64(0);
    let mut trees: Vec<SlicingTree2D> = Vec::new();
    let mut best_bins: Option<Vec<Vec<Placed>>> = None;
    let mut best_len = max_sheets.saturating_add(1);
    let mut order = base_rows.clone();

    for mode in 0..4u8 {
        order.copy_from_slice(&base_rows);
        order.sort_unstable_by_key(|&r| {
            let sh = &shapes[r];
            let primary = match mode {
                0 => sh.area,
                1 => u64::from(sh.max_side),
                2 => u64::from(sh.height),
                _ => u64::from(sh.width),
            };
            (Reverse(primary), Reverse(sh.area), r)
        });
        let mut active_trees = 0usize;
        let mut ok = true;
        let mut prev_row: Option<usize> = None;
        let mut first_possible = 0usize;
        for &row in &order {
            if prev_row != Some(row) {
                first_possible = 0;
                prev_row = Some(row);
            }
            let sh = &shapes[row];
            let orients = &sh.orients[..sh.orient_count];
            let mut best: Option<GuillBest> = None;
            for (si, tree) in trees.iter().take(active_trees).enumerate().skip(first_possible) {
                if tree.free_area() < sh.area || tree.live.is_empty() {
                    continue;
                }
                scan_tree_guill::<0, false>(tree, si, orients, &mut best, &mut dummy_rng);
                if best.is_some_and(|b| b.k1 == 0 && b.k2 == 0) {
                    break;
                }
            }
            if let Some(b) = best {
                trees[b.si].insert(b.vi, b.ax, row, b.pw, b.ph, b.rot);
            } else {
                first_possible = active_trees;
                if active_trees + 1 >= best_len {
                    ok = false;
                    break;
                }
                if active_trees == trees.len() {
                    trees.push(SlicingTree2D::new(cap_w, cap_h, min_w, min_h));
                } else {
                    trees[active_trees].clear();
                }
                let &(pw, ph, rot) =
                    orients.iter().min_by_key(|&&(pw, ph, _)| (cap_w - pw).min(cap_h - ph))?;
                trees[active_trees].insert(NO_NODE, 0, row, pw, ph, rot);
                active_trees += 1;
            }
        }
        // Opening a tree already stopped the attempt before reaching best_len.
        if ok {
            best_len = active_trees;
            let mut bins = Vec::with_capacity(active_trees);
            for t in trees.iter_mut().take(active_trees) {
                let mut placements = Vec::with_capacity(t.hot.len().div_ceil(2));
                t.emit(&mut placements);
                bins.push(placements);
            }
            best_bins = Some(bins);
        }
    }

    let bins = best_bins?;
    let layouts = materialize_placements(problem, k, bins);
    TwoDSolution::from_layouts(
        "slicing_tree",
        true,
        &problem.sheets,
        layouts,
        Vec::new(),
        SolverMetrics2D {
            iterations: 4,
            explored_states: count * 4,
            notes: vec!["multi-order constructive lazy slicing tree".into()],
        },
        options.min_usable_side,
    )
    .ok()
}

fn materialize_placements(
    problem: &TwoDProblem,
    kerf: u32,
    bins: Vec<Vec<Placed>>,
) -> Vec<(usize, Vec<Placement2D>)> {
    bins.into_iter()
        .map(|bin| {
            let placements = bin
                .into_iter()
                .map(|p| Placement2D {
                    name: problem.demands[p.row].name.clone(),
                    x: p.x,
                    y: p.y,
                    width: p.w - kerf,
                    height: p.h - kerf,
                    rotated: p.rotated,
                })
                .collect();
            (0, placements)
        })
        .collect()
}

fn extract_sheet_rows(problem: &TwoDProblem, solution: &TwoDSolution) -> Option<Vec<Vec<usize>>> {
    if !solution.unplaced.is_empty() {
        return None;
    }
    let mut remaining: Vec<usize> = problem.demands.iter().map(|d| d.quantity).collect();
    let mut by_key: BTreeMap<(&str, u32, u32), Vec<usize>> = BTreeMap::new();
    for (idx, d) in problem.demands.iter().enumerate() {
        by_key.entry((d.name.as_str(), d.width, d.height)).or_default().push(idx);
    }
    let mut sheet_rows = Vec::with_capacity(solution.layouts.len());
    for layout in &solution.layouts {
        let mut rows = Vec::with_capacity(layout.placements.len());
        for p in &layout.placements {
            let (orig_w, orig_h) =
                if p.rotated { (p.height, p.width) } else { (p.width, p.height) };
            let bucket = by_key.get(&(p.name.as_str(), orig_w, orig_h))?;
            let &row = bucket.iter().find(|&&idx| {
                remaining[idx] > 0 && (!p.rotated || problem.demands[idx].can_rotate)
            })?;
            remaining[row] -= 1;
            rows.push(row);
        }
        sheet_rows.push(rows);
    }
    remaining.into_iter().all(|q| q == 0).then_some(sheet_rows)
}

#[derive(Clone)]
enum SheetData<'a> {
    Seed(&'a [Placement2D]),
    Packed(Vec<Placed>),
}

#[derive(Clone)]
struct RrSheet<'a> {
    data: SheetData<'a>,
    rows: Vec<usize>,
    used: u64,
}

fn finalize_sheets(
    problem: &TwoDProblem,
    kerf: u32,
    sheets: Vec<SheetData<'_>>,
) -> MaterializedSheets {
    sheets
        .into_iter()
        .map(|data| match data {
            SheetData::Seed(placements) => (0usize, placements.to_vec()),
            SheetData::Packed(placed) => {
                let mut mat = materialize_placements(problem, kerf, vec![placed]);
                mat.pop().unwrap_or_else(|| (0usize, Vec::new()))
            }
        })
        .collect()
}

struct Rr2DConfig<'a> {
    cap_w: u32,
    cap_h: u32,
    kerf: u32,
    min_w: u32,
    min_h: u32,
    shapes: &'a [Shape],
    lower: usize,
    guillotine: bool,
    probe_budget: usize,
}

#[derive(Clone, Copy)]
struct RepairAttempt {
    seed: u64,
    half_runs: usize,
    margin: u128,
}

fn remove_emptiest(sheets: &mut Vec<RrSheet<'_>>, lower: usize) -> Option<Vec<usize>> {
    if sheets.len() <= lower.max(1) {
        return None;
    }
    let (index, _) = sheets.iter().enumerate().min_by_key(|&(_, s)| s.used)?;
    Some(sheets.swap_remove(index).rows)
}

/// Goal-Driven Ruin-and-Recreate for 2D sheets: dissolves the emptiest sheet into
/// an unplaced pool and iteratively ruins `1..=K` sheets (`K = 5` for guillotine,
/// `K = 3` for unrestricted), rebuilding them with Lazy Slicing Trees or SWAR-`u128`
/// MaxRects under deterministic integer plateau-walk acceptance.
fn goal_driven_rr_2d(
    problem: &TwoDProblem,
    attempt: RepairAttempt,
    cfg: &Rr2DConfig<'_>,
    seed_layouts: &MaterializedSheets,
    seed_rows: Vec<Vec<usize>>,
) -> (Option<MaterializedSheets>, usize, usize) {
    let Rr2DConfig { kerf, shapes, lower, guillotine, probe_budget, .. } = *cfg;
    let start_sheets = seed_layouts.len();
    if seed_rows.len() != start_sheets {
        return (None, 0, 0);
    }

    let pool_weight = |r: usize| -> u128 {
        if guillotine { u128::from(shapes[r].dff_blend) } else { u128::from(shapes[r].area) }
    };

    let mut cur: Vec<RrSheet<'_>> = seed_layouts
        .iter()
        .zip(seed_rows)
        .map(|((_, placements), rows)| {
            let used = rows.iter().map(|&r| shapes[r].area).sum();
            RrSheet { data: SheetData::Seed(placements), rows, used }
        })
        .collect();

    let mut best_sheets: Option<Vec<SheetData<'_>>> = None;
    let mut best_count = start_sheets;

    let Some(mut pool) = remove_emptiest(&mut cur, lower) else { return (None, 0, 0) };
    let mut pool_val: u128 = pool.iter().map(|&r| pool_weight(r)).sum();
    let mut best_pool_val = pool_val;
    let mut since_improve = 0usize;

    let seed = attempt.seed ^ (start_sheets as u64);
    let max_k: u32 = if guillotine { 5 } else { 3 };
    let max_iters = if guillotine {
        start_sheets.saturating_mul(60).clamp(200, 1_000)
    } else {
        start_sheets.saturating_mul(45).clamp(160, 800)
    };
    let max_iters = max_iters * attempt.half_runs / 2;
    let mut rr = RrScratch {
        out: Vec::with_capacity(6),
        left: Vec::with_capacity(64),
        rng: SmallRng::seed_from_u64(seed),
        budget: probe_budget,
    };
    let mut trees: Vec<SlicingTree2D> = Vec::new();
    let mut free_sheets: Vec<SwarsMaxRects> = Vec::new();
    let mut pick = Vec::with_capacity(6);
    let mut combined = Vec::with_capacity(128);
    let mut keyed: Vec<(u64, usize)> = Vec::with_capacity(128);
    let mut iters = 0usize;

    let stall_limit = (max_iters / 2).max(if guillotine { 90 } else { 60 });
    for _ in 0..max_iters {
        if rr.budget < 256 || since_improve >= stall_limit {
            break;
        }
        if pool.is_empty() {
            // We removed one sheet before this round and rebuilding never
            // creates another, so every complete repair improves the count.
            best_count = cur.len();
            best_sheets = Some(cur.iter().map(|s| s.data.clone()).collect());
            let Some(next) = remove_emptiest(&mut cur, lower) else { break };
            pool = next;
            pool_val = pool.iter().map(|&r| pool_weight(r)).sum();
            best_pool_val = pool_val;
            since_improve = 0;
            continue;
        }
        iters += 1;

        let k = ((rr.rng.next_u32() % max_k) as usize + 1).min(cur.len());
        pick.clear();
        while pick.len() < k {
            let mut c = (rr.rng.next_u32() as usize) % cur.len();
            let c2 = (rr.rng.next_u32() as usize) % cur.len();
            if cur[c2].used < cur[c].used && (rr.rng.next_u32() & 1) == 0 {
                c = c2;
            }
            if !pick.contains(&c) {
                pick.push(c);
            }
        }

        combined.clear();
        combined.extend_from_slice(&pool);
        for &c in &pick {
            combined.extend_from_slice(&cur[c].rows);
        }

        let mode = rr.rng.next_u32() % if guillotine { 5 } else { 4 };
        let noise_band: u64 = match rr.rng.next_u32() % 3 {
            0 => 0,
            1 => 150,
            _ => 300,
        };
        keyed.clear();
        for &row in &combined {
            let sh = &shapes[row];
            let base = match mode {
                0 => sh.sqrt_area,
                1 => u64::from(sh.height),
                2 => u64::from(sh.width),
                3 => u64::from(sh.max_side),
                _ => sh.sqrt_dff,
            };
            let factor = if noise_band == 0 {
                1000
            } else {
                let delta = u64::from(rr.rng.next_u32()) % (2 * noise_band + 1);
                1000 - noise_band + delta
            };
            keyed.push((base.saturating_mul(factor), row));
        }
        keyed.sort_unstable_by_key(|&(k, row)| (Reverse(k), row));
        combined.clear();
        combined.extend(keyed.iter().map(|&(_, r)| r));

        let mv =
            RrMove { k, rule: (rr.rng.next_u32() % 4) as u8, blink: (rr.rng.next_u32() & 1) == 1 };
        let outcome = if guillotine {
            let ceiling = best_pool_val.saturating_add(attempt.margin);
            recreate_k_guillotine(&mut trees, cfg, &combined, mv, ceiling, &mut rr)
        } else {
            recreate_k_maxrects(&mut free_sheets, cfg, &combined, mv, pool_val, &mut rr)
        };
        match outcome {
            RebuildOutcome::BudgetExhausted => break,
            RebuildOutcome::Rejected => {
                since_improve += 1;
            }
            RebuildOutcome::Accepted(new_val) => {
                for (j, placed) in rr.out.iter_mut().take(k).enumerate() {
                    let taken = std::mem::take(placed);
                    let rows: Vec<usize> = taken.iter().map(|p| p.row).collect();
                    let used = rows.iter().map(|&r| shapes[r].area).sum();
                    cur[pick[j]] = RrSheet { data: SheetData::Packed(taken), rows, used };
                }
                // Drop any emptied sheets immediately so R&R never bills an empty sheet.
                cur.retain(|s| !s.rows.is_empty());
                std::mem::swap(&mut pool, &mut rr.left);
                pool_val = new_val;
                if new_val < best_pool_val {
                    best_pool_val = new_val;
                    since_improve = 0;
                } else {
                    since_improve += 1;
                }
            }
        }
    }

    cur.retain(|s| !s.rows.is_empty());
    if pool.is_empty() && cur.len() < best_count {
        best_sheets = Some(cur.into_iter().map(|s| s.data).collect());
    }
    let best_layouts = best_sheets.map(|sheets| finalize_sheets(problem, kerf, sheets));
    let used_probes = probe_budget.saturating_sub(rr.budget);
    (best_layouts, iters, used_probes)
}

/// Challenge a single-stock 2D incumbent using Space-Driven Niche-Best-Fit Skyline,
/// exact 2-to-1 contour consolidation, and Lazy Slicing-Tree / SWAR-`u128` MaxRects
/// Goal-Driven Ruin-and-Recreate.
pub(super) fn challenger(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    incumbent: Option<&TwoDSolution>,
    guide: &(usize, Vec<u64>),
) -> Option<TwoDSolution> {
    challenge(problem, options, incumbent, guide, None)
}

pub(super) fn refine(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    incumbent: &TwoDSolution,
    guide: &(usize, Vec<u64>),
    work: &mut SolverMetrics2D,
) -> Option<TwoDSolution> {
    challenge(problem, options, Some(incumbent), guide, Some(work))
}

fn challenge(
    problem: &TwoDProblem,
    options: &TwoDOptions,
    incumbent: Option<&TwoDSolution>,
    guide: &(usize, Vec<u64>),
    work: Option<&mut SolverMetrics2D>,
) -> Option<TwoDSolution> {
    let (sheet, count) = single_stock(problem)?;
    let k = sheet.kerf;
    let cap_w = sheet.width.checked_add(k)?;
    let cap_h = sheet.height.checked_add(k)?;
    let cap_area = area_u64(cap_w, cap_h);
    let (lower, dff_weights) = (guide.0, &guide.1);

    let mut target = sheet.quantity.unwrap_or(count).min(count);
    if let Some(inc) = incumbent.filter(|s| s.unplaced.is_empty()) {
        if inc.sheet_count <= lower {
            return None;
        }
        target = target.min(inc.sheet_count.saturating_sub(1));
    }
    if target < lower.max(1) {
        return None;
    }

    let (mut shapes, min_w, min_h) = fitting_shapes(problem, k, cap_w, cap_h)?;
    let mut counts = Vec::with_capacity(shapes.len());
    let (mut gx, mut gy) = (0u32, 0u32);
    let mut total_padded_area = 0u128;
    for (row, shape) in shapes.iter_mut().enumerate() {
        for &(w, h, _) in &shape.orients[..shape.orient_count] {
            gx = gcd(gx, w);
            gy = gcd(gy, h);
        }
        let qty = problem.demands[row].quantity;
        let dff_w = dff_weights.get(row).copied().unwrap_or(shape.area);
        shape.dff_blend = (shape.area.saturating_add(dff_w) / 2).max(1);
        shape.sqrt_area = shape.area.isqrt().max(1);
        shape.sqrt_dff = shape.dff_blend.isqrt();
        total_padded_area += u128::from(shape.area) * qty as u128;
        counts.push(qty);
    }

    let mut iterations = 0usize;
    let mut explored = 0usize;
    let mut cur_target = target;
    let mut best_layouts: Option<Vec<(usize, Vec<Placement2D>)>> = None;
    let mut best_rows: Option<Vec<Vec<usize>>> = None;

    // Fast exact 1-sheet contour check when all parts fit in a single sheet (recovers
    // interlocking kerfed pinwheels and exact single-sheet layouts cleanly).
    if work.is_none() && lower == 1 && total_padded_area <= u128::from(cap_area) && count <= 64 {
        let all_rows: Vec<usize> =
            counts.iter().enumerate().flat_map(|(r, &c)| std::iter::repeat_n(r, c)).collect();
        if let Some(placed) =
            contour::pack_one_sheet(sheet, &problem.demands, &all_rows, options.guillotine_required)
        {
            best_layouts = Some(vec![(0, placed)]);
            best_rows = Some(vec![all_rows]);
            cur_target = 0;
            iterations += 1;
        }
    }

    // Phase 0 (Microsecond fast path, unrestricted): Space-Driven Niche-Best-Fit Skyline
    // with exact-completion tie-breaking and SWO priority boosts.
    if !options.guillotine_required
        && cur_target >= lower.max(1)
        && problem.demands.len() <= MAX_NICHE_DEMANDS
    {
        let mut niche_budget = MAX_NICHE_PROBES;
        let niche_ctx = NicheCtx { shapes: &shapes, cap_w, cap_h, gx, gy };
        'niche_done: for transposed in [false, true] {
            for size_mode in 0..3u8 {
                let mut prios = vec![0u32; shapes.len()];
                for _ in 0..5 {
                    iterations += 1;
                    let Some((ok, stranded)) = pack_niche_skyline(
                        &niche_ctx,
                        &counts,
                        cur_target,
                        &prios,
                        size_mode,
                        transposed,
                        &mut niche_budget,
                    ) else {
                        break 'niche_done;
                    };
                    if let Some(bins) = ok {
                        cur_target = bins.len().saturating_sub(1);
                        let rows: Vec<Vec<usize>> =
                            bins.iter().map(|b| b.iter().map(|p| p.row).collect()).collect();
                        best_layouts = Some(materialize_placements(problem, k, bins));
                        best_rows = Some(rows);
                        if cur_target < lower.max(1) {
                            break 'niche_done;
                        }
                        prios.fill(0);
                    } else if stranded.is_empty() {
                        break;
                    } else {
                        for r in stranded {
                            prios[r] = prios[r].saturating_add(1);
                        }
                    }
                }
            }
        }
        explored += MAX_NICHE_PROBES.saturating_sub(niche_budget);
    }

    // Phase 1: Goal-Driven Ruin-and-Recreate starting from the tightest complete layout
    // (Phase 0 winner if better, else incoming incumbent; or a quick initial build when
    // no complete incumbent exists).
    let (seed_layouts, seed_rows, already_better) =
        if let (Some(l), Some(r)) = (best_layouts.take(), best_rows.take()) {
            (l, r, true)
        } else if let Some(inc) = incumbent
            && inc.unplaced.is_empty()
            && let Some(rows) = extract_sheet_rows(problem, inc)
        {
            let mats = inc.layouts.iter().map(|l| (0usize, l.placements.clone())).collect();
            (mats, rows, false)
        } else {
            return None;
        };

    let probe_budget =
        if options.guillotine_required { MAX_RR_PROBES_GUILL } else { MAX_RR_PROBES_FREE };
    let repaired = if seed_layouts.len() > lower {
        let cfg = Rr2DConfig {
            cap_w,
            cap_h,
            kerf: k,
            min_w,
            min_h,
            shapes: &shapes,
            lower: lower.max(1),
            guillotine: options.guillotine_required,
            probe_budget,
        };
        let (rr_best, rr_iters, rr_probes) = if let Some(metrics) = work {
            let result = refinement::repair(
                problem,
                options.seed.unwrap_or(0),
                &cfg,
                &seed_layouts,
                &seed_rows,
            );
            metrics.iterations = result.1;
            metrics.explored_states = result.2;
            result
        } else {
            let attempt = RepairAttempt {
                seed: options.seed.unwrap_or(0x504C_5957_4F4F_4432),
                half_runs: 2,
                margin: 0,
            };
            goal_driven_rr_2d(problem, attempt, &cfg, &seed_layouts, seed_rows)
        };
        iterations += rr_iters;
        explored += rr_probes;
        rr_best
    } else {
        None
    };
    // A fresh seed may be an improvement in its own right. A seed
    // copied from the incumbent may only be returned after repair.
    let final_layouts = repaired.or_else(|| already_better.then_some(seed_layouts))?;

    if sheet.quantity.is_some_and(|q| final_layouts.len() > q) {
        return None;
    }

    let sol = TwoDSolution::from_layouts(
        "adaptive_spaces_2d",
        options.guillotine_required,
        &problem.sheets,
        final_layouts,
        Vec::new(),
        SolverMetrics2D {
            iterations: iterations.max(1),
            explored_states: explored,
            notes: vec![if options.guillotine_required {
                "2D lazy slicing-tree goal-driven ruin-and-recreate".into()
            } else {
                "2D niche-skyline + SWAR-u128 MaxRects goal-driven ruin-and-recreate".into()
            }],
        },
        options.min_usable_side,
    )
    .ok()?;

    if let Some(inc) = incumbent {
        if inc.unplaced.is_empty() {
            (sol.sheet_count < inc.sheet_count).then_some(sol)
        } else {
            sol.is_better_than(inc).then_some(sol)
        }
    } else {
        Some(sol)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::two_d::{
        RectDemand2D, Sheet2D, bounded_search::validate_solution, guillotine::solve_guillotine,
    };

    #[test]
    fn swar_u128_containment_and_overlap_match_scalar_geometry() {
        let mut rng = SmallRng::seed_from_u64(0x5741_5231);
        for _ in 0..5_000 {
            let x1 = rng.next_u32() % 500_000;
            let y1 = rng.next_u32() % 500_000;
            let w1 = 1 + (rng.next_u32() % 500_000);
            let h1 = 1 + (rng.next_u32() % 500_000);
            let x2 = rng.next_u32() % 500_000;
            let y2 = rng.next_u32() % 500_000;
            let w2 = 1 + (rng.next_u32() % 500_000);
            let h2 = 1 + (rng.next_u32() % 500_000);
            let a = Rect { x: x1, y: y1, width: w1, height: h1 };
            let b = Rect { x: x2, y: y2, width: w2, height: h2 };
            let ka = pack_rect_swar(a);
            let kb = pack_rect_swar(b);
            assert_eq!(swar_contains(ka, kb), a.contains(b));
            assert_eq!(swar_contains(kb, ka), b.contains(a));
            assert_eq!(swar_contains(ka, pack_rect_overlap_dual(b)), a.intersects(b));
            assert_eq!(swar_contains(kb, pack_rect_overlap_dual(a)), b.intersects(a));
        }
        use super::super::maxrects::SWAR_LANE_MAX;
        let max_rect = Rect { x: 0, y: 0, width: SWAR_LANE_MAX, height: SWAR_LANE_MAX };
        let corner = Rect { x: SWAR_LANE_MAX - 10, y: SWAR_LANE_MAX - 10, width: 10, height: 10 };
        let origin = Rect { x: 0, y: 0, width: 10, height: 10 };
        assert!(swar_contains(pack_rect_swar(max_rect), pack_rect_swar(corner)));
        assert!(swar_contains(pack_rect_swar(max_rect), pack_rect_swar(origin)));
        assert!(!swar_contains(pack_rect_swar(corner), pack_rect_overlap_dual(origin)));
        assert!(swar_contains(pack_rect_swar(max_rect), pack_rect_overlap_dual(corner)));
    }

    #[test]
    fn lazy_slicing_tree_emits_valid_kerfed_guillotine_plywood_sheets() {
        // 4x8 ft kerfed fixed-grain plywood cabinet cut list:
        // two full-height stiles (1220x1200) + four half-height panels (1217x598).
        // With 3 mm kerf: 1220 + 3 + 1217 = 2440 and 598 + 3 + 598 = 1199 <= 1220,
        // so one stile sits beside two stacked panels on each sheet (2 sheets optimal).
        // NFDH shelves cannot split the right column and require 3 sheets.
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "ply4x8".into(),
                width: 2440,
                height: 1220,
                cost: 1.0,
                quantity: None,
                kerf: 3,
                edge_kerf_relief: false,
            }],
            demands: vec![
                RectDemand2D {
                    name: "stile".into(),
                    width: 1220,
                    height: 1200,
                    quantity: 2,
                    can_rotate: false,
                },
                RectDemand2D {
                    name: "panel".into(),
                    width: 1217,
                    height: 598,
                    quantity: 4,
                    can_rotate: false,
                },
            ],
        };
        let opts = TwoDOptions { guillotine_required: true, seed: Some(42), ..Default::default() };
        let inc = super::super::shelf::solve_nfdh(&problem, &opts).expect("shelf baseline");
        assert_eq!(inc.sheet_count, 3, "NFDH shelf packing must use 3 sheets");
        let sol = challenger(
            &problem,
            &opts,
            Some(&inc),
            &best_dff_guide(&problem, None).expect("single stock"),
        )
        .expect("slicing-tree R&R must strictly beat NFDH shelf baseline");
        assert!(sol.guillotine && sol.unplaced.is_empty());
        assert_eq!(sol.sheet_count, 2);
        assert!(sol.layouts.iter().all(|l| !l.placements.is_empty()));
        assert!(validate_solution(&problem, &sol).is_ok());
        crate::two_d::geometry::assert_slicing(&sol);

        let mut work = SolverMetrics2D { iterations: 0, explored_states: 0, notes: Vec::new() };
        let guide = best_dff_guide(&problem, None).expect("single stock");
        let repaired = refine(&problem, &opts, &inc, &guide, &mut work).expect("group repair");
        assert_eq!(repaired.sheet_count, 2);
        validate_solution(&problem, &repaired).expect("all pieces retained");
        crate::two_d::geometry::assert_slicing(&repaired);

        // Give the same job a deliberately weak bound. One sheet is
        // impossible, so both the strict and relaxed attempts must fail.
        let weak = (1, guide.1);
        assert!(refine(&problem, &opts, &repaired, &weak, &mut work).is_none());
        assert!(work.iterations >= 2 * 350 + 2 * 300);
        assert!(work.explored_states <= 4 * MAX_RR_PROBES_GUILL);
    }

    #[test]
    fn repair_after_interruption_accounts_for_every_rectangle_and_kerf() {
        let problem = TwoDProblem {
            sheets: vec![],
            demands: [(10, 6), (7, 14), (8, 3), (4, 5), (13, 8), (9, 6)]
                .into_iter()
                .enumerate()
                .map(|(i, (width, height))| RectDemand2D {
                    name: i.to_string(),
                    width,
                    height,
                    quantity: 2,
                    can_rotate: i % 2 == 1,
                })
                .collect(),
        };
        let (shapes, min_w, min_h) = fitting_shapes(&problem, 2, 20, 15).expect("each part fits");
        let order = [0, 1, 2, 3, 4, 5, 5, 4, 3, 2, 1, 0];
        let mut st =
            RrScratch { out: vec![], left: vec![], rng: SmallRng::seed_from_u64(19), budget: 0 };
        let (mut trees, mut sheets) = (vec![], vec![]);
        for guillotine in [false, true] {
            let cfg = Rr2DConfig {
                cap_w: 20,
                cap_h: 15,
                kerf: 2,
                min_w,
                min_h,
                shapes: &shapes,
                lower: 1,
                guillotine,
                probe_budget: 10000,
            };
            for rule in 0..4 {
                for blink in [false, true] {
                    let mv = RrMove { k: 2, rule, blink };
                    for (budget, limit) in
                        [(0, u128::MAX), (2, u128::MAX), (10000, 0), (10000, u128::MAX)]
                    {
                        st.budget = budget;
                        let outcome = if guillotine {
                            recreate_k_guillotine(&mut trees, &cfg, &order, mv, limit, &mut st)
                        } else {
                            recreate_k_maxrects(&mut sheets, &cfg, &order, mv, limit, &mut st)
                        };
                        if budget < 10000 {
                            assert!(matches!(outcome, RebuildOutcome::BudgetExhausted));
                        } else if limit == 0 {
                            assert!(matches!(outcome, RebuildOutcome::Rejected));
                        } else {
                            let RebuildOutcome::Accepted(loss) = outcome else {
                                panic!("unbounded leftover allowance")
                            };
                            let mut copies = [0; 6];
                            assert_eq!(
                                loss,
                                st.left.iter().map(|&i| u128::from(shapes[i].area)).sum::<u128>()
                            );
                            for &i in &st.left {
                                copies[i] += 1;
                            }
                            for sheet in &st.out {
                                for (j, p) in sheet.iter().enumerate() {
                                    copies[p.row] += 1;
                                    let sh = &shapes[p.row];
                                    assert!(
                                        sh.orients[..sh.orient_count]
                                            .contains(&(p.w, p.h, p.rotated))
                                    );
                                    assert!(p.x + p.w <= 20 && p.y + p.h <= 15);
                                    assert!(sheet[..j].iter().all(|q| p.x + p.w <= q.x
                                        || q.x + q.w <= p.x
                                        || p.y + p.h <= q.y
                                        || q.y + q.h <= p.y));
                                }
                            }
                            assert_eq!(copies, [2; 6]);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn dense_sheet_repairs_validate_every_returned_placement() {
        use crate::two_d::bounds::best_dff_guide;
        let mut rng = SmallRng::seed_from_u64(0x5348_4545_5453);
        let mut improved = 0;
        for seed in 0..12 {
            let kerf = (seed % 3) as u32;
            let problem = TwoDProblem {
                sheets: vec![Sheet2D {
                    name: "stock".into(),
                    width: 72,
                    height: 60,
                    kerf,
                    edge_kerf_relief: false,
                    cost: 1.,
                    quantity: None,
                }],
                demands: (0..12)
                    .map(|i| RectDemand2D {
                        name: i.to_string(),
                        quantity: 2,
                        can_rotate: i % 3 != 0,
                        width: 5 + rng.next_u32() % 19,
                        height: 6 + rng.next_u32() % 21,
                    })
                    .collect(),
            };
            let opts =
                TwoDOptions { seed: Some(seed), guillotine_required: true, ..Default::default() };
            let inc = solve_guillotine(&problem, &opts).expect("complete baseline");
            let guide = best_dff_guide(&problem, None).expect("single stock");
            let mut work = inc.metrics.clone();
            let free = TwoDOptions { guillotine_required: false, ..opts };
            let trial = refine(&problem, &opts, &inc, &guide, &mut work);
            let challenge = challenger(&problem, &free, Some(&inc), &guide);
            for result in [trial, challenge].into_iter().flatten() {
                assert!(result.sheet_count < inc.sheet_count && result.unplaced.is_empty());
                validate_solution(&problem, &result).expect("valid layout");
                if result.guillotine {
                    crate::two_d::geometry::assert_slicing(&result);
                }
                improved += 1;
            }
        }
        assert!(improved > 0);
    }

    #[test]
    fn challenger_respects_nonstandard_stock_and_quantity_boundaries() {
        let mut p = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "stock".into(),
                width: 30,
                height: 20,
                cost: 1.,
                kerf: 0,
                quantity: Some(1),
                edge_kerf_relief: false,
            }],
            demands: vec![RectDemand2D {
                name: "panel".into(),
                width: 20,
                height: 10,
                quantity: 3,
                can_rotate: true,
            }],
        };
        let opts = TwoDOptions::default();
        let guide = (1, vec![200]);
        let exact = challenger(&p, &opts, None, &guide).expect("rotate three panels");
        validate_solution(&p, &exact).expect("one-sheet fit");
        assert_eq!(exact.sheet_count, 1);
        assert!(challenger(&p, &opts, Some(&exact), &guide).is_none());
        for count in [1, MAX_PARTS + 1] {
            p.demands[0].quantity = count;
            assert!(fast_slicing_seed(&p, &opts).is_none());
            assert!(challenger(&p, &opts, None, &guide).is_none());
        }
        p.demands[0].quantity = 4;
        assert!(challenger(&p, &opts, None, &(2, vec![200])).is_none());
        p.sheets[0].quantity = Some(3);
        p.demands[0].width = 10;
        p.demands[0].height = 30;
        let two_sheets = (2, vec![300]);
        for plan in [fast_slicing_seed(&p, &opts), challenger(&p, &opts, None, &two_sheets)] {
            let plan = plan.expect("two rotated panels per sheet");
            validate_solution(&p, &plan).expect("complete layout");
            assert_eq!(plan.sheet_count, 2);
            assert!(plan.layouts.iter().flat_map(|l| &l.placements).all(|part| part.rotated));
        }
        p.demands[0].can_rotate = false;
        assert!(fast_slicing_seed(&p, &opts).is_none());
        assert!(challenger(&p, &opts, None, &two_sheets).is_none());
        p.demands[0].can_rotate = true;
        p.sheets[0].edge_kerf_relief = true;
        assert!(fast_slicing_seed(&p, &opts).is_none());
        assert!(challenger(&p, &opts, None, &guide).is_none());
        p.sheets.push(p.sheets[0].clone());
        assert!(fast_slicing_seed(&p, &opts).is_none());
        assert!(challenger(&p, &opts, None, &guide).is_none());
    }

    #[test]
    fn refinement_repacks_kerfed_copies_without_losing_a_part() {
        // Start from two identical sheets, each half full. The 3x3
        // squares fit five across and two down with a one-unit saw gap.
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "stock".into(),
                width: 19,
                height: 7,
                cost: 1.0,
                quantity: Some(2),
                kerf: 1,
                edge_kerf_relief: false,
            }],
            demands: vec![RectDemand2D {
                name: "tile".into(),
                width: 3,
                height: 3,
                quantity: 10,
                can_rotate: true,
            }],
        };
        let row: Vec<_> = (0..5)
            .map(|i| Placement2D {
                name: "tile".into(),
                x: i * 4,
                y: 0,
                width: 3,
                height: 3,
                rotated: false,
            })
            .collect();
        let mut work = SolverMetrics2D { iterations: 0, explored_states: 0, notes: Vec::new() };
        let incumbent = TwoDSolution::from_layouts(
            "seed",
            true,
            &problem.sheets,
            vec![(0, row.clone()), (0, row)],
            Vec::new(),
            work.clone(),
            0,
        )
        .expect("seed");
        let options =
            TwoDOptions { guillotine_required: true, seed: Some(u64::MAX), ..Default::default() };
        let result = refine(
            &problem,
            &options,
            &incumbent,
            &best_dff_guide(&problem, None).expect("single stock"),
            &mut work,
        )
        .expect("single sheet");
        assert_eq!(result.sheet_count, 1);
        assert!(result.unplaced.is_empty() && result.guillotine);
        assert!(work.iterations > 0 && work.explored_states > 0);
        validate_solution(&problem, &result).expect("valid");
        crate::two_d::geometry::assert_slicing(&result);
    }

    #[test]
    fn incremental_room_update_matches_full_top_down_propagation() {
        let mut rng = SmallRng::seed_from_u64(0x534C_4143_4B32);
        for _ in 0..400 {
            let cap_w = 40 + (rng.next_u32() % 120);
            let cap_h = 40 + (rng.next_u32() % 120);
            let min_w = 3 + (rng.next_u32() % 6);
            let min_h = 3 + (rng.next_u32() % 6);
            let mut tree = SlicingTree2D::new(cap_w, cap_h, min_w, min_h);
            for step in 0..24usize {
                let pw = min_w + (rng.next_u32() % (cap_w / 3).max(1));
                let ph = min_h + (rng.next_u32() % (cap_h / 3).max(1));
                if tree.hot.is_empty() {
                    if pw <= cap_w && ph <= cap_h {
                        tree.insert(NO_NODE, 0, step, pw, ph, false);
                    }
                } else {
                    let mut cands = Vec::new();
                    for (vi, h) in tree.hot.iter().enumerate() {
                        if h.w + pw <= h.aw && ph <= h.ah {
                            cands.push((vi as u32, 0u8));
                        }
                        if pw <= h.aw && h.h + ph <= h.ah {
                            cands.push((vi as u32, 1u8));
                        }
                    }
                    if cands.is_empty() {
                        break;
                    }
                    let (vi, ax) = cands[(rng.next_u32() as usize) % cands.len()];
                    tree.insert(vi, ax, step, pw, ph, false);
                }
                // Verify incremental `(aw, ah)` matches full top-down propagation on EVERY node,
                // and verify `live` contains EVERY node with slack >= min_w/min_h.
                let mut ref_aw = vec![0u32; tree.hot.len()];
                let mut ref_ah = vec![0u32; tree.hot.len()];
                let mut st = vec![(tree.root, cap_w, cap_h)];
                while let Some((v, aw, ah)) = st.pop() {
                    ref_aw[v as usize] = aw;
                    ref_ah[v as usize] = ah;
                    let m = tree.meta[v as usize];
                    if m.axis == 0 {
                        st.push((m.right, aw - tree.hot[m.left as usize].w, ah));
                        st.push((m.left, aw - tree.hot[m.right as usize].w, ah));
                    } else if m.axis == 1 {
                        st.push((m.right, aw, ah - tree.hot[m.left as usize].h));
                        st.push((m.left, aw, ah - tree.hot[m.right as usize].h));
                    }
                }
                for (vi, h) in tree.hot.iter().enumerate() {
                    assert_eq!((h.aw, h.ah), (ref_aw[vi], ref_ah[vi]), "node {vi} room mismatch");
                    let should_be_live = tree.is_live(*h);
                    assert_eq!(tree.meta[vi].live_pos != NO_NODE, should_be_live);
                    if should_be_live {
                        assert_eq!(tree.live[tree.meta[vi].live_pos as usize], vi as u32);
                    }
                }
            }
        }
    }

    #[test]
    fn interlocking_kerf_contour_recovers_single_sheet() {
        let problem = TwoDProblem {
            sheets: vec![Sheet2D {
                name: "ply".into(),
                width: 11,
                height: 11,
                cost: 1.0,
                quantity: None,
                kerf: 1,
                edge_kerf_relief: false,
            }],
            // Padded dimensions: 12x12 sheet with four 7x5 bars + one 2x2 center.
            // Any guillotine cut fits at most three 7x5 bars (needs 2 sheets), while
            // the interlocking pinwheel fills 12x12 with zero waste in 1 sheet.
            demands: vec![
                RectDemand2D {
                    name: "bar".into(),
                    width: 6,
                    height: 4,
                    quantity: 4,
                    can_rotate: true,
                },
                RectDemand2D {
                    name: "core".into(),
                    width: 1,
                    height: 1,
                    quantity: 1,
                    can_rotate: false,
                },
            ],
        };
        let opts = TwoDOptions { guillotine_required: false, seed: Some(1), ..Default::default() };
        let inc = solve_guillotine(&problem, &TwoDOptions { guillotine_required: true, ..opts })
            .expect("guillotine baseline cannot pack pinwheel in 1 sheet");
        assert_eq!(inc.sheet_count, 2);
        let better = challenger(
            &problem,
            &opts,
            Some(&inc),
            &best_dff_guide(&problem, None).expect("single stock"),
        )
        .expect("1-sheet pinwheel");
        assert_eq!(better.sheet_count, 1);
        assert!(validate_solution(&problem, &better).is_ok());
    }

    #[test]
    fn slicing_tree_room_propagation_handles_deep_chain_without_overflow() {
        let mut tree = SlicingTree2D::new(1000, 1000, 1, 1);
        for i in 0..300 {
            let target = if i == 0 { NO_NODE } else { (tree.hot.len() - 1) as u32 };
            tree.insert(target, (i % 2) as u8, i, 1, 1, false);
        }
        let mut out = Vec::new();
        tree.emit(&mut out);
        assert_eq!(out.len(), 300);
        for (i, a) in out.iter().enumerate() {
            assert!(a.x + a.w <= 1000 && a.y + a.h <= 1000);
            for b in &out[..i] {
                assert!(
                    a.x + a.w <= b.x || b.x + b.w <= a.x || a.y + a.h <= b.y || b.y + b.h <= a.y
                );
            }
        }
    }

    #[test]
    fn exact_gap_requires_an_integral_number_of_grid_steps() {
        let shape = Shape {
            orients: [(20, 30, false); 2],
            orient_count: 1,
            area: 600,
            sqrt_area: 24,
            dff_blend: 0,
            sqrt_dff: 0,
            width: 20,
            height: 30,
            max_side: 30,
        };
        let [x, y] = axis_sums(&[shape], &[4], 105, 125, 20, 30);
        for gap in 0..=130 {
            assert_eq!(x.fits(gap), gap <= 80 && gap % 20 == 0);
            assert_eq!(y.fits(gap), gap <= 120 && gap % 30 == 0);
        }
        for cap in [127, 128, 129] {
            let mut sums = AxisSums::new(cap, 1);
            sums.add(1, cap as usize);
            for gap in 0..=129 {
                assert_eq!(sums.fits(gap), gap == 0 || (cap == 127 && gap <= 127));
            }
        }
    }

    fn panel_job(width: u32, height: u32, quantity: usize) -> TwoDProblem {
        TwoDProblem {
            sheets: vec![Sheet2D {
                name: "board".into(),
                width: 10,
                height: 8,
                cost: 1.0,
                kerf: 0,
                quantity: None,
                edge_kerf_relief: false,
            }],
            demands: vec![RectDemand2D {
                name: "panel".into(),
                width,
                height,
                quantity,
                can_rotate: true,
            }],
        }
    }

    #[test]
    fn rotated_seed_rows_respect_repeated_labels_and_inventory() {
        let mut problem = panel_job(4, 10, 1);
        problem.demands.push(problem.demands[0].clone());
        let opts = TwoDOptions::default();
        let mut seed = fast_slicing_seed(&problem, &opts).expect("two rotated parts");
        assert_eq!(extract_sheet_rows(&problem, &seed), Some(vec![vec![0, 1]]));
        problem.demands[0].can_rotate = false;
        assert!(extract_sheet_rows(&problem, &seed).is_none());
        problem.demands[0].can_rotate = true;
        seed.layouts[0].placements.pop().expect("second part");
        assert!(extract_sheet_rows(&problem, &seed).is_none());
        seed.unplaced.push(problem.demands[0].clone());
        assert!(extract_sheet_rows(&problem, &seed).is_none());
        let better =
            challenger(&problem, &opts, Some(&seed), &(1, vec![])).expect("complete repair");
        assert!(better.unplaced.is_empty());
        assert_eq!(extract_sheet_rows(&problem, &better), Some(vec![vec![0, 1]]));
    }

    #[test]
    fn niche_skyline_distinguishes_short_material_from_short_probe_budget() {
        let problem = panel_job(10, 8, 2);
        let (shapes, gx, gy) = fitting_shapes(&problem, 0, 10, 8).expect("full board");
        let ctx = NicheCtx { shapes: &shapes, cap_w: 10, cap_h: 8, gx, gy };
        let mut budget = 1;
        let (bins, stranded) =
            pack_niche_skyline(&ctx, &[2], 1, &[0], 0, false, &mut budget).expect("material bound");
        assert!(bins.is_none() && stranded.is_empty());
        assert_eq!(budget, 1);
        assert!(pack_niche_skyline(&ctx, &[2], 2, &[0], 0, false, &mut budget).is_none());
        assert_eq!(budget, 0);
    }

    #[test]
    fn refinement_filters_jobs_outside_its_scope_and_can_remove_multiple_sheets() {
        for (guillotine, copies, per_sheet, expected) in [
            (true, 10, 10, None),
            (true, 129, 50, None),
            (false, 20, 8, None),
            (true, 20, 8, Some(1)),
        ] {
            let p = panel_job(1, 1, copies);
            let (shapes, min_w, min_h) = fitting_shapes(&p, 0, 10, 8).expect("unit squares");
            let cfg = Rr2DConfig {
                cap_w: 10,
                cap_h: 8,
                kerf: 0,
                min_w,
                min_h,
                shapes: &shapes,
                lower: 1,
                guillotine,
                probe_budget: 10000,
            };
            let rows: Vec<_> =
                vec![0; copies].chunks(per_sheet).map(|sheet| sheet.to_vec()).collect();
            let seed = materialize_placements(
                &p,
                0,
                rows.iter()
                    .map(|rows| {
                        (0..rows.len() as u32)
                            .map(|i| Placed {
                                row: 0,
                                x: i % 10,
                                y: i / 10,
                                w: 1,
                                h: 1,
                                rotated: false,
                            })
                            .collect()
                    })
                    .collect(),
            );
            let (result, iterations, probes) = refinement::repair(&p, 7, &cfg, &seed, &rows);
            assert_eq!(result.as_ref().map(Vec::len), expected);
            if let Some(layouts) = result {
                assert_eq!(layouts[0].1.len(), copies);
                assert!(iterations > 0 && probes > 0);
            } else {
                assert_eq!((iterations, probes), (0, 0));
            }
        }
    }

    #[test]
    fn scratch_geometry_can_be_reused_after_clear_and_cut_exhaustion() {
        let mut tree = SlicingTree2D::new(10, 8, 2, 2);
        tree.insert(NO_NODE, 0, 0, 2, 2, false);
        tree.clear();
        let mut placed = Vec::new();
        tree.emit(&mut placed);
        assert!(placed.is_empty());
        let p = panel_job(2, 2, 2);
        let (shapes, min_w, min_h) = fitting_shapes(&p, 0, 10, 8).expect("squares");
        let sums = axis_sums(&shapes, &[2], 512, 512, 2, 2);
        assert!(sums.iter().all(|s| s.fits(0) && !s.fits(2)));
        let cfg = Rr2DConfig {
            cap_w: 10,
            cap_h: 8,
            min_w,
            min_h,
            kerf: 0,
            shapes: &shapes,
            lower: 1,
            guillotine: false,
            probe_budget: 1,
        };
        let mv = RrMove { k: 1, rule: 0, blink: false };
        let mut state =
            RrScratch { out: vec![], left: vec![], rng: SmallRng::seed_from_u64(0), budget: 1 };
        let mut sheets = vec![];
        assert!(matches!(
            recreate_k_maxrects(&mut sheets, &cfg, &[0], mv, 0, &mut state),
            RebuildOutcome::BudgetExhausted
        ));
        assert_eq!(state.budget, 0);
        state.budget = 8;
        assert!(matches!(
            recreate_k_maxrects(&mut sheets, &cfg, &[0, 0], mv, 0, &mut state),
            RebuildOutcome::Accepted(0)
        ));
        assert_eq!(state.out[0].len(), 2);
    }

    #[test]
    fn niche_search_preserves_complete_layout_when_the_bound_is_too_low() {
        let opts = TwoDOptions { guillotine_required: false, ..Default::default() };
        let mut p = panel_job(10, 8, 2);
        let result = challenger(&p, &opts, None, &(1, vec![])).expect("two full panels");
        validate_solution(&p, &result).expect("complete");
        assert_eq!(result.sheet_count, 2);
        let mut malformed = result.clone();
        malformed.layouts[0].placements[0].name = "other".into();
        let slicing = TwoDOptions { guillotine_required: true, ..Default::default() };
        assert!(challenger(&p, &slicing, Some(&malformed), &(1, vec![])).is_none());
        assert!(challenger(&p, &slicing, None, &(1, vec![])).is_none());
        p.demands[0].width = 11;
        assert!(fitting_shapes(&p, 0, 10, 8).is_none());
        p = panel_job(1, 1, 65);
        let tiled = challenger(&p, &opts, None, &(1, vec![])).expect("beyond contour limit");
        validate_solution(&p, &tiled).expect("skyline coverage");
        p.demands =
            vec![RectDemand2D { quantity: 1, ..p.demands[0].clone() }; MAX_NICHE_DEMANDS + 1];
        assert!(challenger(&p, &opts, None, &(6, vec![])).is_none());
    }

    #[test]
    fn repair_does_not_charge_a_sheet_outside_current_inventory() {
        let mut p = panel_job(5, 8, 4);
        p.demands[0].can_rotate = false;
        p.sheets[0].quantity = Some(1);
        let seed = TwoDSolution::from_layouts(
            "split",
            true,
            &p.sheets,
            vec![
                (
                    0,
                    vec![Placement2D {
                        name: "panel".into(),
                        width: 5,
                        height: 8,
                        x: 0,
                        y: 0,
                        rotated: false
                    }]
                );
                4
            ],
            vec![],
            SolverMetrics2D { iterations: 0, explored_states: 0, notes: vec![] },
            0,
        )
        .expect("initial allocation");
        let opts = TwoDOptions { guillotine_required: true, ..Default::default() };
        let guide = (1, vec![]);
        assert!(challenger(&p, &opts, Some(&seed), &guide).is_none());
        p.sheets[0].quantity = Some(2);
        let repaired = challenger(&p, &opts, Some(&seed), &guide).expect("two complete sheets");
        assert_eq!(repaired.sheet_count, 2);
        validate_solution(&p, &repaired).expect("valid inventory");
    }

    #[test]
    fn repair_commits_a_complete_last_move_but_never_an_interrupted_rebuild() {
        let attempt = RepairAttempt { seed: 4, half_runs: 2, margin: 0 };
        for (side, copies, probes, lower, expected) in [
            (1, 2, 256, 2, false),
            (1, 2, 255, 1, false),
            (1, 2, 256, 1, true),
            (20, 400, 256, 1, false),
        ] {
            let mut p = panel_job(1, 1, copies);
            p.sheets[0].width = side.max(2);
            p.sheets[0].height = side;
            let (shapes, min_w, min_h) = fitting_shapes(&p, 0, side.max(2), side).expect("unit");
            let cfg = Rr2DConfig {
                cap_w: side.max(2),
                cap_h: side,
                min_w,
                min_h,
                kerf: 0,
                shapes: &shapes,
                lower,
                guillotine: true,
                probe_budget: probes,
            };
            let rows = vec![vec![0; copies / 2]; 2];
            let parts = (0..copies as u32 / 2)
                .map(|i| Placed {
                    row: 0,
                    x: i % cfg.cap_w,
                    y: i / cfg.cap_w,
                    w: 1,
                    h: 1,
                    rotated: false,
                })
                .collect();
            let layout = materialize_placements(&p, 0, vec![parts; 2]);
            // Incomplete row provenance must not silently drop the unmatched sheet.
            let incomplete = vec![rows[0].clone()];
            assert_eq!(goal_driven_rr_2d(&p, attempt, &cfg, &layout, incomplete), (None, 0, 0));
            let (result, it, spent) = goal_driven_rr_2d(&p, attempt, &cfg, &layout, rows);
            assert_eq!(result.is_some(), expected);
            if let Some(bins) = result {
                assert_eq!(bins.len(), 1);
                assert_eq!(bins[0].1.len(), copies);
            }
            assert!(spent <= probes);
            assert_eq!(it, usize::from(probes >= 256 && lower == 1));
        }
    }

    #[test]
    fn repeated_maximal_spaces_have_one_representative_after_a_cut() {
        let mut sheet = SwarsMaxRects::new(1, 1);
        sheet.reset(8, 8);
        sheet.free.push(sheet.free[0]);
        sheet.cut(Rect { x: 5, y: 0, width: 3, height: 8 }, &mut 8).expect("budget");
        assert_eq!(sheet.free.len(), 1);
        assert_eq!(sheet.free[0].rect, Rect { x: 0, y: 0, width: 5, height: 8 });
        assert_eq!(sheet.max_area, 40);
    }
}
