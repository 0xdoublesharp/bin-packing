import Std

set_option warningAsError true

/-!
Safety of the residue loss test in `two_d/contour.rs`. Coordinates here are
the integral, padded and axis-normalized coordinates of a single search node.
The two projections are independent. A tile intersecting a free segment can
contribute one allowed extent along the segment. A tile missing the line contributes 0.

The mask operations use fixed-width bitvectors. The scan uses natural numbers
and a list stack with the same pop, charge and push rules as Rust. Theorems
concern this model of a node, assuming normalized dimensions and correct free
runs. They do not verify Rust code generation, the fixed stack's capacity,
the normalization itself or completeness of the bounded search.
-/

namespace Contour

abbrev Mask := BitVec 128

/-- A cyclic 128-bit projection tolerates aliasing. A zero-filled shift
keeps exact subset sums below 128 when the whole sheet fits in the mask. -/
inductive Mode where
  | cyclic
  | exact

def move (mode : Mode) (m : Mask) (n : Nat) : Mask :=
  match mode with
  | .cyclic => m.rotateLeft n
  | .exact => m <<< n

/-- Both branches read the original mask. -/
def step (mode : Mode) (m : Mask) (s : Nat × Nat) : Mask :=
  m ||| move mode m s.1 ||| move mode m s.2

def mask (mode : Mode) (sides : List (Nat × Nat)) : Mask :=
  sides.foldl (step mode) 1#128

def deficit (m : Mask) (target : Nat) : Nat :=
  (m.rotateLeft (127 - target % 128)).clz.toNat

private theorem shifted (m : Mask) (i k : Nat) :
    (m.rotateLeft k).getLsbD ((i + k) % 128) = m.getLsbD (i % 128) := by
  rw [BitVec.getLsbD_rotateLeft]
  split
  · congr 1
    omega
  · rw [decide_eq_true (Nat.mod_lt _ (by decide : 0 < 128)), Bool.true_and]
    congr 1
    omega

/-- A set bit rules out any larger leading-zero count. -/
private theorem clz_bound {m : Mask} {i : Nat} (bit : m.getLsbD i = true) :
    i + m.clz.toNat ≤ 127 := by
  apply Classical.byContradiction
  intro h
  have high : ∀ i, 128 - 1 < i → m.getLsbD i = false := by
    intro i hi
    simp [show 128 ≤ i by omega]
  have hz := BitVec.getLsbD_false_of_clzAuxRec high (i - (128 - m.clz.toNat))
  change m.getLsbD (128 - m.clz.toNat + (i - (128 - m.clz.toNat))) = false at hz
  rw [show 128 - m.clz.toNat + (i - (128 - m.clz.toNat)) = i by omega, bit] at hz
  contradiction

/-- A residue collision may decrease the bound. Even when the line or its
occupied part wraps many times, the bound cannot exceed the actual gap. -/
theorem deficit_le {m : Mask} {used target : Nat}
    (bit : m.getLsbD (used % 128) = true) (fits : used ≤ target) :
    deficit m target ≤ target - used := by
  have hb := shifted m used (127 - target % 128)
  rw [bit] at hb
  have h := clz_bound hb
  unfold deficit
  omega

def Allowed (s : Nat × Nat) (n : Nat) : Prop :=
  n = 0 ∨ n = s.1 ∨ n = s.2

private theorem move_bit {mode : Mode} {m : Mask} {i k : Nat}
    (limit : mode = .cyclic ∨ i + k < 128) :
    (move mode m k).getLsbD ((i + k) % 128) = m.getLsbD (i % 128) := by
  rcases limit with rfl | small
  · exact shifted m i k
  cases mode with
  | cyclic => exact shifted m i k
  | exact =>
    rw [move, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (show i < 128 by omega),
      BitVec.getLsbD_shiftLeft]
    simp [small]

private theorem step_keeps {mode : Mode} {m : Mask} {total n : Nat} {s : Nat × Nat}
    (bit : m.getLsbD (total % 128) = true) (ok : Allowed s n)
    (limit : mode = .cyclic ∨ total + n < 128) :
    (step mode m s).getLsbD ((total + n) % 128) = true := by
  simp only [step, BitVec.getLsbD_or, Bool.or_eq_true]
  rcases ok with rfl | rfl | rfl
  · exact Or.inl (Or.inl bit)
  · exact Or.inl (Or.inr ((move_bit limit).trans bit))
  · exact Or.inr ((move_bit limit).trans bit)

private theorem extend_mask (sides : α → Nat × Nat) (use : α → Nat) (xs : List α)
    (ok : ∀ x ∈ xs, Allowed (sides x) (use x)) {mode : Mode} {m : Mask} {start : Nat}
    (bit : m.getLsbD (start % 128) = true)
    (limit : mode = .cyclic ∨ start + (xs.map use).sum < 128) :
    ((xs.map sides).foldl (step mode) m).getLsbD ((start + (xs.map use).sum) % 128) = true := by
  induction xs generalizing m start with
  | nil => exact bit
  | cons x xs ih =>
    rw [List.map_cons, List.foldl_cons, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    rw [List.map_cons, List.sum_cons, ← Nat.add_assoc] at limit
    exact ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
      (step_keeps bit (ok x (List.mem_cons_self ..)) (limit.imp_right (by omega))) limit

/-- Every legal sum survives a cyclic update. For zero-filled shifts, a
sum below 128 survives because all intermediate sums are no larger. -/
theorem mask_covers (sides : α → Nat × Nat) (use : α → Nat) (xs : List α)
    (ok : ∀ x ∈ xs, Allowed (sides x) (use x)) {mode : Mode}
    (limit : mode = .cyclic ∨ (xs.map use).sum < 128) :
    (mask mode (xs.map sides)).getLsbD ((xs.map use).sum % 128) = true := by
  simpa only [mask, Nat.zero_add] using
    extend_mask sides use xs ok (m := 1#128) (start := 0) (by decide)
      (mode := mode) (by simpa only [Nat.zero_add] using limit)

/-! The 3D section sweep may have more than two choices per box.
Use the same old mask for every rotation, including when projecting
the footprint area instead of an edge. -/
def sectionStep (mode : Mode) (m : Mask) (sizes : List Nat) : Mask :=
  sizes.foldr (fun size acc => acc ||| move mode m size) m

private theorem section_bit {mode : Mode} {m : Mask} {total n : Nat} {sizes : List Nat}
    (bit : m.getLsbD (total % 128) = true) (ok : n = 0 ∨ n ∈ sizes)
    (limit : mode = .cyclic ∨ total + n < 128) :
    (sectionStep mode m sizes).getLsbD ((total + n) % 128) = true := by
  induction sizes with
  | nil =>
    have : n = 0 := by simpa using ok
    simpa [sectionStep, this] using bit
  | cons a sizes ih =>
    simp only [sectionStep, List.foldr_cons, BitVec.getLsbD_or, Bool.or_eq_true]
    rcases ok with h | h
    · exact Or.inl (ih (Or.inl h))
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr ((move_bit limit).trans bit)
      · exact Or.inl (ih (Or.inr h))

theorem section_projection (sizes : α → List Nat) (use : α → Nat) (rows : List α)
    (allowed : ∀ p ∈ rows, use p = 0 ∨ use p ∈ sizes p) {mode : Mode}
    (limit : mode = .cyclic ∨ (rows.map use).sum < 128) :
    ((rows.map sizes).foldl (sectionStep mode) 1#128).getLsbD ((rows.map use).sum % 128) = true := by
  suffices general : ∀ (xs : List α) (m : Mask) (start : Nat),
      (∀ p ∈ xs, use p = 0 ∨ use p ∈ sizes p) → m.getLsbD (start % 128) = true →
      (mode = .cyclic ∨ start + (xs.map use).sum < 128) →
      ((xs.map sizes).foldl (sectionStep mode) m).getLsbD ((start + (xs.map use).sum) % 128) = true by
    simpa only [Nat.zero_add] using general rows 1#128 0 allowed (by decide) (by simpa using limit)
  intro xs
  induction xs with
  | nil => exact fun _ _ _ bit _ => bit
  | cons p xs ih =>
    intro m start ok bit bound
    simp only [List.map_cons, List.sum_cons, List.foldl_cons, ← Nat.add_assoc] at bound ⊢
    exact ih _ _ (fun q h => ok q (List.mem_cons_of_mem _ h))
      (section_bit bit (ok p (List.mem_cons_self ..)) (bound.imp_right (by omega))) bound

/-- For a section of equal-length free rays, each with an attainable
occupied length, the minimum total unused volume scales with its area. -/
theorem section_waste {mask : Mask} {length : Nat} (rays : List Nat)
    (ok : ∀ n ∈ rays, n ≤ length ∧ mask.getLsbD (n % 128) = true) :
    rays.length * deficit mask length ≤ (rays.map (length - ·)).sum := by
  induction rays with
  | nil => simp
  | cons n rays ih =>
    obtain ⟨fit, bit⟩ := ok n (List.mem_cons_self ..)
    have one := deficit_le bit fit
    have tail := ih (fun m h => ok m (List.mem_cons_of_mem _ h))
    rw [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons]
    omega

/-- Half-open integer rectangle, used both for placed tiles and for bands
of consecutive equal-length free segments in a scan. -/
structure Rect where
  x : Nat
  y : Nat
  w : Nat
  h : Nat

def Rect.swap (p : Rect) : Rect := ⟨p.y, p.x, p.h, p.w⟩

def separated (p q : Rect) : Prop :=
  p.x + p.w ≤ q.x ∨ q.x + q.w ≤ p.x ∨ p.y + p.h ≤ q.y ∨ q.y + q.h ≤ p.y

def area (rs : List Rect) : Nat := (rs.map fun p => p.w * p.h).sum

/-- A horizontal free segment on row y. Transposition handles vertical ones. -/
structure Line where
  x : Nat
  y : Nat
  len : Nat

def lines (bands : List Rect) : List Line :=
  bands.flatMap fun b => (List.range' b.y b.h).map fun y => ⟨b.x, y, b.w⟩

/-- The segment contains the whole horizontal slice of this tile on its row. -/
def hits (l : Line) (p : Rect) : Bool :=
  decide (p.y ≤ l.y ∧ l.y < p.y + p.h ∧ l.x ≤ p.x ∧ p.x + p.w ≤ l.x + l.len)

/-- Each placed tile is paired with its own input length choices. Separate
x and y choices allow the two normalization factors to differ. -/
def Permitted (sides : List (Nat × Nat)) (tiles : List Rect) : Prop :=
  ∃ pairs : List (Rect × Nat × Nat), pairs.map Prod.fst = tiles ∧
    pairs.map Prod.snd = sides ∧ ∀ a ∈ pairs, Allowed a.2 a.1.w

/-- Every tile slice belongs to a free component on that line. -/
def Covered (ls : List Line) (tiles : List Rect) : Prop :=
  ∀ p ∈ tiles, ∀ y ∈ List.range' p.y p.h, ∃ l ∈ ls, l.y = y ∧ hits l p = true

def used (l : Line) (tiles : List Rect) : Nat :=
  (tiles.map (fun p => if hits l p then p.w else 0)).sum

private theorem used_bit {sides : List (Nat × Nat)} {tiles : List Rect} {mode : Mode}
    (ok : Permitted sides tiles) (l : Line) (limit : mode = .cyclic ∨ used l tiles < 128) :
    (mask mode sides).getLsbD (used l tiles % 128) = true := by
  obtain ⟨pairs, rfl, rfl, lengths⟩ := ok
  simp only [used, List.map_map] at limit ⊢
  apply mask_covers _ _ _ _ limit
  intro a ha
  simp only [Function.comp_apply]
  split
  · exact lengths a ha
  · exact Or.inl rfl

private def cells (ps : List Rect) : List Nat :=
  ps.flatMap fun p => List.range' p.x p.w

private theorem cells_distinct {ps : List Rect} (sep : ps.Pairwise separated)
    {l : Line} (slice : ∀ p ∈ ps, hits l p = true) : (cells ps).Nodup := by
  induction ps with
  | nil => simp [cells]
  | cons p ps ih =>
    obtain ⟨apart, tail⟩ := List.pairwise_cons.mp sep
    rw [cells, List.flatMap_cons, List.nodup_append]
    refine ⟨List.nodup_range', ih tail (fun q hq => slice q (List.mem_cons_of_mem _ hq)), ?_⟩
    intro x hx z hz
    obtain ⟨q, hq, hcell⟩ := List.mem_flatMap.mp hz
    have hp := slice p (List.mem_cons_self ..)
    have hq' := slice q (List.mem_cons_of_mem _ hq)
    have diff := apart q hq
    simp only [hits, decide_eq_true_eq, List.mem_range', Nat.one_mul, separated] at *
    omega

private theorem used_cells (l : Line) (tiles : List Rect) :
    used l tiles = (cells (tiles.filter (hits l))).length := by
  unfold cells used
  rw [List.length_flatMap]
  simp only [List.length_range']
  induction tiles with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : hits l p <;> simp [h, ih]

/-- Disjointness limits occupied length without assuming a geometric lower bound. -/
private theorem used_le {tiles : List Rect} (sep : tiles.Pairwise separated) (l : Line) :
    used l tiles ≤ l.len := by
  let ps := tiles.filter (hits l)
  have slice : ∀ p ∈ ps, hits l p = true := fun _ h => (List.mem_filter.mp h).2
  have unique := cells_distinct (sep.filter (hits l)) slice
  have sub : cells ps ⊆ List.range' l.x l.len := by
    intro x hx
    obtain ⟨p, hp, hcell⟩ := List.mem_flatMap.mp hx
    have hin := slice p hp
    simp only [hits, decide_eq_true_eq, List.mem_range', Nat.one_mul] at hin hcell ⊢
    exact ⟨x - l.x, by omega, by omega⟩
  have count := unique.length_le_of_subset sub
  rw [List.length_range'] at count
  rw [used_cells]
  exact count

/-- The per-segment test uses the selected dimensions of disjoint placed
tiles. Its mask, in contrast, is fixed by the unplaced input list. -/
theorem line_safe {sides : List (Nat × Nat)} {tiles : List Rect} {mode : Mode}
    (ok : Permitted sides tiles) (sep : tiles.Pairwise separated) (l : Line)
    (limit : mode = .cyclic ∨ l.len < 128) :
    deficit (mask mode sides) l.len + used l tiles ≤ l.len := by
  have fit := used_le sep l
  have hb := deficit_le (used_bit ok l (limit.imp_right (Nat.lt_of_le_of_lt fit))) fit
  omega

private theorem tile_charge {ls : List Line} {p : Rect}
    (covered : ∀ y ∈ List.range' p.y p.h, ∃ l ∈ ls, l.y = y ∧ hits l p = true) :
    p.w * p.h ≤ (ls.map fun l => if hits l p then p.w else 0).sum := by
  let active := ls.filter fun l => hits l p
  have sub : List.range' p.y p.h ⊆ active.map Line.y := by
    intro y hy
    obtain ⟨l, hl, rfl, hit⟩ := covered y hy
    exact List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, hit⟩, rfl⟩
  have count := (List.nodup_range' (s := p.y) (n := p.h)).length_le_of_subset sub
  rw [List.length_range', List.length_map] at count
  refine Nat.le_trans (Nat.mul_le_mul_left _ count) (Nat.le_of_eq ?_)
  unfold active
  clear count sub active covered
  induction ls with
  | nil => simp
  | cons l ls ih =>
    by_cases hit : hits l p
    · simp [hit, Nat.mul_add, ih, Nat.add_comm]
    · simp [hit, ih]

private theorem charge_cons (p : Rect) (ps : List Rect) (ls : List Line) :
    (ls.map fun l => used l (p :: ps)).sum =
    (ls.map fun l => if hits l p then p.w else 0).sum + (ls.map fun l => used l ps).sum := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    unfold used
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem area_le_charge {ls : List Line} {tiles : List Rect} (cover : Covered ls tiles) :
    area tiles ≤ (ls.map fun l => used l tiles).sum := by
  induction tiles with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    rw [charge_cons]
    exact Nat.add_le_add (tile_charge (cover p (List.mem_cons_self ..)))
      (ih (fun q hq => cover q (List.mem_cons_of_mem _ hq)))

private theorem total_bound {sides : List (Nat × Nat)} {tiles : List Rect} {mode : Mode}
    (ok : Permitted sides tiles) (sep : tiles.Pairwise separated) (ls : List Line)
    (limit : mode = .cyclic ∨ ∀ l ∈ ls, l.len < 128) :
    (ls.map (fun l => deficit (mask mode sides) l.len)).sum +
      (ls.map (fun l => used l tiles)).sum ≤ (ls.map Line.len).sum := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons]
    have := line_safe ok sep l (limit.imp_right (fun h => h l (List.mem_cons_self ..)))
    specialize ih (limit.imp_right (fun h t ht => h t (List.mem_cons_of_mem _ ht)))
    omega

/-- Each emitted band `(length, thickness)` represents `thickness` equal
terms in the unit scan. This identity applies to both stack-popped bands
and the original histogram runs. -/
theorem sum_by_band (f : Nat → Nat) (bands : List Rect) :
    ((lines bands).map (fun l => f l.len)).sum =
      (bands.map (fun b => b.h * f b.w)).sum := by
  induction bands with
  | nil => rfl
  | cons b bs ih =>
    unfold lines at *
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_map,
      List.map_cons, List.sum_cons]
    change ((List.range' b.y b.h).map (Function.const Nat (f b.w))).sum + _ = _
    rw [List.map_const, List.sum_replicate_nat, List.length_range']

def scan (m : Mask) (bands : List Rect) : Nat :=
  (bands.map fun b => b.h * deficit m b.w).sum

private def load (ps : List Rect) (bands : List Rect) : Nat :=
  ((lines bands).map fun l => used l ps).sum

private theorem load_bound {ps bs : List Rect} {sides : List (Nat × Nat)} {mode : Mode}
    (ok : Permitted sides ps) (sep : ps.Pairwise separated)
    (limit : mode = .cyclic ∨ ∀ b ∈ bs, b.w < 128) :
    scan (mask mode sides) bs + load ps bs ≤ area bs := by
  have h := total_bound (mode := mode) ok sep (lines bs) (limit.imp_right (by
    intro small l hl
    obtain ⟨b, hb, member⟩ := List.mem_flatMap.mp hl
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    exact small b hb))
  rw [sum_by_band (deficit (mask mode sides)), show ((lines bs).map Line.len).sum =
    area bs by simpa [area, Nat.mul_comm] using sum_by_band id bs] at h
  exact h

theorem scan_safe {sides : List (Nat × Nat)} {tiles bands : List Rect} {mode : Mode}
    (ok : Permitted sides tiles) (sep : tiles.Pairwise separated)
    (cover : Covered (lines bands) tiles)
    (limit : mode = .cyclic ∨ ∀ b ∈ bands, b.w < 128) :
    scan (mask mode sides) bands + area tiles ≤ area bands := by
  exact Nat.le_trans (Nat.add_le_add_left (area_le_charge cover) _) (load_bound ok sep limit)

/-- The splitter checks one rectangular child before assigning any of
its descendants. Repeating the largest reachable span on every row
is an upper bound on the area of every feasible assignment. -/
theorem child_capacity {sides : List (Nat × Nat)} {tiles : List Rect} {w h : Nat}
    (ok : Permitted sides tiles) (sep : tiles.Pairwise separated)
    (cover : Covered (lines [⟨0, 0, w, h⟩]) tiles) :
    area tiles ≤ (w - deficit (mask .cyclic sides) w) * h := by
  have bound := scan_safe (mode := .cyclic) ok sep cover (.inl rfl)
  simp only [scan, area, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero] at bound
  rw [Nat.sub_mul, Nat.mul_comm (deficit _ _)]
  unfold area
  omega

private theorem swapped_area (tiles : List Rect) : area (tiles.map Rect.swap) = area tiles := by
  simp [area, Function.comp_def, Rect.swap, Nat.mul_comm]

private theorem swapped_sep {tiles : List Rect} (sep : tiles.Pairwise separated) :
    (tiles.map Rect.swap).Pairwise separated := by
  apply List.pairwise_map.mpr
  exact sep.imp (fun {_ _} h => by simp only [separated, Rect.swap] at *; omega)

/-- The two axis scans estimate empty area in the same region. The larger
bound is safe even if they charge exactly the same empty cells. -/
def loss (mode : Mode) (widths heights : List (Nat × Nat)) (rows cols : List Rect) : Nat :=
  max (scan (mask mode widths) rows) (scan (mask mode heights) cols)

/-! ## Relating the emitted bands to the actual histogram

Measure y from the free region's base, so that each run extends from 0
to its headroom. Widths are consecutive and each x-coordinate is the sum
of preceding widths. In the horizontal scan the head of the list is the
top stack entry. `top [] = 0` represents the permanent sentinel. -/

structure Run where
  w : Nat
  h : Nat

private structure Entry where
  left : Nat
  height : Nat

private abbrev Stack := List Entry

private def top : Stack → Nat
  | [] => 0
  | q :: _ => q.height

private def Sorted (limit : Nat) : Stack → Prop
  | [] => True
  | q :: s => q.left ≤ limit ∧ top s < q.height ∧ Sorted q.left s

private theorem weaken {s : Stack} {u v : Nat} (h : Sorted u s) (uv : u ≤ v) :
    Sorted v s := by
  cases s with
  | nil => trivial
  | cons q s => exact ⟨Nat.le_trans h.1 uv, h.2⟩

/-- Pop all steps above the new height, charging the part above both
neighbors. If needed, push the new height at the last popped left edge. -/
private def adjust (x start height : Nat) : Stack → List Rect × Stack
  | [] => ([], if 0 < height then [⟨start, height⟩] else [])
  | q :: s =>
    if height < q.height then
      let result := adjust x q.left height s
      let cut := max height (top s)
      (⟨q.left, cut, x - q.left, q.height - cut⟩ :: result.1, result.2)
    else
      ([], if q.height < height then ⟨start, height⟩ :: q :: s else q :: s)

private def sweep (x : Nat) (s : Stack) : List Run → List Rect
  | [] => (adjust x x 0 s).1
  | r :: rs =>
    let result := adjust x x r.h s
    result.1 ++ sweep (x + r.w) result.2 rs

def horizontal (rs : List Run) : List Rect := sweep 0 [] rs

private def verticalFrom (x : Nat) : List Run → List Rect
  | [] => []
  | r :: rs => ⟨0, x, r.h, r.w⟩ :: verticalFrom (x + r.w) rs

def vertical (rs : List Run) : List Rect := verticalFrom 0 rs

def freeArea (rs : List Run) : Nat := (rs.map fun r => r.w * r.h).sum

private theorem adjusted {s : Stack} {start : Nat} (hs : Sorted start s) (x h : Nat) :
    Sorted start (adjust x start h s).2 ∧ top (adjust x start h s).2 = h := by
  induction s generalizing start with
  | nil =>
    simp only [adjust]
    split
    · simp [Sorted, top, *]
    · simp [Sorted, top, show h = 0 by omega]
  | cons q s ih =>
    obtain ⟨left, rise, old⟩ := hs
    simp only [adjust]
    split
    · obtain ⟨hs', hh⟩ := ih old
      exact ⟨weaken hs' left, hh⟩
    · split
      · exact ⟨⟨Nat.le_refl _, by assumption, left, rise, old⟩, rfl⟩
      · exact ⟨⟨left, rise, old⟩, show q.height = h by omega⟩

private def pending (x : Nat) : Stack → Nat
  | [] => 0
  | q :: s => (x - q.left) * (q.height - top s) + pending x s

private theorem advance {s : Stack} {x : Nat} (hs : Sorted x s) (w : Nat) :
    pending (x + w) s = pending x s + w * top s := by
  induction s with
  | nil => simp [pending, top]
  | cons q s ih =>
    obtain ⟨left, rise, old⟩ := hs
    have sum : w * (q.height - top s) + w * top s = w * q.height := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt rise)]
    rw [pending, pending, top, ih (weaken old left),
      show x + w - q.left = x - q.left + w by omega, Nat.add_mul]
    omega

/-- `(x-start) * (h-top s)` accounts for the portion carried into a pop
from a previous iteration. At the original call, `start = x`. -/
private theorem adjust_area {s : Stack} {start x : Nat}
    (hs : Sorted start s) (le : start ≤ x) (h : Nat) :
    area (adjust x start h s).1 + pending x (adjust x start h s).2 =
      pending x s + (x - start) * (h - top s) := by
  induction s generalizing start with
  | nil =>
    simp only [adjust]
    split
    · simp [area, pending, top]
    · simp [area, pending, top, show h = 0 by omega]
  | cons q s ih =>
    obtain ⟨left, rise, old⟩ := hs
    simp only [adjust]
    split
    · rename_i pop
      have charge : (x - q.left) * (q.height - max h (top s)) +
          (x - q.left) * (h - top s) = (x - q.left) * (q.height - top s) := by
        rw [← Nat.mul_add, show q.height - max h (top s) + (h - top s) =
          q.height - top s by omega]
      have previous := ih old (Nat.le_trans left le)
      change ((x - q.left) * (q.height - max h (top s)) + area (adjust x q.left h s).1) +
        pending x (adjust x q.left h s).2 =
        _ + (x - start) * (h - q.height)
      rw [Nat.add_assoc, previous, pending, Nat.sub_eq_zero_of_le (Nat.le_of_lt pop),
        Nat.mul_zero]
      omega
    · split
      · simp [area, pending, top, Nat.add_comm]
      · rename_i hle
        simp [area, top, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hle)]

private theorem sweep_area {s : Stack} {x : Nat} (hs : Sorted x s) (rs : List Run) :
    area (sweep x s rs) = pending x s + freeArea rs := by
  induction rs generalizing s x with
  | nil =>
    have empty : (adjust x x 0 s).2 = [] := by
      obtain ⟨next, height⟩ := adjusted hs x 0
      cases e : (adjust x x 0 s).2 with
      | nil => rfl
      | cons q rest =>
        rw [e] at next height
        have := next.2.1
        rw [top] at height
        omega
    have h := adjust_area hs (Nat.le_refl _) 0
    rw [empty] at h
    simpa [pending, freeArea, sweep] using h
  | cons r rs ih =>
    obtain ⟨next, height⟩ := adjusted hs x r.h
    have h := adjust_area hs (Nat.le_refl _) r.h
    simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at h
    rw [sweep]
    have append (a b : List Rect) : area (a ++ b) = area a + area b := by
      simp [area]
    rw [append, ih (weaken next (Nat.le_add_right x r.w)), advance next, height]
    change _ = _ + (r.w * r.h + freeArea rs)
    omega

theorem horizontal_area (rs : List Run) : area (horizontal rs) = freeArea rs := by
  simpa [horizontal, pending] using sweep_area (x := 0) (s := []) trivial rs

theorem vertical_area (rs : List Run) : area (vertical rs) = freeArea rs := by
  suffices h : ∀ x, area (verticalFrom x rs) = freeArea rs from h 0
  induction rs with
  | nil => exact fun _ => rfl
  | cons r rs ih =>
    intro x
    change r.h * r.w + area (verticalFrom (x + r.w) rs) = r.w * r.h + freeArea rs
    rw [ih, Nat.mul_comm]

/-- Before the scan reaches x, row y is still open with left endpoint at
most a. A taller enclosing step is sufficient to witness this fact. -/
private def Live (a y : Nat) : Stack → Prop
  | [] => False
  | q :: s => (q.left ≤ a ∧ y < q.height) ∨ Live a y s

private theorem live_top {s : Stack} {limit a y : Nat} (hs : Sorted limit s)
    (le : limit ≤ a) (high : y < top s) : Live a y s := by
  cases s with
  | nil => exact False.elim (Nat.not_lt_zero _ high)
  | cons q s => exact Or.inl ⟨Nat.le_trans hs.1 le, high⟩

private theorem live_height {s : Stack} {limit a y : Nat} (hs : Sorted limit s)
    (live : Live a y s) : y < top s := by
  induction s generalizing limit with
  | nil => contradiction
  | cons q s ih =>
    rcases live with h | h
    · exact h.2
    · exact Nat.lt_trans (ih hs.2.2 h) hs.2.1

private theorem keep_live {s : Stack} {start a y h : Nat} (hs : Sorted start s)
    (high : y < h) (prior : start ≤ a ∨ Live a y s) (x : Nat) :
    Live a y (adjust x start h s).2 := by
  induction s generalizing start with
  | nil =>
    simp only [adjust, ite_eq_left (Nat.zero_lt_of_lt high)]
    exact Or.inl ⟨prior.resolve_right (fun z => z), high⟩
  | cons q s ih =>
    obtain ⟨left, rise, old⟩ := hs
    simp only [adjust]
    split
    · apply ih old
      rcases prior with le | (hit | hit)
      · exact Or.inl (Nat.le_trans left le)
      · exact Or.inl hit.1
      · exact Or.inr hit
    · split
      · exact prior.imp_left (fun h => ⟨h, high⟩)
      · exact prior.elim (fun le => Or.inl ⟨Nat.le_trans left le, by omega⟩) id

private def Spans (a b y : Nat) (bands : List Rect) : Prop :=
  ∃ p ∈ bands, p.x ≤ a ∧ b ≤ p.x + p.w ∧ p.y ≤ y ∧ y < p.y + p.h

private theorem close_live {s : Stack} {start a b x y h : Nat} (hs : Sorted start s)
    (le : start ≤ x) (closed : h ≤ y) (endx : b ≤ x) (live : Live a y s) :
    Spans a b y (adjust x start h s).1 := by
  have high := live_height hs live
  induction s generalizing start with
  | nil => contradiction
  | cons q s ih =>
    obtain ⟨left, rise, old⟩ := hs
    rw [top] at high
    simp only [adjust, ite_eq_left (Nat.lt_of_le_of_lt closed high)]
    by_cases below : y < top s
    · have low : Live a y s := by
        rcases live with hit | hit
        · exact live_top old hit.1 below
        · exact hit
      obtain ⟨p, hp, hspan⟩ := ih old (Nat.le_trans left le) low below
      exact ⟨p, List.mem_cons_of_mem _ hp, hspan⟩
    · have hit := Or.resolve_right live (fun l => below (live_height old l))
      refine ⟨_, List.mem_cons_self .., hit.1, ?_, ?_, ?_⟩ <;> dsimp <;> omega

/-- All runs crossing [a,b) must reach above y. The final inequality
bounds the right edge. The argument x is the cumulative width so far. -/
def headroom (x a b y : Nat) : List Run → Prop
  | [] => b ≤ x
  | r :: rs => (x < b → a < x + r.w → y < r.h) ∧ headroom (x + r.w) a b y rs

private theorem sweep_spans {rs : List Run} {s : Stack} {x a b y : Nat}
    (hs : Sorted x s) (size : a < b) (fits : headroom x a b y rs)
    (prior : x ≤ a ∨ Live a y s) : Spans a b y (sweep x s rs) := by
  induction rs generalizing x s with
  | nil =>
    change b ≤ x at fits
    exact close_live hs (Nat.le_refl _) (Nat.zero_le _) fits
      (prior.resolve_left (by omega))
  | cons r rs ih =>
    obtain ⟨crossing, tail⟩ := fits
    obtain ⟨next, _⟩ := adjusted hs x r.h
    rw [sweep]
    by_cases lower : x + r.w ≤ a ∨ y < r.h
    · have keep : x + r.w ≤ a ∨ Live a y (adjust x x r.h s).2 :=
        lower.imp_right (fun high => keep_live hs high prior x)
      obtain ⟨p, hp, hspan⟩ := ih (weaken next (Nat.le_add_right x r.w)) tail keep
      exact ⟨p, List.mem_append_right _ hp, hspan⟩
    · have done : b ≤ x := by
        by_cases hx : x < b
        · exact False.elim (lower (Or.inr (crossing hx (by omega))))
        · omega
      obtain ⟨p, hp, hspan⟩ := close_live hs (Nat.le_refl _) (h := r.h) (by omega)
        done (prior.resolve_left (by omega))
      exact ⟨p, List.mem_append_left _ hp, hspan⟩

private theorem shorter {rs : List Run} {x a b y z : Nat}
    (h : headroom x a b y rs) (le : z ≤ y) : headroom x a b z rs := by
  induction rs generalizing x with
  | nil => exact h
  | cons r rs ih =>
    exact ⟨fun hx ha => Nat.lt_of_le_of_lt le (h.1 hx ha), ih h.2⟩

private theorem vertical_spans {rs : List Run} {x a b y t : Nat}
    (fits : headroom x a b y rs) (left : x ≤ t) (ha : a ≤ t) (hb : t < b) :
    Spans 0 (y + 1) t (verticalFrom x rs) := by
  induction rs generalizing x with
  | nil =>
    change b ≤ x at fits
    omega
  | cons r rs ih =>
    obtain ⟨height, tail⟩ := fits
    by_cases here : t < x + r.w
    · have high := height (by omega) (by omega)
      rw [verticalFrom]
      exact ⟨_, List.mem_cons_self .., Nat.le_refl _, by dsimp; omega, left, here⟩
    · obtain ⟨p, hp, span⟩ := ih tail (by omega)
      exact ⟨p, List.mem_cons_of_mem _ hp, span⟩

private theorem covered_by_spans {tiles bands : List Rect}
    (all : ∀ p ∈ tiles, ∀ y, p.y ≤ y → y < p.y + p.h → Spans p.x (p.x + p.w) y bands) :
    Covered (lines bands) tiles := by
  intro p hp y hy
  simp only [List.mem_range', Nat.one_mul] at hy
  have y₁ : p.y ≤ y := by omega
  have y₂ : y < p.y + p.h := by omega
  obtain ⟨b, hb, x₁, x₂, low, high⟩ := all p hp y y₁ y₂
  refine ⟨⟨b.x, y, b.w⟩, ?_, rfl, decide_eq_true ⟨y₁, y₂, x₁, x₂⟩⟩
  refine List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨y, ?_, rfl⟩⟩
  exact List.mem_range'.mpr ⟨y - b.y, by omega, by omega⟩

/-- Positive dimensions and containment in the free histogram. -/
def Fits (rs : List Run) (p : Rect) : Prop :=
  0 < p.w ∧ 0 < p.h ∧ headroom 0 p.x (p.x + p.w) (p.y + p.h - 1) rs

/-- Looking at the highest occupied row of one tile suffices: some
stack pop must span its full width and reach at least its height.
Matching either allowed orientation is necessary, but need not suffice. -/
theorem available_span {rs : List Run} {p : Rect} (fit : Fits rs p) :
    ∃ b ∈ horizontal rs, p.w ≤ b.w ∧ p.h ≤ b.y + b.h := by
  obtain ⟨w, h, head⟩ := fit
  obtain ⟨b, hb, l, r, _, high⟩ :=
    sweep_spans (s := []) trivial (by omega) head (Or.inl (Nat.zero_le _))
  exact ⟨b, hb, by omega, by omega⟩

theorem horizontal_cover {rs : List Run} {tiles : List Rect}
    (fit : ∀ p ∈ tiles, Fits rs p) : Covered (lines (horizontal rs)) tiles := by
  apply covered_by_spans
  intro p hp y _ high
  obtain ⟨w, _, above⟩ := fit p hp
  exact sweep_spans (s := []) trivial (by omega) (shorter above (by omega))
    (Or.inl (Nat.zero_le _))

theorem vertical_cover {rs : List Run} {tiles : List Rect}
    (fit : ∀ p ∈ tiles, Fits rs p) :
    Covered (lines (vertical rs)) (tiles.map Rect.swap) := by
  apply covered_by_spans
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  simp only [Rect.swap]
  intro t ha hb
  obtain ⟨_, h, above⟩ := fit p hp
  obtain ⟨b, mem, x₁, x₂, low, high⟩ := vertical_spans above (Nat.zero_le _) ha hb
  exact ⟨b, mem, by omega, by omega, low, high⟩

def totalWidth (rs : List Run) : Nat := (rs.map Run.w).sum

/-- This is sufficient for the no-wrap branch. Bounding the sheet bounds
the residual histogram at every node. -/
def small (rs : List Run) : Prop := totalWidth rs < 128 ∧ ∀ r ∈ rs, r.h < 128

private theorem pop_width {s : Stack} {x start h : Nat} {b : Rect}
    (mem : b ∈ (adjust x start h s).1) : b.w ≤ x := by
  induction s generalizing start with
  | nil => simp [adjust] at mem
  | cons q s ih =>
    simp only [adjust] at mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl | hit
      · exact Nat.sub_le _ _
      · exact ih hit
    · contradiction

private theorem sweep_width {s : Stack} {x : Nat} {rs : List Run} {b : Rect}
    (mem : b ∈ sweep x s rs) : b.w ≤ x + totalWidth rs := by
  induction rs generalizing s x with
  | nil => exact pop_width mem
  | cons r rs ih =>
    change b.w ≤ x + (r.w + totalWidth rs)
    rcases List.mem_append.mp mem with hit | hit
    · exact Nat.le_trans (pop_width hit) (Nat.le_add_right ..)
    · rw [← Nat.add_assoc]
      exact ih hit

theorem horizontal_small {rs : List Run} (h : small rs) :
    ∀ b ∈ horizontal rs, b.w < 128 := by
  intro b hb
  exact Nat.lt_of_le_of_lt (sweep_width hb) (by simpa using h.1)

theorem vertical_small {rs : List Run} (h : small rs) :
    ∀ b ∈ vertical rs, b.w < 128 := by
  have low := h.2
  clear h
  suffices hv : ∀ x, ∀ b ∈ verticalFrom x rs, b.w < 128 from hv 0
  induction rs with
  | nil => simp [verticalFrom]
  | cons r rs ih =>
    intro x b hb
    rcases List.mem_cons.mp hb with rfl | hit
    · exact low r (List.mem_cons_self ..)
    · exact ih (fun t ht => low t (List.mem_cons_of_mem _ ht)) _ b hit

/-- The production loss expression, with a flip of the y-axis so that
all unfilled vertical runs start at the same base. -/
def histogramLoss (mode : Mode) (widths heights : List (Nat × Nat)) (rs : List Run) : Nat :=
  loss mode widths heights (horizontal rs) (vertical rs)

/-- There are no hypotheses about emitted bands or scanline arithmetic.
Every disjoint completion inside the histogram, with allowed dimensions,
must leave at least the loss predicted by the stack and the masks. -/
theorem histogram_bound {rs : List Run} {tiles : List Rect} {mode : Mode}
    {widths heights : List (Nat × Nat)} (x : Permitted widths tiles)
    (y : Permitted heights (tiles.map Rect.swap)) (sep : tiles.Pairwise separated)
    (fit : ∀ p ∈ tiles, Fits rs p) (limit : mode = .cyclic ∨ small rs) :
    histogramLoss mode widths heights rs + area tiles ≤ freeArea rs := by
  have row := scan_safe x sep (horizontal_cover fit) (limit.imp_right horizontal_small)
  have col := scan_safe y (swapped_sep sep) (vertical_cover fit) (limit.imp_right vertical_small)
  rw [horizontal_area] at row
  rw [vertical_area, swapped_area] at col
  unfold histogramLoss loss
  omega

/-- A rejection by the strict loss check cannot discard any layout of
the remaining material inside these runs. Neither the visit cap nor
the corner rule is a rejection by this check. -/
theorem histogram_prune_sound {rs : List Run} {widths heights : List (Nat × Nat)}
    {slack : Nat} {mode : Mode} (limit : mode = .cyclic ∨ small rs)
    (excess : slack < histogramLoss mode widths heights rs) :
    ¬ ∃ tiles, Permitted widths tiles ∧ Permitted heights (tiles.map Rect.swap) ∧
      tiles.Pairwise separated ∧ (∀ p ∈ tiles, Fits rs p) ∧
      freeArea rs ≤ area tiles + slack := by
  rintro ⟨tiles, x, y, sep, fit, budget⟩
  have h := histogram_bound x y sep fit limit
  omega

/-! ## Comparing the two mask updates -/

/-- A fitted padded dimension remains a legal Rust shift count after
division by its axis divisor in the short-sheet branch. -/
theorem shift_lt_128 {size sheet divisor : Nat} (fit : size ≤ sheet)
    (short : sheet / divisor < 128) : size / divisor < 128 :=
  Nat.lt_of_le_of_lt (Nat.div_le_div_right fit) short

/-- The exact, uncompressed subset-sum relation, with one choice per input. -/
def Reaches (start : Nat) : List (Nat × Nat) → Nat → Prop
  | [], target => start = target
  | p :: ps, target => ∃ k, Allowed p k ∧ Reaches (start + k) ps target

private theorem start_le {ps : List (Nat × Nat)} {start target : Nat}
    (h : Reaches start ps target) : start ≤ target := by
  induction ps generalizing start with
  | nil => exact Nat.le_of_eq h
  | cons p ps ih =>
    obtain ⟨k, _, rest⟩ := h
    exact Nat.le_trans (Nat.le_add_right _ k) (ih rest)

private theorem prior_bit {m : Mask} {p : Nat × Nat} {t : Nat}
    (bit : (step .exact m p).getLsbD t = true) :
    ∃ base k, m.getLsbD base = true ∧ Allowed p k ∧ base + k = t := by
  simp only [step, move, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at bit
  rcases bit with (set | ⟨⟨_, le⟩, set⟩) | ⟨⟨_, le⟩, set⟩
  · exact ⟨t, 0, set, Or.inl rfl, rfl⟩
  · exact ⟨_, p.1, set, Or.inr (Or.inl rfl), by omega⟩
  · exact ⟨_, p.2, set, Or.inr (Or.inr rfl), by omega⟩

private theorem reachable_iff (ps : List (Nat × Nat)) (m : Mask) {t : Nat} (lt : t < 128) :
    (ps.foldl (step .exact) m).getLsbD t = true ↔
      ∃ start, m.getLsbD start = true ∧ Reaches start ps t := by
  induction ps generalizing m with
  | nil => simp [Reaches]
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨mid, bit, rest⟩
      obtain ⟨start, k, prev, ok, rfl⟩ := prior_bit bit
      exact ⟨start, prev, k, ok, rest⟩
    · rintro ⟨start, bit, k, ok, rest⟩
      have small := Nat.lt_of_le_of_lt (start_le rest) lt
      refine ⟨start + k, ?_, rest⟩
      rw [← Nat.mod_eq_of_lt small]
      apply step_keeps _ ok (Or.inr small)
      rwa [Nat.mod_eq_of_lt (show start < 128 by omega)]

theorem exact_bit (ps : List (Nat × Nat)) {t : Nat} (lt : t < 128) :
    (mask .exact ps).getLsbD t = true ↔ Reaches 0 ps t := by
  rw [mask, reachable_iff _ _ lt]
  simp [BitVec.getLsbD_one]

/-- For a short segment the shift-based deficit is exactly the distance
to the largest possible sum at or below the segment length. -/
theorem exact_gap (ps : List (Nat × Nat)) {t : Nat} (lt : t < 128) :
    let gap := deficit (mask .exact ps) t
    Reaches 0 ps (t - gap) ∧ gap ≤ t ∧
      ∀ n, Reaches 0 ps n → n ≤ t → n ≤ t - gap := by
  let m := mask .exact ps
  let gap := deficit m t
  have zero : m.getLsbD (0 % 128) = true := by
    have empty : Reaches 0 ps 0 := by
      induction ps with
      | nil => rfl
      | cons p ps ih => exact ⟨0, Or.inl rfl, ih⟩
    exact (exact_bit ps (by decide : 0 < 128)).mpr empty
  have small : gap ≤ t := deficit_le zero (Nat.zero_le t)
  refine ⟨?_, small, ?_⟩
  · have nz : m.rotateLeft (127 - t % 128) ≠ 0#128 := by
      intro hz
      have heq : gap = 128 := by
        unfold gap deficit
        rw [BitVec.clz_eq_iff_eq_zero.mpr hz]
        rfl
      omega
    have bit := BitVec.getLsbD_true_clz_of_ne_zero (by decide) nz
    have back := shifted m (t - gap) (127 - t % 128)
    rw [show (t - gap + (127 - t % 128)) % 128 = 127 - gap by omega,
      Nat.mod_eq_of_lt (show t - gap < 128 by omega)] at back
    exact (exact_bit ps (show t - gap < 128 by omega)).mp (back.symm.trans bit)
  · intro n h le
    have bit := (exact_bit ps (Nat.lt_of_le_of_lt le lt)).mpr h
    have hb : gap ≤ t - n := deficit_le
      (used := n) (by rwa [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le lt)]) le
    change n ≤ t - gap
    omega

/-! ## Aligning a contour run

The retry looks for a continuation that fills the open span beside a
proposed tile. Its mask contains only the remaining pieces. A packing
with gaps need not have such a continuation, so failure of this search
cannot establish infeasibility. -/

private theorem reaches_offset (ps : List (Nat × Nat)) (offset start target : Nat) :
    Reaches (offset + start) ps (offset + target) ↔ Reaches start ps target := by
  induction ps generalizing start with
  | nil => simp [Reaches]
  | cons p ps ih =>
    simp only [Reaches, Nat.add_assoc, ih]

/-- On a short axis the new filter exactly tests whether the remaining
widths can extend the chosen tile all the way to the end of the run. -/
theorem aligned_exact (ps : List (Nat × Nat)) {width chosen : Nat}
    (fits : chosen ≤ width) (short : width < 128) :
    deficit (mask .exact ps) (width - chosen) = 0 ↔ Reaches chosen ps width := by
  have offset := reaches_offset ps chosen 0 (width - chosen)
  rw [Nat.add_zero, Nat.add_sub_of_le fits] at offset
  rw [offset]
  obtain ⟨reach, _, best⟩ := exact_gap ps (by omega : width - chosen < 128)
  constructor
  · intro h
    simpa only [h, Nat.sub_zero] using reach
  · intro h
    have := best _ h (Nat.le_refl _)
    omega

/-- The cyclic mask may accept extra continuations on large sheets, but
an actual exact fill by the other pieces passes in either mask mode. -/
theorem aligned_fill {mode : Mode} {width chosen : Nat}
    (sides : α → Nat × Nat) (use : α → Nat) (rest : List α)
    (allowed : ∀ p ∈ rest, Allowed (sides p) (use p))
    (full : chosen + (rest.map use).sum = width)
    (limit : mode = .cyclic ∨ width < 128) :
    deficit (mask mode (rest.map sides)) (width - chosen) = 0 := by
  have bit := mask_covers sides use rest allowed (mode := mode) (limit.imp_right (by omega))
  rw [show width - chosen = (rest.map use).sum by omega]
  exact Nat.eq_zero_of_le_zero (by
    simpa only [Nat.sub_self] using deficit_le bit (Nat.le_refl _))

/-! ## Reserving space on either or both axes

A mixed-gap retry can cover more than the physical tile and discard the
extra strip. This is a construction choice, never a necessary condition
for packing. Each axis has its own projection of the remaining tiles. -/

/-- Both mask modes keep the reservation inside the span. For exact
projections, the residual span admits a subset of the remaining sides. -/
theorem reservation_span (ps : List (Nat × Nat)) (mode : Mode) {span side : Nat}
    (fits : side ≤ span) :
    let gap := deficit (mask mode ps) (span - side)
    side + gap ≤ span ∧
      (mode = .exact → span < 128 → Reaches (side + gap) ps span) := by
  have empty : (ps.map (fun _ => 0 : Nat × Nat → Nat)).sum = 0 := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [ih]
  have bit := mask_covers id (fun _ => 0) ps (fun _ _ => Or.inl rfl)
    (mode := mode) (Or.inr (by rw [empty]; decide))
  rw [List.map_id, empty] at bit
  have bound := deficit_le bit (Nat.zero_le (span - side))
  dsimp
  refine ⟨by omega, ?_⟩
  intro eq short
  subst mode
  obtain ⟨reach, small, _⟩ := exact_gap ps (by omega : span - side < 128)
  let gap := deficit (mask .exact ps) (span - side)
  have offset := reaches_offset ps (side + gap) 0 (span - side - gap)
  rw [Nat.add_zero, show side + gap + (span - side - gap) = span by unfold gap; omega] at offset
  exact offset.mpr reach

/-- Replacing the highest run by the columns under and beside the
reservation consumes exactly the physical area and one nonnegative
charge for the discarded area. The two gaps share a corner. -/
theorem reservation_budget {W H w h a b slack : Nat}
    (x : w ≤ a) (y : h ≤ b) (wide : a ≤ W) (high : b ≤ H)
    (affordable : a * b - w * h ≤ slack) :
    (a * (H - b) + (W - a) * H) + w * h + slack =
      W * H + (slack - (a * b - w * h)) := by
  have material := Nat.mul_le_mul x y
  have below := Nat.mul_le_mul_left a high
  have side := Nat.mul_le_mul_right H wide
  rw [Nat.mul_sub, Nat.sub_mul]
  omega

/-- Shrinking a list of disjoint, in-bounds reservations to the
corresponding original tiles keeps every physical rectangle valid. -/
theorem release_reservations (entries : List (Rect × Rect)) (W H : Nat)
    (cover : ∀ e ∈ entries, e.1.x = e.2.x ∧ e.1.y = e.2.y ∧
      e.1.w ≤ e.2.w ∧ e.1.h ≤ e.2.h)
    (fit : ∀ p ∈ entries.map Prod.snd, p.x + p.w ≤ W ∧ p.y + p.h ≤ H)
    (apart : (entries.map Prod.snd).Pairwise separated) :
    (∀ p ∈ entries.map Prod.fst, p.x + p.w ≤ W ∧ p.y + p.h ≤ H) ∧
      (entries.map Prod.fst).Pairwise separated := by
  constructor
  · intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    have := fit _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    have := cover e he
    omega
  · rw [List.pairwise_map] at apart ⊢
    refine apart.imp_of_mem ?_
    intro a b ha hb sep
    have left := cover a ha
    have right := cover b hb
    simp only [separated] at sep ⊢
    omega

/-- A through-cut may partition an enclosing rectangle into two blocks
of unequal extent on the other axis. Translating the second layout into
its assigned half keeps both layouts valid. The bounding box charges at
least the two child areas, even if the shared edge is only partial. -/
theorem join_blocks {a b c d x y W H : Nat} {left right : List Rect}
    (cut : (x = a ∧ y = 0 ∧ W = a + c ∧ H = max b d) ∨
      (x = 0 ∧ y = b ∧ W = max a c ∧ H = b + d))
    (l : ∀ p ∈ left, p.x + p.w ≤ a ∧ p.y + p.h ≤ b)
    (r : ∀ p ∈ right, p.x + p.w ≤ c ∧ p.y + p.h ≤ d)
    (ls : left.Pairwise separated) (rs : right.Pairwise separated) :
    let joined := left ++ right.map (fun p => {p with x := p.x + x, y := p.y + y})
    (∀ p ∈ joined, p.x + p.w ≤ W ∧ p.y + p.h ≤ H) ∧
      joined.Pairwise separated ∧ a * b + c * d ≤ W * H := by
  dsimp
  refine ⟨?_, List.pairwise_append.mpr ⟨ls, ?_, ?_⟩, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hl | hr
    · have := l p hl
      omega
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      have := r q hq
      dsimp
      omega
  · rw [List.pairwise_map]
    apply rs.imp
    intro p q hpq
    simp only [separated] at hpq ⊢
    omega
  · intro p hp q hq
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hq
    have := l p hp
    simp only [separated]
    omega
  · rcases cut with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
    · rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_max_left ..))
        (Nat.mul_le_mul_left _ (Nat.le_max_right ..))
    · rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_left ..))
        (Nat.mul_le_mul_right _ (Nat.le_max_right ..))

/-- Reserve one visit per remaining tile, then let the current branch
use one third of the spare visits. Exhausting that allowance leaves the
parent's remaining budget intact for alternate corners. -/
theorem sweep_share {used reserve limit : Nat} (fits : used + reserve ≤ limit) :
    let spare := limit - used - reserve
    let child := used + reserve + spare / 3
    used + reserve ≤ child ∧ child ≤ limit ∧ limit - child ≥ 2 * (spare / 3) := by
  dsimp
  omega

/-- A restart can share the spare visits among a positive number of
remaining choices. The last choice may use the entire residual budget;
while another choice remains, at least an equal share is left for it. -/
theorem branch_share {used reserve limit choices : Nat} (fits : used + reserve ≤ limit)
    (positive : 0 < choices) :
    let spare := limit - used - reserve
    let child := used + reserve + spare / choices
    used + reserve ≤ child ∧ child ≤ limit ∧
      (choices = 1 → child = limit) ∧ (2 ≤ choices → spare / choices ≤ limit - child) := by
  let spare := limit - used - reserve
  have bound := Nat.div_le_self spare choices
  have last : choices = 1 → spare / choices = spare := by
    intro one
    rw [one, Nat.div_one]
  have share : 2 ≤ choices → 2 * (spare / choices) ≤ spare := by
    intro two
    exact Nat.le_trans (Nat.mul_le_mul_right _ two) (Nat.mul_div_le spare choices)
  unfold spare at *
  dsimp
  omega

/-- A feasible layout for one equal share of every source row can be
reused on distinct copies of the same stock. Validity may include
rotations, clearance, slicing and any other per-container condition.
Count by source index (zero outside the order), never by label. -/
theorem replicate_layout {α : Type} (layout : α) (valid : α → Prop)
    (count : α → Nat → Nat) (demand : Nat → Nat) {copies stock : Nat}
    (available : copies ≤ stock) (fits : valid layout)
    (exact : ∀ i, demand i % copies = 0 ∧ count layout i = demand i / copies) :
    let layouts := List.replicate copies layout
    layouts.length = copies ∧ layouts.length ≤ stock ∧
      (∀ l ∈ layouts, valid l) ∧
      (∀ i, (layouts.map (fun l => count l i)).sum = demand i) := by
  dsimp
  rw [List.length_replicate]
  refine ⟨rfl, available, ?_, ?_⟩
  · intro l hl
    rwa [List.eq_of_mem_replicate hl]
  · intro i
    obtain ⟨divisible, share⟩ := exact i
    rw [List.map_replicate, List.sum_replicate_nat, share]
    simpa only [divisible, Nat.zero_add] using Nat.mod_add_div (demand i) copies

private def Included (a b : Mask) : Prop :=
  ∀ i, a.getLsbD i = true → b.getLsbD i = true

private theorem shift_included {a b : Mask} (sub : Included a b) (n : Nat) :
    Included (a <<< n) (b.rotateLeft n) := by
  intro i bit
  simp only [BitVec.getLsbD_shiftLeft, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at bit
  obtain ⟨⟨small, le⟩, set⟩ := bit
  rw [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt (show n < 128 by omega),
    ite_eq_right le, decide_eq_true small, Bool.true_and]
  exact sub _ set

private theorem step_included {a b : Mask} (sub : Included a b) (pair : Nat × Nat) :
    Included (step .exact a pair) (step .cyclic b pair) := by
  intro i bit
  simp only [step, move, BitVec.getLsbD_or, Bool.or_eq_true] at bit ⊢
  exact bit.imp (fun h => h.imp (sub i) (shift_included sub _ i)) (shift_included sub _ i)

private theorem mask_included (sides : List (Nat × Nat)) :
    Included (mask .exact sides) (mask .cyclic sides) := by
  suffices aux : ∀ a b, Included a b → Included (sides.foldl (step .exact) a)
      (sides.foldl (step .cyclic) b) from aux _ _ (fun _ bit => bit)
  induction sides with
  | nil => exact fun _ _ h => h
  | cons p ps ih => exact fun _ _ h => ih _ _ (step_included h p)

private theorem clz_antitone {a b : Mask} (sub : Included a b) :
    b.clz.toNat ≤ a.clz.toNat := by
  by_cases zero : a = 0#128
  · rw [BitVec.clz_eq_iff_eq_zero.mpr zero]
    exact BitVec.le_def.mp BitVec.clz_le
  · have bit := BitVec.getLsbD_true_clz_of_ne_zero (by decide) zero
    have := clz_bound (sub _ bit)
    omega

/-- Aliasing can fill holes in the mask, so the zero-filled projection
gives a bound at least as strong on every short free segment. -/
theorem cyclic_le_exact (sides : List (Nat × Nat)) (target : Nat) :
    deficit (mask .cyclic sides) target ≤ deficit (mask .exact sides) target := by
  apply clz_antitone
  intro i bit
  rw [BitVec.getLsbD_rotateLeft] at bit ⊢
  by_cases lt : i < (127 - target % 128) % 128
  · rw [ite_eq_left lt] at bit ⊢
    exact mask_included sides _ bit
  · rw [ite_eq_right lt, Bool.and_eq_true] at bit ⊢
    exact bit.imp_right (mask_included sides _)

private theorem scan_mono (sides : List (Nat × Nat)) (bands : List Rect) :
    scan (mask .cyclic sides) bands ≤ scan (mask .exact sides) bands := by
  induction bands with
  | nil => simp [scan]
  | cons b bs ih =>
    simp only [scan, List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add (Nat.mul_le_mul_left b.h (cyclic_le_exact sides b.w)) ih

/-- On small histograms, switching to shifts preserves every rejection
formerly obtained from cyclic masks. Both modes are sound there. -/
theorem exact_dominates (widths heights : List (Nat × Nat)) (rs : List Run) :
    histogramLoss .cyclic widths heights rs ≤ histogramLoss .exact widths heights rs := by
  have hx := scan_mono widths (horizontal rs)
  have hy := scan_mono heights (vertical rs)
  unfold histogramLoss loss
  omega

/-- A 90-unit segment can fit at most 74 from these choices. All three
together sum to 218, which aliases to 90 in a cyclic mask. -/
theorem aliasing_example :
    let sides := [(71, 0), (73, 0), (74, 0)]
    deficit (mask .cyclic sides) 90 = 0 ∧ deficit (mask .exact sides) 90 = 16 := by
  decide

/-! ## One placement per prepared input item -/

/-- Dimensions after padding and axis normalization. An unavailable
orientation is the zero pair. Both actual orientations have the same
normalized area, even if the axis divisors differ. -/
structure Item where
  first : Nat × Nat
  second : Nat × Nat
  material : Nat
  firstArea : first = (0, 0) ∨ first.1 * first.2 = material
  secondArea : second = (0, 0) ∨ second.1 * second.2 = material

def Item.widths (i : Item) : Nat × Nat := (i.first.1, i.second.1)
def Item.heights (i : Item) : Nat × Nat := (i.first.2, i.second.2)

def Oriented (i : Item) (p : Rect) : Prop :=
  (p.w, p.h) = i.first ∨ (p.w, p.h) = i.second

private theorem projected {α : Type} (pairs : List α) (sides : α → Nat × Nat)
    (tile : α → Rect) (ok : ∀ a ∈ pairs, Allowed (sides a) (tile a).w) :
    Permitted (pairs.map sides) (pairs.map tile) := by
  refine ⟨pairs.map (fun a => (tile a, sides a)), ?_, ?_, ?_⟩
  · simp [Function.comp_def]
  · simp [Function.comp_def]
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact ok p hp

private theorem material_eq {i : Item} {p : Rect} (turn : Oriented i p) (w : 0 < p.w) :
    p.w * p.h = i.material := by
  rcases turn with first | second
  · have := i.firstArea
    rw [← first] at this
    simp [Nat.ne_of_gt w] at this
    exact this
  · have := i.secondArea
    rw [← second] at this
    simp [Nat.ne_of_gt w] at this
    exact this

/-- Every completion assigning a single orientation to each item has
slack equal to free area minus the sum of the remaining item areas.
The computed masks, histogram and slack all depend only on the node,
so a rejection excludes *all* such assignments at once. -/
theorem prune_sound {rs : List Run} {items : List Item} {mode : Mode}
    (limit : mode = .cyclic ∨ small rs)
    (excess : freeArea rs - (items.map Item.material).sum <
      histogramLoss mode (items.map Item.widths) (items.map Item.heights) rs) :
    ¬ ∃ assignment : List (Item × Rect),
      assignment.map Prod.fst = items ∧
      (∀ a ∈ assignment, Oriented a.1 a.2 ∧ Fits rs a.2) ∧
      (assignment.map Prod.snd).Pairwise separated := by
  rintro ⟨pairs, rfl, placed, sep⟩
  apply histogram_prune_sound limit excess
  refine ⟨pairs.map Prod.snd, ?_, ?_, sep, ?_, ?_⟩
  · rw [List.map_map]
    apply projected
    intro a ha
    rcases (placed a ha).1 with first | second
    · exact Or.inr (Or.inl (congrArg Prod.fst first))
    · exact Or.inr (Or.inr (congrArg Prod.fst second))
  · rw [List.map_map, List.map_map]
    apply projected
    intro a ha
    rcases (placed a ha).1 with first | second
    · exact Or.inr (Or.inl (congrArg Prod.snd first))
    · exact Or.inr (Or.inr (congrArg Prod.snd second))
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact (placed a ha).2
  · have same : area (pairs.map Prod.snd) = ((pairs.map Prod.fst).map Item.material).sum := by
      rw [area, List.map_map, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun a ha =>
        material_eq (placed a ha).1 (placed a ha).2.1)
    rw [same]
    omega

/-! ## Splitting a run at a proposed corner placement

All projections below can still use the parent node's masks. The proposed
tile is in the list of placed rectangles, but its slices lie outside the
three regions being charged. Coordinates increase upward from the base. -/

private def ink (ps : List Rect) (x y : Nat) : Bool :=
  ps.any fun p => decide (p.x ≤ x ∧ x < p.x + p.w ∧ p.y ≤ y ∧ y < p.y + p.h)

private def occupied (l : Line) (ps : List Rect) : List Nat :=
  (List.range' l.x l.len).filter fun x => ink ps x l.y

/-- Whole slices counted by the vertical projection occupy distinct cells.
This inequality needs no assumption that every intersecting slice is whole. -/
private theorem used_le_occupied {ps : List Rect} (sep : ps.Pairwise separated) (l : Line) :
    used l ps ≤ (occupied l ps).length := by
  rw [used_cells]
  apply (cells_distinct (sep.filter (hits l)) (l := l)
    (fun _ h => (List.mem_filter.mp h).2)).length_le_of_subset
  intro x hx
  obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨member, hit⟩ := List.mem_filter.mp hp
  simp only [hits, decide_eq_true_eq] at hit
  simp only [List.mem_range', Nat.one_mul] at hx
  refine List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨x - l.x, by omega, by omega⟩,
    List.any_eq_true.mpr ⟨p, member, decide_eq_true ?_⟩⟩
  omega

/-- In an isolated row interval, all its occupied cells belong to whole
slices. This is the direction that would fail for a row open on one side. -/
private theorem occupied_le_used {ps : List Rect} {l : Line}
    (closed : ∀ p ∈ ps, p.y ≤ l.y → l.y < p.y + p.h →
      l.x < p.x + p.w → p.x < l.x + l.len → l.x ≤ p.x ∧ p.x + p.w ≤ l.x + l.len) :
    (occupied l ps).length ≤ used l ps := by
  rw [used_cells]
  have distinct : (occupied l ps).Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range'
  apply distinct.length_le_of_subset
  intro x hx
  obtain ⟨hx, color⟩ := List.mem_filter.mp hx
  obtain ⟨p, hp, color⟩ := List.any_eq_true.mp color
  simp only [decide_eq_true_eq] at color
  simp only [List.mem_range', Nat.one_mul] at hx
  have fit := closed p hp (by omega) (by omega) (by omega) (by omega)
  refine List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true ?_⟩,
    List.mem_range'.mpr ⟨x - p.x, by omega, by omega⟩⟩
  omega

private theorem map_sum_le {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem count_transpose (f : Nat → Nat → Bool) (xs ys : List Nat) :
    (xs.map fun x => (ys.filter (f x)).length).sum =
      (ys.map fun y => (xs.filter fun x => f x y).length).sum := by
  induction xs with
  | nil =>
    change 0 = (ys.map (Function.const Nat 0)).sum
    rw [List.map_const, List.sum_replicate_nat, Nat.mul_zero]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      cases h : f x y <;> simp [h] at ih ⊢ <;> omega

/-- Charge an isolated top stripe in the horizontal direction. Below it,
allow every cell to be occupied. Transposing cell counts prevents double
counting where the two projections cross. -/
private theorem right_stripe {ps : List Rect} {a width H q : Nat}
    (sep : ps.Pairwise separated) (thick : q ≤ H)
    (closed : ∀ p ∈ ps, H - q < p.y + p.h → p.y < H →
      a < p.x + p.w → p.x < a + width → a ≤ p.x ∧ p.x + p.w ≤ a + width) :
    load (ps.map Rect.swap) [⟨0, a, H, width⟩] ≤
      (H - q) * width + load ps [⟨a, H - q, width, q⟩] := by
  let xs := List.range' a width
  let ys := List.range' 0 H
  simp only [load, lines, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map,
    Function.comp_def]
  apply Nat.le_trans (m := (xs.map fun x => (ys.filter (ink ps x)).length).sum)
  · apply map_sum_le
    intro x _
    have h := used_le_occupied (swapped_sep sep) ⟨0, x, H⟩
    have flip : (fun y => ink (ps.map Rect.swap) y x) = ink ps x := by
      funext y
      simp only [ink, List.any_map, Rect.swap, Function.comp_def, and_assoc,
        and_comm, and_left_comm]
    simp only [occupied, flip] at h
    exact h
  rw [count_transpose]
  have cut : ys = List.range' 0 (H - q) ++ List.range' (H - q) q := by
    simpa [ys, Nat.sub_add_cancel thick] using
      (List.range'_append_1 (s := 0) (m := H - q) (n := q)).symm
  rw [cut, List.map_append, List.sum_append]
  apply Nat.add_le_add
  · apply Nat.le_trans (m := ((List.range' 0 (H - q)).map (Function.const Nat width)).sum)
    · apply map_sum_le
      intro y _
      simpa [xs] using List.length_filter_le (fun x => ink ps x y) xs
    · simp
  · apply map_sum_le
    intro y hy
    simp only [List.mem_range', Nat.one_mul] at hy
    apply occupied_le_used (l := ⟨a, y, width⟩)
    intro p hp h₁ h₂
    exact closed p hp (by dsimp at h₂; omega) (by dsimp at h₁; omega)

private theorem load_cons (ps : List Rect) (b : Rect) (bs : List Rect) :
    load ps (b :: bs) = load ps [b] + load ps bs := by
  simp [load, lines]

private theorem load_rest {ps before after bands : List Rect} {p : Rect}
    (split : ps = before ++ p :: after)
    (cover : Covered (lines bands) ((before ++ after).map Rect.swap)) :
    area (before ++ after) ≤ load (ps.map Rect.swap) bands := by
  rw [← swapped_area (before ++ after)]
  apply Nat.le_trans (area_le_charge cover)
  unfold load
  apply map_sum_le
  intro l _
  simp [used, split]

/-- After placing the proposed tile, the free columns split into those
under it, the full-height columns to its right, and the unchanged columns.
As in `vertical`, these rectangles are transposed. -/
def splitColumns (x W H w h : Nat) (other : List Rect) : List Rect :=
  ⟨0, x, H - h, w⟩ :: ⟨0, x + w, H, W - w⟩ :: other

/-- A tile at the left end of a highest run shields the left side of the
top stripe by itself. The right neighbor (or the sheet boundary at R = 0)
is the only external wall needed. The two estimates for the right region
may charge the same cells, so only their maximum can be added to the
other columns' losses.

`split` locates the proposed tile within the original assignment. Hence
both masks may include that tile, in its original position and with both
permitted orientations. `wall` is the geometric condition that a rectangle
crossing the right boundary cannot rise above the next run. `cover` and
`budget` specify containment in the residual columns and the node's slack. -/
theorem split_bound {ps before after other : List Rect} {mode : Mode}
    {widths heights : List (Nat × Nat)} {x W H w h R slack : Nat}
    (split : ps = before ++ ⟨x, H - h, w, h⟩ :: after)
    (positive : 0 < w) (wide : w ≤ W) (high : h ≤ H) (neighbor : R ≤ H)
    (xs : Permitted widths ps) (ys : Permitted heights (ps.map Rect.swap))
    (sep : ps.Pairwise separated)
    (wall : ∀ p ∈ ps, p.x < x + W → x + W < p.x + p.w → p.y + p.h ≤ R)
    (cover : Covered (lines (splitColumns x W H w h other)) ((before ++ after).map Rect.swap))
    (budget : area (splitColumns x W H w h other) ≤ area (before ++ after) + slack)
    (limit : mode = .cyclic ∨ W < 128 ∧ H < 128 ∧ ∀ b ∈ other, b.w < 128) :
    let q := min h (H - R)
    let dx := deficit (mask mode widths)
    let dy := deficit (mask mode heights)
    scan (mask mode heights) other + w * dy (H - h) +
      max ((W - w) * dy H) (q * dx (W - w)) ≤ slack := by
  let q := min h (H - R)
  have thick : q ≤ H := by unfold q; omega
  have closed : ∀ p ∈ ps, H - q < p.y + p.h → p.y < H →
      x + w < p.x + p.w → p.x < x + w + (W - w) →
      x + w ≤ p.x ∧ p.x + p.w ≤ x + w + (W - w) := by
    intro p hp top low left right
    unfold q at top
    constructor
    · rw [split] at hp sep
      rcases List.mem_append.mp hp with first | tail
      · have apart := sep.rel_of_mem_append first (List.mem_cons_self ..)
        simp only [separated] at apart
        omega
      · rcases List.mem_cons.mp tail with rfl | last
        · dsimp at left
          omega
        · have apart := (List.pairwise_cons.mp (List.pairwise_append.mp sep).2.1).1 p last
          simp only [separated] at apart
          omega
    · by_cases over : x + W < p.x + p.w
      · have := wall p hp (by omega) over
        omega
      · omega
  have stripe := right_stripe sep thick closed
  have upper := load_bound (bs := [⟨x + w, H - q, W - w, q⟩]) xs sep
    (limit.imp_right (by
      rintro ⟨width, _⟩ b hb
      obtain rfl := List.mem_singleton.mp hb
      dsimp
      omega))
  have bound {bands : List Rect} (sm : mode = .cyclic ∨ ∀ b ∈ bands, b.w < 128) :=
    load_bound (bs := bands) ys (swapped_sep sep) sm
  have under := bound (bands := [⟨0, x, H - h, w⟩]) (limit.imp_right (by
    rintro ⟨_, height, _⟩ b hb
    obtain rfl := List.mem_singleton.mp hb
    dsimp
    omega))
  have side := bound (bands := [⟨0, x + w, H, W - w⟩]) (limit.imp_right (by
    rintro ⟨_, height, _⟩ b hb
    obtain rfl := List.mem_singleton.mp hb
    exact height))
  have outside := bound (bands := other) (limit.imp_right fun s => s.2.2)
  have counted := load_rest split cover
  rw [splitColumns, load_cons, load_cons _ _ other] at counted
  have partition : (H - q) * (W - w) + (W - w) * q = H * (W - w) := by
    rw [Nat.mul_comm (W - w) q, ← Nat.add_mul, Nat.sub_add_cancel thick]
  simp only [splitColumns, scan, area, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, q] at upper under side outside budget counted partition stripe ⊢
  omega

/-! ## Periodic coloring for repeated padded rectangles

An interval of length p contains each residue exactly once. In a sheet
starting at zero the first n % p residues occur one extra time. -/

private def occurrences (p n i : Nat) := n / p + if i < n % p then 1 else 0

private def intervalCount (p start len i : Nat) :=
  occurrences p (start + len) i - occurrences p start i

private theorem full_period {p : Nat} (hp : 0 < p) (start i : Nat) :
    intervalCount p start p i = 1 := by
  simp only [intervalCount, occurrences, Nat.add_div_right _ hp, Nat.add_mod_right]
  omega

private def residueArea (p : Nat) (r : Rect) (i j : Nat) :=
  intervalCount p r.x r.w i * intervalCount p r.y r.h j

private def filled (p : Nat) (tiles : List Rect) (i j : Nat) :=
  (tiles.map fun r => residueArea p r i j).sum

private theorem balanced {p : Nat} (hp : 0 < p) {tiles : List Rect}
    (span : ∀ r ∈ tiles, r.w = p ∨ r.h = p) (i j k l : Nat) :
    filled p tiles i j + filled p tiles k l = filled p tiles i l + filled p tiles k j := by
  induction tiles with
  | nil => rfl
  | cons r rs ih =>
    have single : residueArea p r i j + residueArea p r k l =
        residueArea p r i l + residueArea p r k j := by
      rcases span r (List.mem_cons_self ..) with h | h <;>
        simp [residueArea, h, full_period hp, Nat.add_comm]
    specialize ih (fun t ht => span t (List.mem_cons_of_mem _ ht))
    simp only [filled, List.map_cons, List.sum_cons] at ih ⊢
    omega

def holeCount (holes : Nat → Nat → Nat) (xs ys : List Nat) :=
  (xs.map fun i => (ys.map (holes i)).sum).sum

private theorem hole_count_ge {holes : Nat → Nat → Nat} {xs ys : List Nat}
    (h : ∀ i ∈ xs, ∀ j ∈ ys, 1 ≤ holes i j) :
    xs.length * ys.length ≤ holeCount holes xs ys := by
  have ones (zs : List Nat) (n : Nat) :
      (zs.map (Function.const Nat n)).sum = zs.length * n := by
    rw [List.map_const, List.sum_replicate_nat]
  rw [← ones xs ys.length]
  apply map_sum_le
  intro i hi
  change ys.length ≤ (ys.map (holes i)).sum
  rw [← Nat.mul_one ys.length, ← ones ys 1]
  exact map_sum_le (h i hi)

/-- Assume cell conservation within each residue pair and count the two
disjoint diagonal blocks of holes against the sheet's total waste. Either
each frequent-frequent pair has a hole, or each rare-rare pair does. -/
theorem periodic_waste {p W H waste : Nat} (hp : 0 < p) {tiles : List Rect}
    (span : ∀ r ∈ tiles, r.w = p ∨ r.h = p) (holes : Nat → Nat → Nat)
    (account : ∀ i < p, ∀ j < p, holes i j + filled p tiles i j =
      occurrences p W i * occurrences p H j)
    (budget : holeCount holes (List.range (W % p)) (List.range (H % p)) +
      holeCount holes (List.range' (W % p) (p - W % p)) (List.range' (H % p) (p - H % p))
      ≤ waste) :
    min (W % p * (H % p)) ((p - W % p) * (p - H % p)) ≤ waste := by
  apply Nat.le_trans _ budget
  by_cases h : ∀ i ∈ List.range (W % p), ∀ j ∈ List.range (H % p), 1 ≤ holes i j
  · have bound := hole_count_ge h
    rw [List.length_range, List.length_range] at bound
    omega
  · have rare : ∀ k ∈ List.range' (W % p) (p - W % p),
        ∀ l ∈ List.range' (H % p) (p - H % p), 1 ≤ holes k l := by
      intro k hk l hl
      apply Classical.byContradiction
      intro empty
      apply h
      intro i hi j hj
      simp only [List.mem_range, List.mem_range', Nat.one_mul] at hi hj hk hl
      have ii : i < p := Nat.lt_trans hi (Nat.mod_lt _ hp)
      have jj : j < p := Nat.lt_trans hj (Nat.mod_lt _ hp)
      have kk : k < p := by omega
      have ll : l < p := by omega
      have a := account i ii j jj
      have b := account k kk l ll
      have c := account i ii l ll
      have d := account k kk j jj
      simp only [occurrences, ite_eq_left hi, ite_eq_left hj, ite_eq_right (show ¬ k < W % p by omega),
        ite_eq_right (show ¬ l < H % p by omega), Nat.add_mul, Nat.mul_add, Nat.one_mul,
        Nat.mul_one, Nat.add_zero] at a b c d
      have := balanced hp span i j k l
      omega
    have bound := hole_count_ge rare
    rw [List.length_range', List.length_range'] at bound
    omega

/-! ## Three-dimensional periodic coloring

Select one frequent and one rare residue on each axis. The four triples
with an even number of rare residues have one more cell in the bin. A box
spanning a full period on any axis contributes equally to the two groups. -/

theorem octet_stock (a b c : Nat) :
    (a+1)*(b+1)*(c+1) + (a+1)*b*c + a*(b+1)*c + a*b*(c+1) =
    a*b*c + a*(b+1)*(c+1) + (a+1)*b*(c+1) + (a+1)*(b+1)*c + 1 := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem octet_balanced {a b c A B C : Nat} (span : a = A ∨ b = B ∨ c = C) :
    a*b*c + a*B*C + A*b*C + A*B*c = A*B*C + A*b*c + a*B*c + a*b*C := by
  rcases span with rfl | rfl | rfl <;> simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem block_charge {m size copies total : Nat} (holes : Nat)
    (small : m ≤ size) (count : size * copies = total) :
    m * (holes * copies) ≤ holes * total := by
  rw [← count, Nat.mul_left_comm m holes]
  exact Nat.mul_le_mul_left holes (Nat.mul_le_mul_right copies small)

/-- x, y, z count frequent residues and X, Y, Z count rare ones. Each
hole in a positive block is counted once per complementary triple. Assume
those weighted counts cover all octets and the blocks are disjoint. -/
theorem periodic_waste_3d {x y z X Y Z a b c d waste : Nat}
    (rare : 0 < X * Y * Z)
    (cover : x * y * z * (X * Y * Z) ≤
      a * (X * Y * Z) + b * (X * y * z) + c * (x * Y * z) + d * (x * y * Z))
    (budget : a + b + c + d ≤ waste) :
    min (min (x*y*z) (x*Y*Z)) (min (X*y*Z) (X*Y*z)) ≤ waste := by
  by_cases zero : x * y * z = 0
  · omega
  apply Nat.le_trans _ budget
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pos_of_ne_zero zero) rare)
  apply Nat.le_trans (Nat.mul_le_mul_left _ cover)
  simp only [Nat.mul_add, Nat.add_mul]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_
  · exact block_charge a (size := x*y*z) (by omega) rfl
  · exact block_charge b (size := x*Y*Z) (by omega)
      (by simp [Nat.mul_comm, Nat.mul_left_comm])
  · exact block_charge c (size := X*y*Z) (by omega)
      (by simp [Nat.mul_comm, Nat.mul_left_comm])
  · exact block_charge d (size := X*Y*z) (by omega)
      (by simp [Nat.mul_comm, Nat.mul_left_comm])

/-- The recursive search appends the current sorted choices after the
caller's choices. A child can add any suffix without disturbing the
caller's ranks, and each truncation restores the previous frame. -/
theorem choice_frame {α : Type} (outer choices child : List α) (rank : Nat) :
    ((outer ++ choices) ++ child).take (outer ++ choices).length = outer ++ choices ∧
    (outer ++ choices)[outer.length + rank]? = choices[rank]? ∧
    (outer ++ choices).take outer.length = outer := by
  refine ⟨List.take_left, ?_, List.take_left⟩
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

end Contour
