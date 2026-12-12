import Packing

set_option warningAsError true

/-!
Geometry of a 3D guillotine pattern. A child can use a smaller cuboid
than the cut makes available, for example after rounding down to a
reachable length. Dropping leaves when demand runs out leaves the cuts
valid. The model starts with oriented boxes and concerns geometry only.
-/

namespace Packing.Slicing

/-- V + 1 is the smallest integer bonus separating successive counts
when occupied volume ranges from zero through V. -/
def price (V copies used : Nat) : Nat := copies * (V + 1) + used

theorem price_order {V i j a b : Nat} (ha : a ≤ V) (hb : b ≤ V) :
    price V i a < price V j b ↔ i < j ∨ (i = j ∧ a < b) := by
  unfold price
  rcases Nat.lt_trichotomy i j with h | h | h
  · have bound := Nat.mul_le_mul_right (V + 1) (show i + 1 ≤ j from h)
    rw [Nat.add_mul, Nat.one_mul] at bound
    omega
  · subst j
    omega
  · have bound := Nat.mul_le_mul_right (V + 1) (show j + 1 ≤ i from h)
    rw [Nat.add_mul, Nat.one_mul] at bound
    omega

/-- Combining the best left and right witnesses suffices for this one
price and cut. This gives no guarantee for a mix across several bins. -/
theorem price_cut {V i j a b k l c d : Nat}
    (left : price V i a ≤ price V k c) (right : price V j b ≤ price V l d) :
    price V (i + j) (a + b) ≤ price V (k + l) (c + d) := by
  unfold price at *
  rw [Nat.add_mul, Nat.add_mul]
  omega

theorem price_fits {V copies used : Nat} (hv : V ≤ 2^45) (hc : copies ≤ 127)
    (hu : used ≤ V) : price V copies used < 2^64 := by
  have bound := Nat.mul_le_mul_right (V + 1) hc
  unfold price
  omega

/-- Evaluate separately in each demand row. The three old loads count
actual placements. The sum inequality applies to any order by trim_counts
below. The second conclusion shows the adjacent case explicitly. -/
theorem exchange_covers {a b tail x y other demand : Nat}
    (old : demand = other + a + b + tail) (cover : a + b + tail ≤ x + y) :
    demand ≤ other + x + y ∧
    ∀ before after : Nat, before + after = other →
      demand - before - x - y - after = 0 := by
  constructor
  · omega
  · intro before after h
    omega

/-- Trimming a sequence of patterns consumes exactly the available
demand up to the sum of their counts, independently of their order. -/
theorem trim_counts (demand : Nat) (counts : List Nat) :
    counts.foldl (fun q n => q - min q n) demand = demand - counts.sum := by
  induction counts generalizing demand with
  | nil => simp
  | cons n ns ih =>
    rw [List.foldl_cons, ih, List.sum_cons]
    omega

/-- Raster reduction for one axis. Let S include zero and all attainable
edge sums up to C, and let down round a budget to its largest member of S.
In a parent with attainable outside width u, any feasible pair of child
widths can grow to two raster widths without exceeding the parent.
No approximation of the attainable sums is assumed in this lemma. -/
theorem raster_split {C u a b : Nat} {S : Nat → Prop} {down : Nat → Nat}
    (add : ∀ {x y}, S x → S y → x + y ≤ C → S (x + y))
    (member : ∀ t, S (down t)) (le : ∀ t, down t ≤ t)
    (greatest : ∀ {x t}, S x → x ≤ t → x ≤ down t)
    (hu : S u) (ha : S a) (hb : S b) (fits : a + b ≤ down (C - u))
    (outside : u ≤ C) :
    ∃ p q, S p ∧ S q ∧ p ≤ C ∧ q ≤ C ∧ a ≤ down (C - p) ∧ b ≤ down (C - q) ∧
      down (C - p) + down (C - q) ≤ down (C - u) := by
  have parent := le (C - u)
  let x := down (C - (u + b))
  have hx : x ≤ C - (u + b) := le _
  have sx : S x := member _
  let y := down (C - (u + x))
  have hy : y ≤ C - (u + x) := le _
  have sy : S y := member _
  refine ⟨u + b, u + x, add hu hb (by omega), add hu sx (by omega), by omega, by omega,
    greatest ha (by omega), greatest hb (by omega), ?_⟩
  exact greatest (add sx sy (by omega)) (by omega)

inductive Axis where
  | x | y | z

def shift (o : Axes) (d : Nat) : Axis → Axes
  | .x => { o with x := o.x + d }
  | .y => { o with y := o.y + d }
  | .z => { o with z := o.z + d }

def CutFits (cap a b : Axes) (d : Nat) : Axis → Prop
  | .x => a.x ≤ d ∧ d + b.x ≤ cap.x ∧ a.y ≤ cap.y ∧ b.y ≤ cap.y ∧ a.z ≤ cap.z ∧ b.z ≤ cap.z
  | .y => a.y ≤ d ∧ d + b.y ≤ cap.y ∧ a.x ≤ cap.x ∧ b.x ≤ cap.x ∧ a.z ≤ cap.z ∧ b.z ≤ cap.z
  | .z => a.z ≤ d ∧ d + b.z ≤ cap.z ∧ a.x ≤ cap.x ∧ b.x ≤ cap.x ∧ a.y ≤ cap.y ∧ b.y ≤ cap.y

def Inside (o cap : Axes) (p : Piece) : Prop :=
  (o.x ≤ p.origin.x ∧ 0 < p.extent.x ∧ p.origin.x + p.extent.x ≤ o.x + cap.x) ∧
  (o.y ≤ p.origin.y ∧ 0 < p.extent.y ∧ p.origin.y + p.extent.y ≤ o.y + cap.y) ∧
  (o.z ≤ p.origin.z ∧ 0 < p.extent.z ∧ p.origin.z + p.extent.z ≤ o.z + cap.z)

/-- Leaves in left-to-right traversal order, with absolute placement coordinates. -/
inductive Sliced : Axes → Axes → List Piece → Prop where
  | empty : Sliced o cap []
  | box (fits : Inside o cap p) : Sliced o cap [p]
  | cut (fits : CutFits cap a b d axis)
      (left : Sliced o a xs) (right : Sliced (shift o d axis) b ys) :
      Sliced o cap (xs ++ ys)

/-- Any selection of leaves, even one omitting whole subtrees, remains sliceable. -/
theorem Sliced.trim {o cap : Axes} {ps kept : List Piece}
    (tree : Sliced o cap ps) (sub : kept.Sublist ps) : Sliced o cap kept := by
  induction tree generalizing kept with
  | empty => rw [List.sublist_nil.mp sub]; exact .empty
  | box fits =>
    cases kept with
    | nil => exact .empty
    | cons => rw [sub.eq_of_length_le (by simp)]; exact .box fits
  | cut fits _ _ ihLeft ihRight =>
    obtain ⟨xs, ys, rfl, hx, hy⟩ := List.sublist_append_iff.mp sub
    exact .cut fits (ihLeft hx) (ihRight hy)

theorem Sliced.sound {o cap : Axes} {ps : List Piece} (tree : Sliced o cap ps) :
    (∀ p ∈ ps, Inside o cap p) ∧ ps.Pairwise (Separated 0) := by
  induction tree with
  | empty => simp
  | box fits => simp [fits]
  | @cut cap a b d axis o xs ys fits _ _ ihLeft ihRight =>
    refine ⟨?_, List.pairwise_append.mpr ⟨ihLeft.2, ihRight.2, ?_⟩⟩
    · intro p hp
      rcases List.mem_append.mp hp with hx | hy
      · have h := ihLeft.1 p hx
        cases axis <;> simp only [CutFits, Inside] at fits h ⊢ <;> omega
      · have h := ihRight.1 p hy
        cases axis <;> simp only [CutFits, shift, Inside] at fits h ⊢ <;> omega
    · intro p hp q hq
      have hx := ihLeft.1 p hp
      have hy := ihRight.1 q hq
      cases axis <;> simp only [CutFits, Inside, shift, Separated, AxisSeparated] at fits hx hy ⊢ <;>
        omega

/-- A trimmed pattern in a full bin meets the certificate checker's layout contract. -/
theorem trimmed_valid {bin : Stock} {ps kept : List Piece}
    (bounds : bin.bounds = bin.extent) (gap : bin.gap = 0)
    (tree : Sliced ⟨0, 0, 0⟩ bin.extent ps) (sub : kept.Sublist ps) :
    Layout.Valid ⟨bin.name, bin.extent, kept, none⟩ bin := by
  obtain ⟨inside, apart⟩ := (tree.trim sub).sound
  refine ⟨rfl, rfl, ?_, gap.symm ▸ apart, by simp⟩
  intro p hp
  have h := inside p hp
  simp only [Fits, AxisFits, bounds, Inside] at h ⊢
  omega

/-- Store a box by its lower corner and the three distances from its
upper corner to the bin boundary. Subtracting one from the query limits
excludes boxes that only touch along a face, edge or corner. -/
def Dominated (c : Axes) (a b : Piece) : Prop :=
  a.origin.x ≤ b.origin.x + b.extent.x - 1 ∧
  a.origin.y ≤ b.origin.y + b.extent.y - 1 ∧
  a.origin.z ≤ b.origin.z + b.extent.z - 1 ∧
  c.x - (a.origin.x + a.extent.x) ≤ c.x - b.origin.x - 1 ∧
  c.y - (a.origin.y + a.extent.y) ≤ c.y - b.origin.y - 1 ∧
  c.z - (a.origin.z + a.extent.z) ≤ c.z - b.origin.z - 1

theorem overlap_iff_dominance {c : Axes} {a b : Piece}
    (ha : Inside ⟨0, 0, 0⟩ c a) (hb : Inside ⟨0, 0, 0⟩ c b) :
    (∃ p, Occupies a p ∧ Occupies b p) ↔ Dominated c a b := by
  simp only [Inside] at ha hb
  unfold Dominated Occupies ClearanceCell
  constructor
  · rintro ⟨p, hp, hq⟩
    omega
  · intro h
    refine ⟨⟨max a.origin.x b.origin.x, max a.origin.y b.origin.y,
      max a.origin.z b.origin.z⟩, ?_⟩
    simp only
    omega

/-- In radix 2g, setting the guard bit before subtraction keeps the low
digit in range without borrowing from higher digits. The guard remains
set exactly when the low payload covers the subtrahend. For 17-bit lanes
take g = 65536, for byte counts take g = 128 and for exchanges take g = 32768. -/
theorem guarded_lane {g a b hi lo : Nat} (ha : a < g) (hb : b < g) (hh : lo ≤ hi) :
    hi * (2 * g) + (g + a) - (lo * (2 * g) + b) =
      (hi - lo) * (2 * g) + (g + a - b) ∧
    g + a - b < 2 * g ∧ (g ≤ g + a - b ↔ b ≤ a) := by
  have h := Nat.mul_le_mul_right (2 * g) hh
  rw [Nat.sub_mul]
  omega

/-- In the 16-bit exchange test neither the three loads nor the two
supplies can carry into the next lane. The guard survives subtraction
exactly for a sufficient pair. -/
theorem exchange_lane {a b tail x y : Nat}
    (ha : a ≤ 127) (hb : b ≤ 127) (ht : tail ≤ 127) (hx : x ≤ 127) (hy : y ≤ 127) :
    a + b + tail < 32768 ∧ x + y < 32768 ∧
    32768 + (x + y) - (a + b + tail) < 65536 ∧
    (32768 ≤ 32768 + (x + y) - (a + b + tail) ↔ a + b + tail ≤ x + y) := by
  omega

end Packing.Slicing
