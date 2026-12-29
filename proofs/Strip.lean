import Lean

set_option warningAsError true

/-!
Two fixed strip fronts have a common transverse partition. Each band has
its own endpoint samples, so jumps between adjacent bands are allowed.
This models the integer profiles after construction. It makes no claim
about the choice of groups, the rounding of polygons, or the search.
-/

namespace Packing.Strip

structure Face where
  low : Int
  high : Int

structure Band where
  fixed : Face
  moving : Face

/-- The interpolated coordinate at fraction v / (u + v), scaled by u + v. -/
def Face.scaled (f : Face) (u v : Int) : Int := u * f.low + v * f.high

private theorem endpoint_test (f : Face) (bound : Int) :
    max f.low f.high ≤ bound ↔
      ∀ u v : Int, 0 ≤ u → 0 ≤ v → 0 < u + v → f.scaled u v ≤ (u + v) * bound := by
  rw [Int.max_le]
  constructor
  · rintro ⟨low, high⟩ u v hu hv _
    have hlow := Int.mul_le_mul_of_nonneg_left low hu
    have hhigh := Int.mul_le_mul_of_nonneg_left high hv
    rw [Face.scaled, Int.add_mul]
    omega
  · intro h
    constructor
    · simpa [Face.scaled] using h 1 0 (by decide) (by decide) (by decide)
    · simpa [Face.scaled] using h 0 1 (by decide) (by decide) (by decide)

/-- Maximum endpoint requirement across all bands, clamped to zero. -/
def required (need : Band → Face) : List Band → Int
  | [] => 0
  | band :: rest => max (max (need band).low (need band).high) (required need rest)

private theorem required_le_iff (need : Band → Face) (bands : List Band) (x : Int) :
    required need bands ≤ x ↔ 0 ≤ x ∧ ∀ b ∈ bands,
      ∀ u v : Int, 0 ≤ u → 0 ≤ v → 0 < u + v → (need b).scaled u v ≤ (u + v) * x := by
  induction bands with
  | nil => simp [required]
  | cons b rest ih =>
    rw [required, Int.max_le, endpoint_test, ih, List.forall_mem_cons]
    exact ⟨fun ⟨h, hx, hs⟩ => ⟨hx, h, hs⟩, fun ⟨hx, h, hs⟩ => ⟨h, hx, hs⟩⟩

def Band.sum (b : Band) : Face :=
  ⟨b.fixed.low + b.moving.low, b.fixed.high + b.moving.high⟩

def Band.difference (b : Band) : Face :=
  ⟨b.fixed.low - b.moving.low, b.fixed.high - b.moving.high⟩

/-- When measured inward from opposite ends, the greatest endpoint sum is
the least nonnegative width that separates the fronts on every band. -/
theorem join_iff (bands : List Band) (width : Int) :
    required Band.sum bands ≤ width ↔ 0 ≤ width ∧ ∀ b ∈ bands,
      ∀ u v : Int, 0 ≤ u → 0 ≤ v → 0 < u + v →
        b.fixed.scaled u v + b.moving.scaled u v ≤ (u + v) * width := by
  have combine (b : Band) (u v : Int) :
      b.sum.scaled u v = b.fixed.scaled u v + b.moving.scaled u v := by
    simp only [Face.scaled, Band.sum, Int.mul_add]
    omega
  rw [required_le_iff]
  simp only [combine]

/-- Measured in the same direction, the greatest endpoint difference,
clamped to zero, is the least nonnegative translation of the moving face. -/
theorem advance_iff (bands : List Band) (offset : Int) :
    required Band.difference bands ≤ offset ↔ 0 ≤ offset ∧ ∀ b ∈ bands,
      ∀ u v : Int, 0 ≤ u → 0 ≤ v → 0 < u + v →
        b.fixed.scaled u v ≤ (u + v) * offset + b.moving.scaled u v := by
  have shift (b : Band) (u v : Int) :
      b.difference.scaled u v ≤ (u + v) * offset ↔
        b.fixed.scaled u v ≤ (u + v) * offset + b.moving.scaled u v := by
    simp only [Face.scaled, Band.difference, Int.mul_sub]
    omega
  rw [required_le_iff]
  simp only [shift]

/-- The step between two consecutive samples, zero at an outer edge. -/
def junction : Option Int → Option Int → Int
  | some a, some b => (a - b).natAbs
  | _, _ => 0

/-- Area behind the front plus the variation along it. -/
def edgeCost : List Int → Int
  | [] => 0
  | x :: xs => x + junction (some x) xs.head? + edgeCost xs

private theorem cost_append (xs ys : List Int) :
    edgeCost (xs ++ ys) = edgeCost xs + edgeCost ys + junction xs.getLast? ys.head? := by
  induction xs with
  | nil => simp [edgeCost, junction]
  | cons x xs ih =>
    cases xs with
    | nil => simp [edgeCost, junction] <;> omega
    | cons y ys =>
      conv => rhs; rw [edgeCost]
      rw [List.cons_append, edgeCost, ih]
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]
      omega

private theorem cost_translate (xs : List Int) (t : Int) :
    edgeCost (xs.map (t + ·)) = edgeCost xs + (xs.length : Int) * t := by
  induction xs with
  | nil => simp [edgeCost]
  | cons x xs ih =>
    have fixed : junction (some (t + x)) (xs.map (t + ·)).head? =
        junction (some x) xs.head? := by
      cases xs with
      | nil => rfl
      | cons y ys => simp [junction, show t + x - (t + y) = x - y by omega]
    conv => rhs; rw [edgeCost]
    rw [List.map_cons, edgeCost, fixed, ih, List.length_cons,
      Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

/-- Replacing an interval of samples by a translated profile. Subtracting
the old prefix through the interval already accounts for its left step.
The old right step must be removed explicitly. This includes both walls. -/
theorem splice_cost (left old right profile : List Int) (t : Int) :
    let moved := profile.map (t + ·)
    edgeCost ((left ++ moved) ++ right) =
      edgeCost ((left ++ old) ++ right) - edgeCost (left ++ old) + edgeCost left +
      edgeCost profile + (profile.length : Int) * t +
      junction left.getLast? moved.head? + junction (left ++ moved).getLast? right.head? -
      junction (left ++ old).getLast? right.head? := by
  dsimp only
  rw [cost_append (left ++ _) right, cost_append (left ++ old) right,
    cost_append left (profile.map _), cost_translate]
  omega

end Packing.Strip
