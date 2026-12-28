import Lean

set_option warningAsError true

namespace Packing.ScaleLoad

/-- Dimensions after applying one pair of conservative scales. -/
structure Row where
  first : Nat × Nat
  second : Option (Nat × Nat)
  copies : Nat

def area (p : Nat × Nat) := p.1 * p.2

def original (r : Row) : Nat :=
  (match r.second with
   | none => area r.first
   | some p => min (area r.first) (area p)) * r.copies

def charge (x y u v : Nat) := min (x * y) (u * v)

/-- Weight the horizontal axis once. A fixed orientation occupies both lanes. -/
def prepared (r : Row) : Nat :=
  let p := r.second.getD r.first
  charge (r.first.1 * r.copies) r.first.2 (p.1 * r.copies) p.2

private theorem reorder (x q y : Nat) : x * q * y = x * y * q := by
  rw [Nat.mul_assoc, Nat.mul_comm q y, ← Nat.mul_assoc]

theorem same_charge (r : Row) : prepared r = original r := by
  cases r with
  | mk a b q =>
    cases b <;> simp only [prepared, original, Option.getD, charge, area,
      reorder a.1 q a.2, Nat.min_self]
    rename_i p
    rw [reorder p.1 q p.2, Nat.mul_min_mul_right]

def subtotal (rows : List Row) := rows.foldl (fun n r => n + prepared r) 0

theorem fold_eq (rows : List Row) (n : Nat) :
    rows.foldl (fun acc r => acc + prepared r) n = n + (rows.map original).sum := by
  induction rows generalizing n with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldl_cons, ih, same_charge, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- Any chunk boundaries give the same total as a direct sum. -/
theorem same_load (chunks : List (List Row)) :
    (chunks.map subtotal).sum = (chunks.flatten.map original).sum := by
  induction chunks with
  | nil => rfl
  | cons rows rest ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
      List.sum_append, ih, subtotal, fold_eq, Nat.zero_add]

/-- The complete ordered table of loads is unchanged, including equal scores. -/
theorem same_loads (pairs : List (List (List Row))) :
    pairs.map (fun chunks => (chunks.map subtotal).sum) =
    pairs.map (fun chunks => (chunks.flatten.map original).sum) := by
  exact congrArg (fun f => pairs.map f) (funext same_load)

def limit (width height copies : Nat) := 6 * width * (6 * height) * copies

/-- Both products must fit, even if the larger one will be discarded.
    The stored factors must fit independently, even when a scale returns zero. -/
theorem factors_fit {w h copies q x y bits : Nat}
    (hw : 0 < w) (hh : 0 < h) (hq : 0 < q) (hc : q ≤ copies)
    (hx : x ≤ 6 * w) (hy : y ≤ 6 * h) (guard : limit w h copies < 2^bits) :
    x * q < 2^bits ∧ y < 2^bits ∧ x * q * y < 2^bits := by
  have bound : 6 * w * q * (6 * h) < 2^bits := by
    rw [reorder]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) guard
  have left := Nat.mul_le_mul_right q hx
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_trans left (Nat.le_mul_of_pos_right _ (by omega))) bound,
    Nat.lt_of_le_of_lt (Nat.le_trans hy (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (by omega) hq))) bound,
    Nat.lt_of_le_of_lt (Nat.mul_le_mul left hy) bound⟩

/-- Applies to any chunk or partial reduction whose quantity is within the order. -/
theorem sum_fits {w h copies bits : Nat} (rows : List Row)
    (fits : ∀ r ∈ rows, r.first.1 ≤ 6 * w ∧ r.first.2 ≤ 6 * h)
    (count : (rows.map Row.copies).sum ≤ copies) (guard : limit w h copies < 2^bits) :
    (rows.map prepared).sum < 2^bits := by
  apply Nat.lt_of_le_of_lt _ guard
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ count)
  clear count guard
  induction rows with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    obtain ⟨hx, hy⟩ := fits r (by simp)
    apply Nat.add_le_add _ (ih (fun t ht => fits t (by simp [ht])))
    apply Nat.le_trans (Nat.min_le_left _ _)
    rw [reorder]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hy)

theorem limit_fits (w h copies : BitVec 32) : limit w.toNat h.toNat copies.toNat < 2^128 := by
  have scale (x : BitVec 32) := Nat.mul_le_mul_left 6 (Nat.le_of_lt x.isLt)
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.mul_le_mul (scale w) (scale h)) (Nat.le_of_lt copies.isLt)) (by decide)

end Packing.ScaleLoad
