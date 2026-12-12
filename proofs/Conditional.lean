import Std

set_option warningAsError true

/-! An item-specific conservative scale. Each length is charged a fraction
of the largest attainable chain *containing that length*. The denominator
can differ for every member of a chain. No multiplicity assumption is needed.
The mask acts as a certificate: a length receives credit only if adding it
preserves membership up to the capacity. Even an incomplete mask is safe. -/

namespace Packing.Conditional

def precision : Nat := 2^30

def unit (capacity : Nat) : Nat := max 1 ((capacity + 126) / 127)

-- Endpoint bits are always present. The top bit is only used by the full
-- capacity argument or as a conservative overestimate of a reachable sum.
def hit (m c t : Nat) : Bool := t == 0 || t == c || m.testBit t

def supported (m c a : Nat) : Bool :=
  (List.range (c + 1)).all fun t =>
    !(hit m c t) || c < t + a || hit m c (t + a)

def keep (m c a : Nat) : Nat := if supported m c a then a else 0

def prev (m c target : Nat) : Nat :=
  (((List.range (target + 1)).filter (hit m c)).max?).getD 0

def charge (m c a : Nat) : Nat := precision * a / (a + prev m c (c - a))

def scale (m capacity x : Nat) : Nat :=
  let q := unit capacity
  let c := capacity / q
  charge m c (keep m c (x / q))

theorem keep_supported (m c a : Nat) : supported m c (keep m c a) := by
  unfold keep
  split
  · assumption
  · apply List.all_eq_true.mpr
    intro t _
    simp only [Nat.add_zero]; cases hit m c t <;> simp

theorem reach_sum {m c : Nat} (xs : List Nat) (hs : ∀ x ∈ xs, supported m c x)
    (h : xs.sum ≤ c) : hit m c xs.sum := by
  induction xs with
  | nil => simp [hit]
  | cons a xs ih =>
    have ha := List.all_eq_true.mp (hs a (by simp)) xs.sum
      (List.mem_range.mpr (by simp only [List.sum_cons] at h; omega))
    have ht := ih (fun x hx => hs x (by simp [hx])) (by simp only [List.sum_cons] at h; omega)
    simp only [List.sum_cons, Nat.add_comm a] at h ⊢
    simpa [ht, Nat.not_lt.mpr h] using ha

theorem residue_fits {m c : Nat} {xs : List Nat} (hs : ∀ x ∈ xs, supported m c x)
    (h : xs.sum ≤ c) {a : Nat} (ha : a ∈ xs) :
    xs.sum ≤ a + prev m c (c - a) := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem ha
  have line : (left ++ right).sum + a ≤ c := by
    simp only [List.sum_append, List.sum_cons] at *
    omega
  have residual := reach_sum (m := m) (c := c) (left ++ right)
    (fun x hx => hs x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; grind)) (by omega)
  have le : (left ++ right).sum ≤ prev m c (c - a) :=
    List.le_max?_getD_of_mem (List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega), residual⟩)
  simp only [List.sum_append, List.sum_cons] at *
  omega

private theorem total_le (xs : List Nat) (f : Nat → Nat) (s : Nat)
    (bound : ∀ a ∈ xs, f a * s ≤ precision * a) :
    (xs.map f).sum * s ≤ precision * xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.sum_cons, List.map_cons, Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add (bound a (by simp)) (ih fun b hb => bound b (by simp [hb]))

theorem simultaneous_charge {m c : Nat} (xs : List Nat) (hs : ∀ x ∈ xs, supported m c x)
    (h : xs.sum ≤ c) : (xs.map (charge m c)).sum ≤ precision := by
  by_cases hz : xs.sum = 0
  · rw [List.sum_eq_zero_iff_forall_eq_nat] at hz
    have zero : (xs.map (charge m c)).sum = 0 := by
      apply List.sum_eq_zero_iff_forall_eq_nat.mpr
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      simp [charge, hz a ha]
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hz)
  apply total_le
  intro a ha
  exact Nat.le_trans (Nat.mul_le_mul_left _ (residue_fits hs h ha))
    (Nat.div_mul_le_self _ _)

private theorem capacity_charge (m c : Nat) (hc : 0 < c) :
    charge m c (keep m c c) = precision := by
  have hs : supported m c c := by
    apply List.all_eq_true.mpr
    intro t _
    by_cases ht : t = 0
    · simp [ht, hit]
    · simp [show c < t + c by omega]
  have hp : prev m c 0 = 0 := by simp [prev, List.range_succ, hit]
  simp [keep, hs, charge, hp, Nat.mul_div_cancel _ hc]

theorem scale_preserves (m capacity : Nat) (xs : List Nat) (h : xs.sum ≤ capacity) :
    (xs.map (scale m capacity)).sum ≤ scale m capacity capacity := by
  let q := unit capacity
  let c := capacity / q
  let scaled := fun x => keep m c (x / q)
  have hq : 0 < q := by unfold q unit; omega
  have bound : (xs.map scaled).sum ≤ c := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    apply Nat.le_trans _ h
    clear h
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      apply Nat.add_le_add _ ih
      exact Nat.le_trans (Nat.mul_le_mul_right q (show scaled a ≤ a / q by
        unfold scaled keep; split <;> simp)) (Nat.div_mul_le_self _ _)
  have good : ∀ x ∈ xs.map scaled, supported m c x := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact keep_supported ..
  change (xs.map (charge m c ∘ scaled)).sum ≤ charge m c (keep m c c)
  rw [← List.map_map]
  by_cases hc : c = 0
  · have hz := List.sum_eq_zero_iff_forall_eq_nat.mp (Nat.eq_zero_of_le_zero (hc ▸ bound))
    refine Nat.le_trans ?_ (Nat.zero_le _)
    apply Nat.le_of_eq
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    simp [charge, hz a ha]
  rw [capacity_charge m c (Nat.pos_of_ne_zero hc)]
  exact simultaneous_charge _ good bound

end Packing.Conditional
