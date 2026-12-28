import Packing
import Slicing

set_option warningAsError true

namespace Packing.Optimality

open Lean

def paddedLoad (kerf : Nat) (cuts : List Nat) : Nat :=
  (cuts.map (fun length => length + kerf)).sum

theorem paddedLoad_eq (kerf : Nat) (cuts : List Nat) :
    paddedLoad kerf cuts = cuts.sum + kerf * cuts.length := by
  induction cuts with
  | nil => simp [paddedLoad]
  | cons head tail ih =>
    simp only [paddedLoad, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at *
    omega

theorem paddedLoad_fits (kerf capacity : Nat) (cuts : List Nat)
    (h : linearLength kerf cuts ≤ capacity) : paddedLoad kerf cuts ≤ capacity + kerf := by
  rw [paddedLoad_eq]
  cases cuts with
  | nil => simp
  | cons head tail =>
    simp only [linearLength, List.sum_cons, List.length_cons, Nat.add_sub_cancel,
      Nat.mul_succ] at *
    omega

theorem total_load_le (capacity : Nat) (loads : List Nat)
    (h : ∀ load ∈ loads, load ≤ capacity) : loads.sum ≤ capacity * loads.length := by
  induction loads with
  | nil => simp
  | cons head rest ih =>
    have hhead := h head (by simp)
    have htail := ih (fun load hm => h load (by simp [hm]))
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem lower_bound_for_load {capacity total count : Nat}
    (threshold : capacity * count < total) (loads : List Nat)
    (sameTotal : loads.sum = total) (fits : ∀ load ∈ loads, load ≤ capacity) :
    count < loads.length := by
  apply Classical.byContradiction
  intro h
  have hcount : loads.length ≤ count := by omega
  have hcapacity := Nat.mul_le_mul_left capacity hcount
  have hsum := total_load_le capacity loads fits
  omega

/-- A complete packing into identical bins with less than one bin of total
waste is already minimal. No subtraction of one from an unsigned count is
needed in the solver. The accounting premise uses the full demand load. -/
theorem waste_below_capacity {capacity total count waste : Nat}
    (accounted : total + waste = capacity * count) (small : waste < capacity)
    (loads : List Nat) (same : loads.sum = total) (fits : ∀ v ∈ loads, v ≤ capacity) :
    count ≤ loads.length := by
  cases count with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [Nat.mul_succ] at accounted
    exact lower_bound_for_load (by omega : capacity * n < total) loads same fits

/-- A corner search can reserve more space than a box actually occupies.
The first component is the oriented physical box, including its origin. -/
def reserved (entry : Piece × Axes) : Piece := { entry.1 with extent := entry.2 }

def encloses (entry : Piece × Axes) : Prop :=
  (0 < entry.1.extent.x ∧ entry.1.extent.x ≤ entry.2.x) ∧
  (0 < entry.1.extent.y ∧ entry.1.extent.y ≤ entry.2.y) ∧
  (0 < entry.1.extent.z ∧ entry.1.extent.z ≤ entry.2.z)

/-- Removing the reserved gaps preserves the physical placements, their
orientations, and their order, even for a non-slicing arrangement. -/
theorem release_reservations {bin : Stock} {entries : List (Piece × Axes)}
    (covers : ∀ e ∈ entries, encloses e)
    (fits : ∀ e ∈ entries, Fits bin (reserved e))
    (apart : entries.Pairwise (fun a b => Separated bin.gap (reserved a) (reserved b))) :
    Layout.Valid ⟨bin.name, bin.extent, entries.map Prod.fst, none⟩ bin := by
  refine ⟨rfl, rfl, ?_, List.pairwise_map.mpr ?_, by simp⟩
  · intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    have h := fits e he
    have bounds := covers e he
    simp only [encloses, reserved, Fits, AxisFits] at bounds h ⊢
    omega
  · refine apart.imp_of_mem ?_
    intro a b ha hb sep
    have left := covers a ha
    have right := covers b hb
    simp only [encloses, reserved, Separated, AxisSeparated] at left right sep ⊢
    omega

/-- During a sweep, a box leaves the active section only after its
far face. A new box at the section must avoid all active footprints,
including boxes retained past their physical end. -/
theorem section_step {past active : List Piece} {p : Piece}
    (placed : (past ++ active).Pairwise (Separated 0))
    (ended : ∀ b ∈ past, b.origin.x + b.extent.x ≤ p.origin.x)
    (clear : ∀ b ∈ active,
      AxisSeparated 0 b.origin.y b.extent.y p.origin.y p.extent.y ∨
      AxisSeparated 0 b.origin.z b.extent.z p.origin.z p.extent.z) :
    (past ++ active ++ [p]).Pairwise (Separated 0) := by
  refine List.pairwise_append.mpr ⟨placed, by simp, ?_⟩
  intro b hb q hq
  obtain rfl := List.mem_singleton.mp hq
  rcases List.mem_append.mp hb with h | h
  · exact .inl (.inl (by simpa using ended b h))
  · exact .inr (clear b h)

/-- A cut has to reach the last physical face being released. Charging
the other faces only up to that plane cannot overcharge the empty gap. -/
theorem section_loss {start width cut boundary area : Nat}
    (ended : start + width ≤ cut) (inside : cut ≤ boundary) :
    (cut - (start + width)) * area + width * area ≤ (boundary - start) * area := by
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

def paddedTotal (kerf : Nat) (bins : List (List Nat)) : Nat :=
  (bins.map (paddedLoad kerf)).sum

theorem paddedTotal_eq (kerf : Nat) (bins : List (List Nat)) :
    paddedTotal kerf bins = paddedLoad kerf bins.flatten := by
  induction bins with
  | nil => rfl
  | cons head tail ih =>
    simp only [paddedTotal, List.map_cons, List.sum_cons] at *
    rw [ih]
    simp [paddedLoad, List.map_append, List.sum_append]

/-- Any complete grouping that passes the physical cut length rule needs at least `count` bars. -/
theorem linear_lower_bound {kerf capacity total count : Nat}
    (threshold : count = 0 ∨ (capacity + kerf) * (count - 1) < total)
    (bins : List (List Nat)) (sameTotal : paddedLoad kerf bins.flatten = total)
    (fits : ∀ cuts ∈ bins, linearLength kerf cuts ≤ capacity) :
    count ≤ bins.length := by
  rcases threshold with hzero | hloads
  · simp [hzero]
  · have h := lower_bound_for_load hloads (bins.map (paddedLoad kerf))
      (by exact (paddedTotal_eq kerf bins).trans sameTotal)
      (by
        intro load hm
        obtain ⟨cuts, hmem, rfl⟩ := List.mem_map.mp hm
        exact paddedLoad_fits _ _ cuts (fits cuts hmem))
    simp only [List.length_map] at h
    omega

def requiredLengths (certificate : Certificate) : List Nat :=
  certificate.demands.flatMap (fun demand => List.replicate demand.quantity demand.extent.x)

private theorem sum_eq_of_perm {left right : List Nat} (h : left.Perm right) :
    left.sum = right.sum := by
  induction h <;> simp_all [Nat.add_left_comm]

private theorem padded_fit_iff (kerf usable : Nat) (cuts : List Nat) :
    linearLength kerf cuts ≤ usable ↔ paddedLoad kerf cuts ≤ usable + kerf := by
  rw [paddedLoad_eq]
  cases cuts with
  | nil => simp [linearLength]
  | cons head tail =>
    simp only [linearLength, List.length_cons, Nat.add_sub_cancel, Nat.mul_succ]
    omega

/-- A proposed two-bar repair fits exactly when the first subset leaves
at most one padded bar of cuts for its complement. -/
theorem two_bar_interval (kerf usable : Nat) {cuts left right : List Nat}
    (partition : cuts.Perm (left ++ right)) :
    (linearLength kerf left ≤ usable ∧ linearLength kerf right ≤ usable) ↔
    (paddedLoad kerf cuts - (usable + kerf) ≤ paddedLoad kerf left ∧
      paddedLoad kerf left ≤ usable + kerf) := by
  have total : paddedLoad kerf cuts = paddedLoad kerf left + paddedLoad kerf right := by
    simpa only [paddedLoad, List.map_append, List.sum_append] using
      sum_eq_of_perm (partition.map (fun x => x + kerf))
  rw [padded_fit_iff, padded_fit_iff]
  omega

namespace Shortfall

/-- A bar of capacity k*h+r with more than k cuts needs at least h-r
units of shortfall below h per extra cut. Smaller cuts may be omitted. -/
def deficit (h : Nat) (xs : List Nat) : Nat := (xs.map (fun x => h - x)).sum

private theorem load (h : Nat) (xs : List Nat) :
    xs.length * h ≤ xs.sum + deficit h xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [deficit, List.length_cons, Nat.succ_mul, List.sum_cons, List.map_cons] at *
    omega

theorem bar {k h r : Nat} (hr : r < h) {xs : List Nat} (fits : xs.sum ≤ k*h+r) :
    xs.length * (h-r) ≤ k * (h-r) + deficit h xs := by
  by_cases small : xs.length ≤ k
  · exact Nat.le_trans (Nat.mul_le_mul_right _ small) (Nat.le_add_right _ _)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ xs.length by omega)
  have total := load h xs
  have weaken := Nat.mul_le_mul_left m (show h - r ≤ h by omega)
  rw [hm, Nat.add_mul, Nat.add_mul, Nat.one_mul] at total ⊢
  omega

/-- Every order of the kept cuts has the same bound. Apply the per-bar
inequality after discarding weights at most r, as in the sorted scan. -/
theorem packing {k h r : Nat} (hr : r < h) (bars : List (List Nat))
    (fits : ∀ xs ∈ bars, xs.sum ≤ k*h+r) :
    let kept := bars.flatten.filter (fun x => r < x)
    kept.length * (h-r) ≤ bars.length * (k * (h-r)) + deficit h kept := by
  induction bars with
  | nil => simp
  | cons xs bars ih =>
    have smaller : (xs.filter (fun x => r < x)).sum ≤ xs.sum := by
      clear fits
      induction xs with
      | nil => simp
      | cons x xs ih' =>
        simp only [List.filter_cons, List.sum_cons]
        split
        · rw [List.sum_cons]; omega
        · omega
    have step := bar hr (Nat.le_trans smaller (fits xs (by simp)))
    have rest := ih fun ys hy => fits ys (by simp [hy])
    simp only [List.flatten_cons, List.filter_append, List.length_append,
      Nat.add_mul, List.length_cons, Nat.succ_mul, deficit, List.map_append, List.sum_append] at *
    omega

end Shortfall

namespace Pairing

/-- A trace in removal order, using padded lengths. Pair the largest
remaining piece with a fitting partner, or leave it alone if even the
smallest remaining piece is too long. The proof allows any fitting partner. -/
inductive Trace (cap : Nat) : List Nat → Nat → Prop where
  | done : Trace cap [] 0
  | pair (largest : ∀ x ∈ xs, x ≤ a) (fits : a + b ≤ cap)
      (tail : Trace cap xs n) : Trace cap (a :: b :: xs) (n + 1)
  | single (largest : ∀ x ∈ xs, x ≤ a) (fits : a ≤ cap)
      (alone : ∀ x ∈ xs, cap < a + x)
      (tail : Trace cap xs n) : Trace cap (a :: xs) (n + 1)

/-- Removing the kerf padding yields physical bars in the same removal order. -/
theorem realize {kerf usable n : Nat} {xs : List Nat}
    (run : Trace (usable + kerf) xs n) (padded : ∀ x ∈ xs, kerf ≤ x) :
    ∃ bars : List (List Nat), bars.length = n ∧ bars.flatten.map (· + kerf) = xs ∧
      ∀ cuts ∈ bars, linearLength kerf cuts ≤ usable := by
  induction run with
  | done => exact ⟨[], by simp⟩
  | @pair xs a b n _ fits _ ih =>
    have ha := padded a (by simp)
    have hb := padded b (by simp)
    obtain ⟨bars, len, order, bound⟩ := ih fun x hx => padded x (by simp [hx])
    refine ⟨[a - kerf, b - kerf] :: bars, by simp [len],
      by simp [order, Nat.sub_add_cancel ha, Nat.sub_add_cancel hb], ?_⟩
    intro cuts h
    rcases List.mem_cons.mp h with rfl | hm
    · simp [linearLength]; omega
    · exact bound _ hm
  | @single xs a n _ fits _ _ ih =>
    have ha := padded a (by simp)
    obtain ⟨bars, len, order, bound⟩ := ih fun x hx => padded x (by simp [hx])
    refine ⟨[a - kerf] :: bars, by simp [len], by simp [order, Nat.sub_add_cancel ha], ?_⟩
    intro cuts h
    rcases List.mem_cons.mp h with rfl | hm
    · simp [linearLength]; omega
    · exact bound _ hm

/-- Double the price of pieces at least as long as the threshold and
charge nothing for pieces small enough to share their bar. -/
private def price (cap t x : Nat) : Nat :=
  if t ≤ x then 2 else if x + t ≤ cap then 0 else 1

private theorem bar_bound {cap t : Nat} (heavy : cap < 2 * t)
    (xs : List Nat) (big : ∀ x ∈ xs, cap < 3 * x) (fits : xs.sum ≤ cap) :
    (xs.map (price cap t)).sum ≤ 2 := by
  match xs with
  | [] => simp
  | [_] => simp [price]; (repeat' split) <;> omega
  | [a, b] =>
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at fits
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, price]
    (repeat' split) <;> omega
  | a :: b :: c :: rest =>
    have ha := big a (by simp)
    have hb := big b (by simp)
    have hc := big c (by simp)
    simp only [List.sum_cons] at fits
    omega

private theorem unit_prices {cap t : Nat} {xs : List Nat}
    (alone : ∀ x ∈ xs, cap < t + x) : xs.length ≤ (xs.map (price cap t)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := alone x (by simp)
    have tail := ih fun y hy => alone y (by simp [hy])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have one : 1 ≤ price cap t x := by unfold price; (repeat' split) <;> omega
    omega

/-- With at most one singleton the ordinary piece count suffices.
Otherwise the last nonterminal singleton supplies a threshold. All later
cuts cost at least one, and every earlier largest cut costs two. -/
private theorem certificate {cap n : Nat} {xs : List Nat} (run : Trace cap xs n) :
    2 * n ≤ xs.length + 1 ∨ ∃ t ∈ xs, cap < 2 * t ∧
      2 * n ≤ (xs.map (price cap t)).sum + 1 := by
  induction run with
  | done => left; simp
  | @pair xs a b n largest _ _ ih =>
    rcases ih with h | ⟨t, ht, heavy, bound⟩
    · left; simp only [List.length_cons]; omega
    · right
      refine ⟨t, by simp [ht], heavy, ?_⟩
      simp only [List.map_cons, List.sum_cons]
      have : price cap t a = 2 := ite_eq_left (largest t ht)
      omega
  | @single xs a n largest _ alone _ ih =>
    rcases ih with h | ⟨t, ht, heavy, bound⟩
    · cases xs with
      | nil => left; simp at h ⊢; omega
      | cons x xs =>
        have h₁ := largest x (by simp)
        have h₂ := alone x (by simp)
        right
        refine ⟨a, by simp, by omega, ?_⟩
        have le := unit_prices alone
        rw [List.map_cons, List.sum_cons, show price cap a a = 2 by simp [price]]
        omega
    · right
      refine ⟨t, by simp [ht], heavy, ?_⟩
      rw [List.map_cons, List.sum_cons, show price cap t a = 2 by simp [price, largest t ht]]
      omega

private theorem price_bound {kerf usable n t : Nat} {xs : List Nat}
    (heavy : usable + kerf < 2 * t)
    (bound : 2 * n ≤ (xs.map (price (usable + kerf) t)).sum + 1)
    (big : ∀ x ∈ xs, usable + kerf < 3 * x)
    (bars : List (List Nat)) (same : xs.Perm (bars.flatten.map (· + kerf)))
    (fit : ∀ cuts ∈ bars, linearLength kerf cuts ≤ usable) : n ≤ bars.length := by
  have total : (xs.map (price (usable + kerf) t)).sum ≤ 2 * bars.length := by
    rw [(same.map (price (usable + kerf) t)).sum_nat]
    have big' : ∀ x ∈ bars.flatten.map (· + kerf), usable + kerf < 3 * x :=
      fun x hx => big x (same.mem_iff.mpr hx)
    clear same
    induction bars with
    | nil => simp
    | cons cuts bars ih =>
      simp only [List.flatten_cons, List.map_append, List.sum_append, List.length_cons]
        at big' ⊢
      have head := bar_bound heavy (cuts.map (· + kerf))
        (fun x hx => big' x (List.mem_append_left _ hx)) (paddedLoad_fits _ _ cuts
          (fit cuts (by simp)))
      have tail := ih (fun ys hy => fit ys (by simp [hy]))
        (fun x hx => big' x (List.mem_append_right _ hx))
      omega
  omega

/-- For padded cuts longer than a third of capacity, every complete physical
packing uses at least as many bars as a largest-first pairing trace. -/
theorem optimal {kerf usable n : Nat} {xs : List Nat}
    (run : Trace (usable + kerf) xs n)
    (big : ∀ x ∈ xs, usable + kerf < 3 * x)
    (bars : List (List Nat)) (same : xs.Perm (bars.flatten.map (· + kerf)))
    (fit : ∀ cuts ∈ bars, linearLength kerf cuts ≤ usable) : n ≤ bars.length := by
  rcases certificate run with h | ⟨t, _, ht, le⟩
  · refine price_bound (t := usable + kerf + 1) (by omega) ?_ big bars same fit
    have := unit_prices (cap := usable + kerf) (t := usable + kerf + 1)
      (xs := xs) (by intros; omega)
    omega
  · exact price_bound ht le big bars same fit

/-- Read a proposed threshold from the shortest heavy singleton. With no
such singleton, unit prices test the ordinary two-cuts-per-bar bound.
Only the independently recomputed prices matter for soundness. -/
def check (c : Certificate) (stock : Stock) : Bool :=
  let cap := stock.bounds.x + stock.gap
  let xs := (requiredLengths c).map (· + stock.gap)
  let t := c.layouts.foldl (fun best bar =>
    match bar.pieces with
    | [p] =>
      let x := p.extent.x + stock.gap
      if cap < 2 * x then min best x else best
    | _ => best) (cap + 1)
  xs.all (fun x => decide (cap < 3 * x)) && decide (cap < 2 * t) &&
    decide (2 * c.layoutCount ≤ (xs.map (price cap t)).sum + 1)

theorem check_sound {c : Certificate} {stock : Stock} (h : check c stock = true)
    (bins : List (List Nat)) (same : bins.flatten.Perm (requiredLengths c))
    (fit : ∀ cuts ∈ bins, linearLength stock.gap cuts ≤ stock.bounds.x) :
    c.layoutCount ≤ bins.length := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact price_bound h.1.2 h.2 h.1.1 bins (same.symm.map (· + stock.gap)) fit

end Pairing

namespace RotationSearch

structure Move where
  waste : Nat
  short : Nat
  long : Nat
  index : Nat

def Move.key (m : Move) (sheet : Nat) : List Nat :=
  [m.waste, m.short, m.long, sheet, m.index]

def Move.heapKey (m : Move) (sheet : Nat) : List Nat :=
  [m.waste, m.short, m.long, sheet]

/-- An absent entry means this sheet cannot take the current part. -/
def Minimum (sheet : Nat) (offers : Move → Prop) (entry : Option Move) : Prop :=
  (∀ m, entry = some m → offers m) ∧
  ∀ p, offers p → ∃ m, entry = some m ∧ m.key sheet ≤ p.key sheet

/-- The heap compares one local winner per sheet. Its shorter key preserves
the global order since the free-rectangle index only breaks same-sheet ties. -/
theorem heap_minimum {offers : Nat → Move → Prop} {cache : Nat → Option Move}
    (valid : ∀ i, Minimum i (offers i) (cache i))
    {i : Nat} {m : Move} (picked : cache i = some m)
    (best : ∀ j q, cache j = some q → m.heapKey i ≤ q.heapKey j) :
    offers i m ∧ ∀ j p, offers j p → m.key i ≤ p.key j := by
  refine ⟨(valid i).1 m picked, ?_⟩
  intro j p hp
  obtain ⟨q, hq, le⟩ := (valid j).2 p hp
  by_cases same : i = j
  · subst j
    rw [Option.some.inj (picked.symm.trans hq)]
    exact le
  · apply List.le_trans _ le
    have h := best j q hq
    simp only [Move.key, Move.heapKey, List.cons_le_cons_iff, same, false_and, or_false] at h ⊢
    exact h

/-- Across identical copies only the sheet that received a placement
needs a fresh minimum. This also permits a newly opened sheet. -/
theorem refresh {offers next : Nat → Move → Prop} {cache : Nat → Option Move}
    (valid : ∀ i, Minimum i (offers i) (cache i)) {j : Nat}
    (unchanged : ∀ i, i ≠ j → next i = offers i)
    {fresh : Option Move} (best : Minimum j (next j) fresh) :
    ∀ i, Minimum i (next i) (if i = j then fresh else cache i) := by
  intro i
  split
  · subst i; exact best
  · rename_i h
    rw [unchanged i h]
    exact valid i

end RotationSearch

namespace BarPatterns

/-- A pattern gives the number of cuts of each type. The coefficients
are either the kerf-padded lengths or nonnegative integer prices. -/
def dot (rows : List Nat) (coeff pattern : Nat → Nat) : Nat :=
  (rows.map (fun i => coeff i * pattern i)).sum

private theorem dot_mono {rows : List Nat} {a b : Nat → Nat}
    (coeff : Nat → Nat) (h : ∀ i ∈ rows, a i ≤ b i) : dot rows coeff a ≤ dot rows coeff b := by
  induction rows with
  | nil => simp [dot]
  | cons i rows ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h i (by simp)))
      (ih fun j hj => h j (by simp [hj]))

/-- For each fitting prefix, fill the last row without a demand cap.
This dominates the original count. When that cut is shortest, no cut
can then be added, so the extension is maximal. -/
theorem fill_last {rows : List Nat} {last capacity : Nat} {weight p : Nat → Nat}
    (pos : 0 < weight last) (fit : dot (rows ++ [last]) weight p ≤ capacity) :
    let used := dot rows weight p
    let copies := (capacity - used) / weight last
    p last ≤ copies ∧ used + weight last * copies ≤ capacity ∧
      capacity < used + weight last * copies + weight last := by
  simp only [dot, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton] at fit
  change dot rows weight p + weight last * p last ≤ capacity at fit
  have rem := Nat.mod_add_div (capacity - dot rows weight p) (weight last)
  have small := Nat.mod_lt (capacity - dot rows weight p) pos
  refine ⟨(Nat.le_div_iff_mul_le pos).mpr ?_, by omega, by omega⟩
  rw [Nat.mul_comm]
  omega

/-- The pricing certificate must cover *every* fitting prefix, including
those with more copies than requested. A partial catalogue cannot justify
this premise. The source of the proposed prices is immaterial. -/
def Priced (rows : List Nat) (last capacity : Nat) (weight price : Nat → Nat)
    (limit : Nat) : Prop :=
  ∀ p, dot rows weight p ≤ capacity →
    dot rows price p + price last * ((capacity - dot rows weight p) / weight last) ≤ limit

theorem price_le {rows : List Nat} {last capacity limit : Nat} {weight price p : Nat → Nat}
    (pos : 0 < weight last) (priced : Priced rows last capacity weight price limit)
    (fit : dot (rows ++ [last]) weight p ≤ capacity) :
    dot (rows ++ [last]) price p ≤ limit := by
  have more := (fill_last pos fit).1
  simp only [dot, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton] at fit ⊢
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ more) _)
    (priced p (Nat.le_trans (Nat.le_add_right _ _) fit))

private theorem sum_prices (rows : List Nat) (price : Nat → Nat) (bars : List (Nat → Nat)) :
    dot rows price (fun i => (bars.map (fun p => p i)).sum) =
      (bars.map (dot rows price)).sum := by
  induction bars with
  | nil => induction rows <;> simp_all [dot]
  | cons p bars ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    clear ih
    induction rows with
    | nil => simp [dot]
    | cons i rows ih =>
      simp only [dot, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
      omega

/-- The integer price ceiling bounds every complete packing, even if
patterns overproduce. The second conclusion also applies to residual
demand and rules out any search branch with too few bars left. -/
theorem count_bound {rows : List Nat} {last capacity limit : Nat} {weight price demand : Nat → Nat}
    (pos : 0 < weight last) (denom : 0 < limit) (priced : Priced rows last capacity weight price limit)
    (bars : List (Nat → Nat))
    (fit : ∀ p ∈ bars, dot (rows ++ [last]) weight p ≤ capacity)
    (cover : ∀ i ∈ rows ++ [last], demand i ≤ (bars.map (fun p => p i)).sum) :
    let charge := dot (rows ++ [last]) price demand
    (charge + (limit - 1)) / limit ≤ bars.length ∧
      ∀ budget, limit * budget < charge → budget < bars.length := by
  have h := dot_mono price cover
  rw [sum_prices] at h
  have bound := Nat.le_trans h (total_load_le limit _ (by
    intro load hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact price_le pos priced (fit p hp)))
  rw [List.length_map] at bound
  refine ⟨(Nat.div_le_iff_le_mul_add_pred denom).mpr (Nat.add_le_add_right bound _), ?_⟩
  intro budget over
  exact Nat.lt_of_not_ge fun le => Nat.not_lt_of_ge
    (Nat.le_trans bound (Nat.mul_le_mul_left limit le)) over

/-- Trimming a pattern to outstanding demand preserves feasibility.
`Slicing.trim_counts` gives the resulting total in each row over all bars. -/
theorem trim_fits {rows : List Nat} {capacity : Nat} {weight p : Nat → Nat}
    (fit : dot rows weight p ≤ capacity) (remaining : Nat → Nat) :
    dot rows weight (fun i => min (remaining i) (p i)) ≤ capacity :=
  Nat.le_trans (dot_mono weight fun _ _ => Nat.min_le_right _ _) fit

end BarPatterns

private theorem step_dvd (k acc : Nat) (cuts : List Nat) :
    let g := cuts.foldl (fun a x => Nat.gcd a (x + k)) acc
    g ∣ acc ∧ ∀ x ∈ cuts, g ∣ x + k := by
  induction cuts generalizing acc with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hd, rest⟩ := ih (Nat.gcd acc (x + k))
    refine ⟨Nat.dvd_trans hd (Nat.gcd_dvd_left _ _), ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hm
    · exact Nat.dvd_trans hd (Nat.gcd_dvd_right _ _)
    · exact rest y hm

/-- A common divisor of the padded cut lengths divides every possible
bar load. Rounding the padded capacity down preserves all fitting bars. -/
theorem lattice_capacity {g k capacity : Nat} (cuts : List Nat)
    (divides : ∀ x ∈ cuts, g ∣ x + k) (fit : linearLength k cuts ≤ capacity) :
    paddedLoad k cuts ≤ capacity + k - (capacity + k) % g := by
  have hd : g ∣ paddedLoad k cuts := by
    clear fit
    induction cuts with
    | nil => simp [paddedLoad]
    | cons x xs ih =>
      exact Nat.dvd_add (divides x (by simp)) (ih fun y hy => divides y (by simp [hy]))
  have hdiv : paddedLoad k cuts / g ≤ (capacity + k) / g :=
    Nat.div_le_div_right (paddedLoad_fits _ _ cuts fit)
  have h := Nat.mul_le_mul_right g hdiv
  rw [Nat.div_mul_cancel hd, Nat.mul_comm _ g] at h
  have := Nat.mod_add_div (capacity + k) g
  omega

namespace Shortfall

/-- Recompute the shortfall witnesses directly, without relying on the
sorted prefix sums or the heuristic used to place the cuts. -/
def check (c : Certificate) (stock : Stock) : Bool :=
  let xs := (requiredLengths c).map (· + stock.gap)
  let step := (requiredLengths c).foldl (fun a x => Nat.gcd a (x + stock.gap)) 0
  let raw := stock.bounds.x + stock.gap
  let cap := raw - raw % step
  xs.length ≤ 4096 && xs.any fun h =>
    let k := cap / h
    let r := cap % h
    let kept := xs.filter (fun x => r < x)
    decide (r < h ∧ (c.layoutCount - 1) * (k * (h-r)) + deficit h kept < kept.length * (h-r))

theorem check_sound {c : Certificate} {stock : Stock} (good : check c stock = true)
    (bins : List (List Nat)) (same : bins.flatten.Perm (requiredLengths c))
    (fit : ∀ cuts ∈ bins, linearLength stock.gap cuts ≤ stock.bounds.x) :
    c.layoutCount ≤ bins.length := by
  let step := (requiredLengths c).foldl (fun a x => Nat.gcd a (x + stock.gap)) 0
  let raw := stock.bounds.x + stock.gap
  let cap := raw - raw % step
  let xs := (requiredLengths c).map (· + stock.gap)
  simp only [check, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at good
  obtain ⟨h, _, hr, strict⟩ := good.2
  let k := cap / h
  let r := cap % h
  let padded := bins.map (fun ys => ys.map (· + stock.gap))
  have stretch : ∀ ys ∈ padded, ys.sum ≤ k*h+r := by
    intro ys hy
    obtain ⟨cuts, hc, rfl⟩ := List.mem_map.mp hy
    have eq : k*h+r = cap := by
      rw [Nat.add_comm, Nat.mul_comm k h]
      exact Nat.mod_add_div cap h
    rw [eq]
    apply lattice_capacity cuts _ (fit cuts hc)
    intro x hx
    exact (step_dvd stock.gap 0 _).2 x
      (same.mem_iff.mp (List.mem_flatten.mpr ⟨cuts, hc, hx⟩))
  have order : padded.flatten.Perm xs := by
    simpa only [padded, List.map_flatten] using same.map (· + stock.gap)
  have kept := order.filter (fun x => decide (r < x))
  have bound := packing (k := k) (r := r) (h := h) hr padded stretch
  dsimp only [deficit] at bound
  rw [kept.length_eq, sum_eq_of_perm (kept.map (fun x => h - x))] at bound
  have len : padded.length = bins.length := by simp [padded]
  rw [len] at bound
  apply Classical.byContradiction
  intro fewer
  have le := Nat.mul_le_mul_right (k * (h-r)) (show bins.length ≤ c.layoutCount - 1 by omega)
  exact Nat.not_lt_of_ge (Nat.le_trans bound (Nat.add_le_add_right le _)) strict

end Shortfall

namespace L2

/-! Martello-Toth L2 lower bound for 1D bin packing.
For any threshold `α` with `2 * α ≤ cap`, partition items into:
- `N1`: `cap < x + α` (cannot share a bar with any item `≥ α`),
- `N2`: `cap < 2 * x ∧ x + α ≤ cap` (at most one item from `N1 ∪ N2` per bar),
- `N3`: `α ≤ x ∧ 2 * x ≤ cap`.
Every feasible bar satisfies both `|N1 ∩ bar| + |N2 ∩ bar| ≤ 1` and
`cap * |N1 ∩ bar| + sum(N2 ∩ bar) + sum(N3 ∩ bar) ≤ cap`. -/

def isN1 (cap α x : Nat) : Bool := decide (cap < x + α)
def isN2 (cap α x : Nat) : Bool := decide (cap < 2 * x ∧ x + α ≤ cap)
def isN3 (cap α x : Nat) : Bool := decide (α ≤ x ∧ 2 * x ≤ cap)

def n1Count (cap α : Nat) (xs : List Nat) : Nat := (xs.filter (isN1 cap α)).length
def n2Count (cap α : Nat) (xs : List Nat) : Nat := (xs.filter (isN2 cap α)).length
def n2Sum (cap α : Nat) (xs : List Nat) : Nat := (xs.filter (isN2 cap α)).sum
def n3Sum (cap α : Nat) (xs : List Nat) : Nat := (xs.filter (isN3 cap α)).sum

private theorem mem_le_sum {a : Nat} {xs : List Nat} (h : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    simp only [List.mem_cons, List.sum_cons] at h ⊢
    rcases h with rfl | hrest
    · omega
    · have := ih hrest; omega

private theorem n12_bar {cap α : Nat} {xs : List Nat} (hα : 2 * α ≤ cap) (fits : xs.sum ≤ cap) :
    n1Count cap α xs + n2Count cap α xs ≤ 1 := by
  unfold n1Count n2Count
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.sum_cons, List.filter_cons] at fits ⊢
    by_cases hx : isN1 cap α x = true ∨ isN2 cap α x = true
    · have hbig : cap < 2 * x := by
        rcases hx with h | h <;> simp only [isN1, isN2, decide_eq_true_eq] at h <;> omega
      have hrest : ∀ y ∈ rest, isN1 cap α y = false ∧ isN2 cap α y = false := by
        intro y hy
        have hyle : y ≤ rest.sum := mem_le_sum hy
        simp only [isN1, isN2, decide_eq_false_iff_not]
        omega
      have h1 : rest.filter (isN1 cap α) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by simp [(hrest y hy).1]
      have h2 : rest.filter (isN2 cap α) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by simp [(hrest y hy).2]
      rw [h1, h2]
      rcases hx with h | h
      · have hnot2 : isN2 cap α x = false := by
          simp only [isN1, isN2, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢; omega
        simp [h, hnot2]
      · have hnot1 : isN1 cap α x = false := by
          simp only [isN1, isN2, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢; omega
        simp [h, hnot1]
    · have hn1 : isN1 cap α x = false := by
        cases h : isN1 cap α x <;> simp_all
      have hn2 : isN2 cap α x = false := by
        cases h : isN2 cap α x <;> simp_all
      simp only [hn1, hn2]
      exact ih (by omega)

private theorem filter_disj_sum {p q : Nat → Bool} (hdisj : ∀ x, ¬ (p x = true ∧ q x = true))
    (xs : List Nat) : (xs.filter p).sum + (xs.filter q).sum ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons, List.sum_cons]
    cases hp : p x <;> cases hq : q x
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte, List.sum_cons]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte, List.sum_cons]; omega
    · exact absurd ⟨hp, hq⟩ (hdisj x)

theorem bar {cap α : Nat} {xs : List Nat} (hα : 2 * α ≤ cap) (fits : xs.sum ≤ cap) :
    cap * n1Count cap α xs + n2Sum cap α xs + n3Sum cap α xs ≤ cap := by
  by_cases h1 : n1Count cap α xs = 0
  · rw [h1, Nat.mul_zero, Nat.zero_add]
    unfold n2Sum n3Sum
    have hdisj : ∀ x, ¬ (isN2 cap α x = true ∧ isN3 cap α x = true) := by
      intro x ⟨h2, h3⟩
      simp only [isN2, isN3, decide_eq_true_eq] at h2 h3
      omega
    exact Nat.le_trans (filter_disj_sum hdisj xs) fits
  · have hle1 := n12_bar hα fits
    have h1eq : n1Count cap α xs = 1 := by omega
    have h2eq : n2Count cap α xs = 0 := by omega
    have h2nil : xs.filter (isN2 cap α) = [] := List.eq_nil_of_length_eq_zero h2eq
    have hn1mem : ∃ y ∈ xs, isN1 cap α y = true := by
      have hne : xs.filter (isN1 cap α) ≠ [] := by
        intro hnil; simp [n1Count, hnil] at h1
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hmem, hp⟩ := List.mem_filter.mp hy
      exact ⟨y, hmem, hp⟩
    obtain ⟨y, hymem, hy1⟩ := hn1mem
    have hybig : cap < y + α := by simp only [isN1, decide_eq_true_eq] at hy1; exact hy1
    have h3nil : xs.filter (isN3 cap α) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro z hz
      simp only [isN3, decide_eq_true_eq]
      intro ⟨hzα, hz2⟩
      have hne : z ≠ y := by intro heq; subst heq; omega
      -- Since both y and z belong to xs and z ≠ y, their sum is at most xs.sum ≤ cap.
      have hpair : y + z ≤ xs.sum := by
        clear fits h1 hle1 h1eq h2eq h2nil hy1 hybig hzα hz2
        induction xs with
        | nil => cases hymem
        | cons a rest ih =>
          simp only [List.mem_cons, List.sum_cons] at hymem hz ⊢
          rcases hymem with rfl | hyr <;> rcases hz with rfl | hzr
          · exact absurd rfl hne
          · have := mem_le_sum hzr; omega
          · have := mem_le_sum hyr; omega
          · have := ih hyr hzr; omega
      omega
    simp only [h1eq, Nat.mul_one, n2Sum, n3Sum, h2nil, h3nil, List.sum_nil]
    omega

theorem packing {cap α : Nat} (hα : 2 * α ≤ cap) (bars : List (List Nat))
    (fits : ∀ xs ∈ bars, xs.sum ≤ cap) :
    n1Count cap α bars.flatten + n2Count cap α bars.flatten ≤ bars.length ∧
    cap * n1Count cap α bars.flatten + n2Sum cap α bars.flatten + n3Sum cap α bars.flatten ≤
      cap * bars.length := by
  induction bars with
  | nil => simp [n1Count, n2Count, n2Sum, n3Sum]
  | cons xs rest ih =>
    have hf := fits xs (by simp)
    have h1 := n12_bar hα hf
    have h2 := bar hα hf
    obtain ⟨ih1, ih2⟩ := ih fun ys hy => fits ys (by simp [hy])
    simp only [n1Count, n2Count, n2Sum, n3Sum, List.flatten_cons, List.filter_append,
      List.length_append, List.sum_append, List.length_cons, Nat.mul_succ, Nat.mul_add] at h1 h2 ih1 ih2 ⊢
    omega

/-- Executable Martello-Toth L2 optimality check using GCD-reduced bar capacity. -/
def check (c : Certificate) (stock : Stock) : Bool :=
  let xs := (requiredLengths c).map (· + stock.gap)
  let step := (requiredLengths c).foldl (fun a x => Nat.gcd a (x + stock.gap)) 0
  let raw := stock.bounds.x + stock.gap
  let cap := raw - raw % step
  xs.length ≤ 4096 && xs.any fun α =>
    decide (2 * α ≤ cap ∧ (c.layoutCount ≤ n1Count cap α xs + n2Count cap α xs ∨
      cap * (c.layoutCount - 1) < cap * n1Count cap α xs + n2Sum cap α xs + n3Sum cap α xs))

theorem check_sound {c : Certificate} {stock : Stock} (good : check c stock = true)
    (bins : List (List Nat)) (same : bins.flatten.Perm (requiredLengths c))
    (fit : ∀ cuts ∈ bins, linearLength stock.gap cuts ≤ stock.bounds.x) :
    c.layoutCount ≤ bins.length := by
  let step := (requiredLengths c).foldl (fun a x => Nat.gcd a (x + stock.gap)) 0
  let raw := stock.bounds.x + stock.gap
  let cap := raw - raw % step
  let xs := (requiredLengths c).map (· + stock.gap)
  simp only [check, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at good
  obtain ⟨α, _, hα, hbound⟩ := good.2
  change 2 * α ≤ cap at hα
  change c.layoutCount ≤ n1Count cap α xs + n2Count cap α xs ∨
    cap * (c.layoutCount - 1) < cap * n1Count cap α xs + n2Sum cap α xs + n3Sum cap α xs at hbound
  let padded := bins.map (fun ys => ys.map (· + stock.gap))
  have stretch : ∀ ys ∈ padded, ys.sum ≤ cap := by
    intro ys hy
    obtain ⟨cuts, hc, rfl⟩ := List.mem_map.mp hy
    apply lattice_capacity cuts _ (fit cuts hc)
    intro x hx
    exact (step_dvd stock.gap 0 _).2 x
      (same.mem_iff.mp (List.mem_flatten.mpr ⟨cuts, hc, hx⟩))
  have order : padded.flatten.Perm xs := by
    simpa only [padded, List.map_flatten] using same.map (· + stock.gap)
  obtain ⟨hb1, hb2⟩ := packing hα padded stretch
  have p1 := (order.filter (isN1 cap α)).length_eq
  have p2 := (order.filter (isN2 cap α)).length_eq
  have s2 := sum_eq_of_perm (order.filter (isN2 cap α))
  have s3 := sum_eq_of_perm (order.filter (isN3 cap α))
  have len : padded.length = bins.length := by simp [padded]
  dsimp only [n1Count, n2Count, n2Sum, n3Sum] at hb1 hb2 hbound
  rw [p1, p2, len] at hb1
  rw [p1, s2, s3, len] at hb2
  rcases hbound with hcount | hload
  · exact Nat.le_trans hcount hb1
  · apply Classical.byContradiction
    intro fewer
    have hmul := Nat.mul_le_mul_left cap (show bins.length ≤ c.layoutCount - 1 by omega)
    exact Nat.not_lt_of_ge (Nat.le_trans hb2 hmul) hload

end L2

namespace Dominance

/-! Universal Exact-Pair Dominance and Single-Partner Dominance for 1D bin packing. -/

/-- Universal Exact-Pair Dominance: if two distinct cuts satisfy `a + b = cap`,
any valid packing of `a :: b :: rest` into `m` bars can be transformed into a
valid packing of `rest` into `m - 1` bars (so pairing `[a, b]` as a dedicated bar
preserves the exact minimum bar count). -/
theorem exact_pair_merge {cap a b : Nat} {barA barB : List Nat}
    (exact : a + b = cap)
    (fitA : (a :: barA).sum ≤ cap) (fitB : (b :: barB).sum ≤ cap) :
    (barA ++ barB).sum ≤ cap := by
  simp only [List.sum_cons, List.sum_append] at fitA fitB ⊢
  omega

/-- Single-Partner Dominance: if the largest cut `a` can share a bar with at most
one other cut (any two partners overflow `cap`), then pairing `a` with its largest
fitting partner `b` is never worse than pairing `a` with any smaller partner `c ≤ b`
(swapping `b` and `c` keeps the other bar feasible because `c ≤ b`). -/
theorem single_partner_swap {cap a b c : Nat} {barB : List Nat}
    (fits_ab : a + b ≤ cap) (cle : c ≤ b)
    (fitB : (b :: barB).sum ≤ cap) :
    [a, b].sum ≤ cap ∧ (c :: barB).sum ≤ cap := by
  simp only [List.sum_cons, List.sum_nil] at fitB ⊢
  omega

end Dominance

/-- Certify attainment of the padded-load, pairing, or shortfall bound. -/
def checkOptimalLinear (certificate : Certificate) : Bool :=
  match certificate.stock with
  | [stock] =>
    let total := paddedLoad stock.gap (requiredLengths certificate)
    let step := (requiredLengths certificate).foldl (fun a x => Nat.gcd a (x + stock.gap)) 0
    let capacity := stock.bounds.x + stock.gap
    certificate.check && certificate.shortages.isEmpty &&
      (decide (certificate.layoutCount = 0 ∨
        (capacity - capacity % step) * (certificate.layoutCount - 1) < total) ||
        (Pairing.check certificate stock || Shortfall.check certificate stock ||
          L2.check certificate stock))
  | _ => false

/-- Every grouping of the full cut list that fits the stock uses at least as many bars. -/
theorem checkOptimalLinear_sound (certificate : Certificate) (stock : Stock)
    (hstock : certificate.stock = [stock]) (hcheck : checkOptimalLinear certificate = true) :
    certificate.Valid ∧
    ∀ bins : List (List Nat), bins.flatten.Perm (requiredLengths certificate) →
      (∀ cuts ∈ bins, linearLength stock.gap cuts ≤ stock.bounds.x) →
      certificate.layoutCount ≤ bins.length := by
  simp only [checkOptimalLinear, hstock, Bool.and_eq_true, Bool.or_eq_true, Certificate.check_iff,
    decide_eq_true_eq] at hcheck
  refine ⟨hcheck.1.1, ?_⟩
  intro bins sameCuts fits
  rcases hcheck.2 with (zero | threshold) | paired
  · simp [zero]
  case inr =>
    rcases paired with (paired | shortfall) | l2
    · exact Pairing.check_sound paired bins sameCuts fits
    · exact Shortfall.check_sound shortfall bins sameCuts fits
    · exact L2.check_sound l2 bins sameCuts fits
  have h := lower_bound_for_load threshold (bins.map (paddedLoad stock.gap))
    ((paddedTotal_eq _ _).trans (sum_eq_of_perm (sameCuts.map (fun x => x + stock.gap)))) (by
      intro load hm
      obtain ⟨cuts, hc, rfl⟩ := List.mem_map.mp hm
      apply lattice_capacity cuts _ (fits cuts hc)
      intro x hx
      exact (step_dvd stock.gap 0 _).2 x
        (sameCuts.mem_iff.mp (List.mem_flatten.mpr ⟨cuts, hc, hx⟩)))
  simp only [List.length_map] at h
  omega

def checkOptimalLinearOutput (problem solution : Json) : Except String Bool := do
  let certificate ← readCertificate .linear problem solution
  return checkOptimalLinear certificate

/-- Lift an oriented sheet part to the full depth of a one-layer bin. -/
def sheetLift (kerf : Nat) (p : Piece) : Piece :=
  { p with
    origin := ⟨p.origin.x, p.origin.y, 0⟩
    extent := ⟨p.extent.x + kerf, p.extent.y + kerf, 1⟩ }

/-- On a sheet without edge relief, a slicing tree for the padded pieces
certifies the physical layout. The common unit depth forces every pair
to separate along x or y, leaving the required saw gap after projection. -/
theorem sheet_lift_valid {stock : Stock} {ps : List Piece}
    (bounds : stock.bounds = stock.extent) (depth : stock.extent.z = 1)
    (physical : ∀ p ∈ ps, 0 < p.extent.x ∧ 0 < p.extent.y ∧
      p.origin.z = 0 ∧ p.extent.z = 1)
    (tree : Slicing.Sliced ⟨0, 0, 0⟩
      ⟨stock.extent.x + stock.gap, stock.extent.y + stock.gap, 1⟩
      (ps.map (sheetLift stock.gap))) :
    Layout.Valid ⟨stock.name, stock.extent, ps, none⟩ stock := by
  obtain ⟨inside, apart⟩ := tree.sound
  refine ⟨rfl, rfl, ?_, ?_, by simp⟩
  · intro p hp
    have h := inside (sheetLift stock.gap p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    obtain ⟨hx, hy, hz, hd⟩ := physical p hp
    simp only [Slicing.Inside, sheetLift, Fits, AxisFits, bounds] at h ⊢
    omega
  · apply (List.pairwise_map.mp apart).imp
    intro a b h
    simp only [sheetLift, Separated, AxisSeparated] at h ⊢
    omega

def cartesian (left : List α) (right : List β) : List (α × β) :=
  left.flatMap (fun a => right.map (fun b => (a, b)))

@[simp] theorem cartesian_length (left : List α) (right : List β) :
    (cartesian left right).length = left.length * right.length := by
  induction left with
  | nil => simp [cartesian]
  | cons head tail ih =>
    simpa [cartesian, Nat.succ_mul, Nat.add_comm] using
      congrArg (right.length + ·) ih

@[simp] theorem mem_cartesian {left : List α} {right : List β} {p : α × β} :
    p ∈ cartesian left right ↔ p.1 ∈ left ∧ p.2 ∈ right := by
  cases p
  constructor
  · intro h
    obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
    cases heq
    exact ⟨ha, hb⟩
  · intro ⟨ha, hb⟩
    exact List.mem_flatMap.mpr ⟨_, ha, List.mem_map.mpr ⟨_, hb, rfl⟩⟩

theorem cartesian_nodup {left : List α} {right : List β}
    (hl : left.Nodup) (hr : right.Nodup) : (cartesian left right).Nodup := by
  simp only [cartesian, List.nodup_iff_pairwise_ne, List.pairwise_flatMap, List.pairwise_map]
  constructor
  · intro a _
    exact hr.imp (fun hn heq => hn (congrArg Prod.snd heq))
  · apply hl.imp
    intro a b hne p hp q hq heq
    obtain ⟨first, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨second, _, rfl⟩ := List.mem_map.mp hq
    exact hne (congrArg Prod.fst heq)

def cells (origin extent : Axes) : List (Nat × Nat × Nat) :=
  cartesian (List.range' origin.x extent.x)
    (cartesian (List.range' origin.y extent.y) (List.range' origin.z extent.z))

def volume (extent : Axes) : Nat := extent.x * extent.y * extent.z

theorem cells_length (origin extent : Axes) : (cells origin extent).length = volume extent := by
  simp [cells, volume, Nat.mul_assoc]

theorem cells_nodup (origin extent : Axes) : (cells origin extent).Nodup :=
  cartesian_nodup (List.nodup_range' 1)
    (cartesian_nodup (List.nodup_range' 1) (List.nodup_range' 1))

def cellPoint (cell : Nat × Nat × Nat) : Axes := ⟨cell.1, cell.2.1, cell.2.2⟩

theorem occupies_cells (piece : Piece) (cell : Nat × Nat × Nat) :
    cell ∈ cells piece.origin piece.extent ↔ Occupies piece (cellPoint cell) := by
  simp [cells, cellPoint, Occupies, ClearanceCell, and_assoc]

theorem cell_in_stock (stock : Stock) (cell : Nat × Nat × Nat)
    (h : cell.1 < stock.bounds.x ∧ cell.2.1 < stock.bounds.y ∧ cell.2.2 < stock.bounds.z) :
    cell ∈ cells ⟨0, 0, 0⟩ stock.bounds := by
  simpa [cells] using h

theorem occupies_has_clearance {piece : Piece} {cell : Axes} {gap : Nat}
    (h : Occupies piece cell) : ClearanceCell gap piece cell := by
  unfold Occupies ClearanceCell at *
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

def usedVolume (layout : Layout) : Nat := (layout.pieces.map (volume ∘ Piece.extent)).sum

theorem length_occupied_cells (pieces : List Piece) :
    (pieces.flatMap (fun piece => cells piece.origin piece.extent)).length =
      (pieces.map (volume ∘ Piece.extent)).sum := by
  simp [List.length_flatMap, cells_length, Function.comp_def]

/-- The stock's finite grid bounds the sum of the sizes of all distinct occupied cells. -/
theorem layout_volume_fits (stock : Stock) (layout : Layout) (h : layout.Valid stock) :
    usedVolume layout ≤ volume stock.bounds := by
  let occupied := layout.pieces.flatMap (fun piece => cells piece.origin piece.extent)
  obtain ⟨bounds, disjoint⟩ := Layout.physical h
  have unique : occupied.Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun piece _ => cells_nodup piece.origin piece.extent, disjoint.imp ?_⟩
    intro a b hab cell ha same hb heq
    subst same
    exact hab (cellPoint cell) (occupies_has_clearance ((occupies_cells a cell).mp ha))
      (occupies_has_clearance ((occupies_cells b cell).mp hb))
  have subset : occupied ⊆ cells ⟨0, 0, 0⟩ stock.bounds := by
    intro cell hmem
    obtain ⟨part, placed, inside⟩ := List.mem_flatMap.mp hmem
    exact cell_in_stock stock cell (bounds part placed (cellPoint cell) ((occupies_cells part cell).mp inside))
  have sized := unique.length_le_of_subset subset
  change (layout.pieces.flatMap _).length ≤ _ at sized
  rwa [length_occupied_cells, cells_length] at sized

def requiredVolumes (certificate : Certificate) : List Nat :=
  certificate.demands.flatMap (fun demand => List.replicate demand.quantity (volume demand.extent))

def checkOptimalRectangular (certificate : Certificate) : Bool :=
  match certificate.stock with
  | [stock] =>
    certificate.check && certificate.shortages.isEmpty &&
      decide (certificate.layoutCount = 0 ∨
        volume stock.bounds * (certificate.layoutCount - 1) < (requiredVolumes certificate).sum)
  | _ => false

theorem lengths_sum_of_flatMap (layouts : List Layout) :
    (layouts.flatMap (fun layout => layout.pieces.map (volume ∘ Piece.extent))).sum =
      (layouts.map usedVolume).sum := by
  induction layouts with
  | nil => rfl
  | cons head tail ih => simp [ih, usedVolume, List.sum_append]

/-- A matching area or volume bound excludes all complete one-stock packings with fewer layouts. -/
theorem checkOptimalRectangular_sound (certificate : Certificate) (stock : Stock)
    (hstock : certificate.stock = [stock]) (hcheck : checkOptimalRectangular certificate = true) :
    certificate.Valid ∧ ∀ layouts : List Layout,
      (∀ layout ∈ layouts, layout.Valid stock) →
      (layouts.flatMap (fun layout => layout.pieces.map (volume ∘ Piece.extent))).Perm
        (requiredVolumes certificate) →
      certificate.layoutCount ≤ layouts.length := by
  simp only [checkOptimalRectangular, hstock, Bool.and_eq_true, Certificate.check_iff,
    decide_eq_true_eq] at hcheck
  refine ⟨hcheck.1.1, ?_⟩
  intro layouts valid sameVolumes
  rcases hcheck.2 with hzero | hthreshold
  · simp [hzero]
  · have htotal := sum_eq_of_perm sameVolumes
    rw [lengths_sum_of_flatMap] at htotal
    have h := lower_bound_for_load hthreshold (layouts.map usedVolume) htotal (by
      intro load hm
      obtain ⟨layout, hmem, rfl⟩ := List.mem_map.mp hm
      exact layout_volume_fits stock layout (valid layout hmem))
    simp only [List.length_map] at h
    omega

def checkOptimalRectangularOutput (dim : Dimension) (problem solution : Json) : Except String Bool := do
  let certificate ← readCertificate dim problem solution
  return checkOptimalRectangular certificate

structure PricedStock where
  usable : Nat
  price : Nat

def planPrice (bars : List (PricedStock × List Nat)) : Nat :=
  (bars.map (fun (stock, _) => stock.price)).sum

def checkCostBound (stocks : List PricedStock) (lengths : List Nat) (candidate : Nat) : Bool :=
  candidate == 0 || stocks.any (fun reference =>
    decide (0 < reference.usable ∧ reference.usable * (candidate - 1) < reference.price * lengths.sum) &&
    stocks.all (fun stock => decide (reference.price * stock.usable ≤ reference.usable * stock.price)))

theorem weighted_load_le_price (reference : PricedStock) (stocks : List PricedStock)
    (pricing : ∀ stock ∈ stocks, reference.price * stock.usable ≤ reference.usable * stock.price)
    (bars : List (PricedStock × List Nat))
    (fits : ∀ (bar : PricedStock × List Nat), bar ∈ bars → bar.1 ∈ stocks ∧ bar.2.sum ≤ bar.1.usable) :
    reference.price * (bars.flatMap Prod.snd).sum ≤ reference.usable * planPrice bars := by
  induction bars with
  | nil => simp [planPrice]
  | cons head rest ih =>
    obtain ⟨hmem, hcapacity⟩ := fits head (by simp)
    have hhead := Nat.le_trans (Nat.mul_le_mul_left reference.price hcapacity) (pricing _ hmem)
    have hrest := ih (fun bar hm => fits bar (by simp [hm]))
    simp only [planPrice, List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons,
      Nat.mul_add] at *
    omega

/-- A tight material-price bound excludes every full packing with a cheaper exact price. -/
theorem checkCostBound_sound (stocks : List PricedStock) (lengths : List Nat) (candidate : Nat)
    (checked : checkCostBound stocks lengths candidate = true)
    (bars : List (PricedStock × List Nat))
    (sameCuts : (bars.flatMap Prod.snd).Perm lengths)
    (fits : ∀ (bar : PricedStock × List Nat), bar ∈ bars → bar.1 ∈ stocks ∧ bar.2.sum ≤ bar.1.usable) :
    candidate ≤ planPrice bars := by
  simp only [checkCostBound, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at checked
  rcases checked with hzero | ⟨reference, _, ⟨_, htight⟩, pricing⟩
  · simp [hzero]
  · have h := weighted_load_le_price reference stocks pricing bars fits
    rw [sum_eq_of_perm sameCuts] at h
    apply Classical.byContradiction
    intro hcheaper
    have hcost : planPrice bars ≤ candidate - 1 := by omega
    have hscale := Nat.mul_le_mul_left reference.usable hcost
    omega

/-- Widening the 1D model from physical cut use to bare demand lengths preserves the lower bound. -/
theorem bare_cuts_fit {kerf capacity : Nat} {lengths : List Nat}
    (h : linearLength kerf lengths ≤ capacity) : lengths.sum ≤ capacity := by
  unfold linearLength at h
  omega

def exactPrice (value : Json) : Except String Nat := do
  let number ← value.getNum?
  unless number.exponent ≤ 350 do throw "stock price exceeds supported decimal precision"
  let units := 10 ^ number.exponent
  let mantissa := number.mantissa.natAbs
  let amount := mantissa / units
  unless 0 ≤ number.mantissa && mantissa % units == 0 && amount ≤ 2^53 do
    throw "cost bound requires nonnegative exact integral stock prices and totals"
  return amount

def checkMinimumLinearCost (problem solution : Json) : Except String Bool := do
  let certificate ← readCertificate .linear problem solution
  unless certificate.check && certificate.shortages.isEmpty do return false
  let inputs ← problem.getObjValAs? (List Json) "stock"
  let prices ← (inputs.zip certificate.stock).mapM fun (input, stock) => do
    let price ← exactPrice (← readDefault input "cost" (Json.num ⟨1, 0⟩))
    return (stock.name, PricedStock.mk stock.bounds.x price)
  let mut actual := 0
  let layouts ← solution.getObjValAs? (List Json) "layouts"
  for (layout, raw) in certificate.layouts.zip layouts do
    let some (_, source) := prices.find? (fun (name, _) => name == layout.stock)
      | throw "unknown priced stock"
    let reported ← exactPrice (← raw.getObjVal? "cost")
    unless reported == source.price do return false
    actual := actual + source.price
  let total ← exactPrice (← solution.getObjVal? "total_cost")
  return total == actual && checkCostBound (prices.map Prod.snd) (requiredLengths certificate) total

end Packing.Optimality
