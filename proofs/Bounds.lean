import Optimality
import Conditional

set_option warningAsError true

namespace Packing.Bounds

open Lean Optimality

inductive AxisScale where
  | identity
  | floor (divisor : Nat)
  | threshold (k : Nat)
  | conditional (mask : Nat)
  | feketeSchepers (k : Nat)
  | sheetFS (k : Nat)
  deriving DecidableEq

instance : BEq AxisScale := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq AxisScale where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

def applyThreshold (k capacity length : Nat) : Nat :=
  if length < k then 0 else if capacity - k < length then capacity else length

/-- Fekete and Schepers' u^(k), in integer units with denominator k * capacity.
At a division point the normalized length stays unchanged. -/
def applyFS (k capacity x : Nat) : Nat :=
  if (k + 1) * x % capacity = 0 then k * x else capacity * ((k + 1) * x / capacity)

/-- The nine rows share Rust's denominator 840 * capacity, with k = 0
standing for the original length. All positive k in the table divide 840. -/
def commonFS (k capacity x : Nat) : Nat :=
  if k = 0 ∨ (k + 1) * x % capacity = 0 then 840 * x
  else 840 / k * (capacity * ((k + 1) * x / capacity))

def AxisScale.apply (scale : AxisScale) (capacity length : Nat) : Nat :=
  match scale with
  | .identity => length
  | .floor q => length / q
  | .threshold k => applyThreshold k capacity length
  | .conditional m => Conditional.scale m capacity length
  | .feketeSchepers k => commonFS k capacity length
  | .sheetFS k => applyFS k capacity length

def ChainPreserving (capacity : Nat) (f : Nat → Nat) : Prop :=
  ∀ xs : List Nat, xs.sum ≤ capacity → (xs.map f).sum ≤ f capacity

private theorem sum_map_le {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem floor_preserves_chain {q C : Nat} (hq : 0 < q) (xs : List Nat)
    (h : xs.sum ≤ C) : (xs.map (· / q)).sum ≤ C / q := by
  apply (Nat.le_div_iff_mul_le hq).mpr
  apply Nat.le_trans _ h
  clear h C
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self x q) ih

private theorem sum_at_least_member {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ xs.sum := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem h
  simp only [List.sum_append, List.sum_cons]
  omega

private theorem threshold_short_sum {k C : Nat} (xs : List Nat) (h : xs.sum < k) :
    (xs.map (applyThreshold k C)).sum = 0 := by
  apply List.sum_eq_zero_iff_forall_eq_nat.mpr
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact ite_eq_left (Nat.lt_of_le_of_lt (sum_at_least_member hx) h)

theorem threshold_preserves_chain {k C : Nat} (hk : 0 < k) (hhalf : 2 * k ≤ C)
    (xs : List Nat) (h : xs.sum ≤ C) : (xs.map (applyThreshold k C)).sum ≤ C := by
  by_cases long : ∃ x ∈ xs, C - k < x
  · obtain ⟨x, hx, hlong⟩ := long
    obtain ⟨left, right, rfl⟩ := List.append_of_mem hx
    simp only [List.sum_append, List.sum_cons] at h
    simp [threshold_short_sum left (by omega : left.sum < k),
      threshold_short_sum right (by omega : right.sum < k),
      applyThreshold, show ¬ x < k by omega, hlong]
  · apply Nat.le_trans (sum_map_le (g := id) ?_) (by simpa using h)
    intro x hx
    by_cases hsmall : x < k
    · simp [applyThreshold, hsmall]
    · have hshort : ¬ C - k < x := fun hlong => long ⟨x, hx, hlong⟩
      simp [applyThreshold, hsmall, hshort]

private theorem sum_scaled_le (xs : List α) (f g : α → Nat) (c : Nat)
    (h : ∀ x ∈ xs, f x ≤ c * g x) : (xs.map f).sum ≤ c * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-- If the floor quotients consume all k + 1 slots, every remainder vanishes.
In that case the scale is proportional to the original lengths throughout.
Otherwise there are at most k slots, and each charge fits its slot allocation. -/
theorem fs_preserves_chain (k C : Nat) : ChainPreserving C (applyFS k C) := by
  intro xs h
  let q := fun x => (k + 1) * x / C
  let r := fun x => (k + 1) * x % C
  have balance : (xs.map r).sum + C * (xs.map q).sum = (k + 1) * xs.sum := by
    clear h
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx : r x + C * q x = (k + 1) * x := Nat.mod_add_div _ _
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      omega
  have full : applyFS k C C = k * C := by simp [applyFS]
  rw [full]
  by_cases slotsFit : (xs.map q).sum ≤ k
  · rw [Nat.mul_comm k C]
    apply Nat.le_trans (sum_scaled_le xs _ q C ?_) (Nat.mul_le_mul_left C slotsFit)
    intro x _
    unfold applyFS
    split
    · rename_i hx
      have e := Nat.mod_add_div ((k + 1) * x) C
      rw [hx, Nat.zero_add] at e
      exact e.symm ▸ Nat.mul_le_mul_right x (Nat.le_succ k)
    · exact Nat.le_refl _
  · have lower := Nat.mul_le_mul_left C (show k + 1 ≤ (xs.map q).sum by omega)
    have upper := Nat.mul_le_mul_left (k + 1) h
    rw [Nat.mul_comm C (k + 1)] at lower
    have zero := List.sum_eq_zero_iff_forall_eq_nat.mp (show (xs.map r).sum = 0 by omega)
    apply Nat.le_trans (sum_scaled_le xs _ id k ?_) (by simpa using Nat.mul_le_mul_left k h)
    intro x hx
    have exactDiv : (k + 1) * x % C = 0 := zero _ (List.mem_map_of_mem hx)
    simp [applyFS, exactDiv]

/-- The 2D table uses the unnormalized FS scale with k at most six. -/
theorem sheet_scale_bounds {x C k q t : Nat} (hx : x ≤ C) (hk : k ≤ 6) :
    x ≤ 6 * C ∧ x / q ≤ 6 * C ∧ applyThreshold t C x ≤ 6 * C ∧ applyFS k C x ≤ 6 * C := by
  have fs := fs_preserves_chain k C [x] (by simpa using hx)
  rw [show applyFS k C C = k * C by simp [applyFS]] at fs
  refine ⟨by omega, Nat.le_trans (Nat.div_le_self _ _) (by omega), ?_, ?_⟩
  · unfold applyThreshold
    split
    · exact Nat.zero_le _
    · split <;> omega
  · exact Nat.le_trans (by simpa using fs) (Nat.mul_le_mul_right C hk)

/-- The unrestricted fast portfolio returns its first complete layout at
the lower bound. Otherwise both the bound and the prices remain observable. -/
def finishSeed (seed : α) (improve : Nat → List Nat → α) (missing count lower : Nat)
    (prices : List Nat) : α :=
  if missing = 0 ∧ count ≤ lower then seed else improve lower prices

/-- If the first layout already meets the area bound, omitting the scale
table preserves the entire result for any subsequent search and tie-breaks. -/
theorem defer_sheet_prices (seed : α) (improve : Nat → List Nat → α)
    (missing count area geometric : Nat) (prices : List Nat) :
    let done := missing = 0 ∧ count ≤ area
    finishSeed seed improve missing count (if done then area else max area geometric)
      (if done then [] else prices) =
    finishSeed seed improve missing count (max area geometric) prices := by
  by_cases done : missing = 0 ∧ count ≤ area
  · have stronger := Nat.le_trans done.2 (Nat.le_max_left area geometric)
    simp [finishSeed, done.1, done.2, stronger]
  · simp only [ite_eq_right done]

private def slots : List Nat := List.range' 1 8

private def fsScales : List AxisScale := (0 :: slots).map AxisScale.feketeSchepers

theorem common_fs_preserves_chain {C : Nat} {s : AxisScale} (hs : s ∈ fsScales) :
    ChainPreserving C (s.apply C) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs
  intro xs h
  change (xs.map (commonFS k C)).sum ≤ commonFS k C C
  rcases List.mem_cons.mp hk with rfl | hk
  · apply Nat.le_trans (sum_scaled_le xs _ id 840 ?_)
    · simpa [commonFS] using Nat.mul_le_mul_left 840 h
    · intro x _
      simp [commonFS]
  · have table : slots.all (fun i => decide (i ≠ 0 ∧ i ∣ 840)) := by decide
    obtain ⟨hne, hdvd⟩ := of_decide_eq_true (List.all_eq_true.mp table k hk)
    have row (x : Nat) : commonFS k C x = 840 / k * applyFS k C x := by
      simp only [commonFS, hne, false_or, applyFS]
      split
      · rw [← Nat.mul_assoc, Nat.div_mul_cancel hdvd]
      · rfl
    rw [row]
    exact Nat.le_trans (sum_scaled_le xs _ (applyFS k C) (840 / k) (fun x _ => Nat.le_of_eq (row x)))
      (Nat.mul_le_mul_left _ (fs_preserves_chain k C xs h))

private def slotScales (capacity slot : Nat) : List AxisScale :=
  let k := capacity / (slot + 1)
  if k = 0 then [] else [.floor (k + 1), .threshold k]

/-- Identity followed by the distinct floor and threshold scales Rust generates. -/
def axisScales (capacity : Nat) : List AxisScale :=
  (.identity :: slots.flatMap (slotScales capacity)).eraseDups

theorem scale_preserves_chain {capacity : Nat} {scale : AxisScale}
    (h : scale ∈ axisScales capacity) : ChainPreserving capacity (scale.apply capacity) := by
  rw [axisScales, List.mem_eraseDups, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | ⟨slot, hslot, hs⟩
  · intro xs hx
    change (xs.map id).sum ≤ capacity
    simpa using hx
  · have hslot₁ : 1 ≤ slot := by
      simp [slots, List.mem_range'] at hslot
      omega
    dsimp [slotScales] at hs
    split at hs
    · simp at hs
    · rename_i hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact floor_preserves_chain (Nat.succ_pos _)
      · intro xs hx
        have hprod := Nat.div_mul_le_self capacity (slot + 1)
        have hhalf := Nat.le_trans (Nat.mul_le_mul_left (capacity / (slot + 1))
          (show 2 ≤ slot + 1 by omega)) hprod
        rw [Nat.mul_comm] at hhalf
        have heq : applyThreshold (capacity / (slot + 1)) capacity capacity = capacity := by
          have hdiv := Nat.div_le_self capacity (slot + 1)
          simp [applyThreshold, show ¬ capacity < capacity / (slot + 1) by omega]
        show (xs.map (applyThreshold (capacity / (slot + 1)) capacity)).sum ≤
          applyThreshold (capacity / (slot + 1)) capacity capacity
        rw [heq]
        exact threshold_preserves_chain (by omega) hhalf xs hx

/- The sheet bound samples at most 24 distinct breakpoints. Work with
the sorted list so that the sample is independent of demand order. -/
private def breakpoint (capacity d : Nat) : Nat :=
  if d ≤ capacity / 2 then d else if d < capacity then capacity - d + 1 else 0

private def sampledBreakpoints (capacity : Nat) (sizes : List Nat) : List Nat :=
  let raw := sizes.map (breakpoint capacity)
  let points := ((raw.filter (fun t => decide (0 < t ∧ 2 * t ≤ capacity))).mergeSort).eraseDups
  if 24 < points.length then
    (List.range 24).filterMap (fun i => points[i * points.length / 24]?)
  else points

private theorem sampled_breakpoint_valid {capacity t : Nat} {sizes : List Nat}
    (h : t ∈ sampledBreakpoints capacity sizes) : 0 < t ∧ 2 * t ≤ capacity := by
  let raw := sizes.map (breakpoint capacity)
  let points := ((raw.filter (fun k => decide (0 < k ∧ 2 * k ≤ capacity))).mergeSort).eraseDups
  have mem : t ∈ points := by
    unfold sampledBreakpoints at h
    dsimp only at h
    split at h
    · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h
      obtain ⟨hi', heq⟩ := List.getElem?_eq_some_iff.mp hi
      exact heq ▸ List.getElem_mem hi'
    · exact h
  simp only [points, List.mem_eraseDups, List.mem_mergeSort, List.mem_filter,
    decide_eq_true_eq] at mem
  exact mem.2

/-- Rust uses unnormalized Fekete–Schepers loads for sheets. Add the
six FS rows and the demand-dependent threshold scales after the fixed rows. -/
def enhancedAxisScales (capacity : Nat) (sizes : List Nat) : List AxisScale :=
  (axisScales capacity ++ (List.range' 1 6).map AxisScale.sheetFS ++
    (sampledBreakpoints capacity sizes).map AxisScale.threshold).eraseDups

theorem enhanced_scale_preserves_chain {capacity : Nat} {sizes : List Nat} {s : AxisScale}
    (h : s ∈ enhancedAxisScales capacity sizes) :
    ChainPreserving capacity (s.apply capacity) := by
  simp only [enhancedAxisScales, List.mem_eraseDups, List.mem_append, List.mem_map] at h
  rcases h with (h | ⟨k, _, rfl⟩) | ⟨t, ht, rfl⟩
  · exact scale_preserves_chain h
  · exact fs_preserves_chain k capacity
  · obtain ⟨pos, half⟩ := sampled_breakpoint_valid ht
    intro xs hx
    change (xs.map (applyThreshold t capacity)).sum ≤ applyThreshold t capacity capacity
    have eq : applyThreshold t capacity capacity = capacity := by
      simp [applyThreshold, show ¬ capacity < t by omega]
    rw [eq]
    exact threshold_preserves_chain pos half xs hx

private def predecessors (pieces : List Piece) (start size : Piece → Nat) (t : Nat) :
    List Piece :=
  pieces.filter (fun p => decide (0 < size p ∧ start p + size p ≤ t))

/-- The longest transformed path ending immediately before the original coordinate `t`.
Every original positive-length predecessor starts strictly before `t`. -/
def compactedStart (pieces : List Piece) (start size : Piece → Nat) (f : Nat → Nat)
    (t : Nat) : Nat :=
  (((predecessors pieces start size t).attach.map fun p =>
    compactedStart pieces start size f (start p.val) + f (size p.val)).max?).getD 0
termination_by t
decreasing_by
  have hp := (List.mem_filter.mp p.property).2
  simp only [decide_eq_true_eq] at hp
  omega

private theorem compactedStart_precedence {pieces : List Piece} {start size : Piece → Nat}
    {f : Nat → Nat} {p : Piece} {t : Nat} (hp : p ∈ pieces)
    (hsize : 0 < size p) (hedge : start p + size p ≤ t) :
    compactedStart pieces start size f (start p) + f (size p) ≤
      compactedStart pieces start size f t := by
  conv => rhs; rw [compactedStart.eq_def]
  apply List.le_max?_getD_of_mem
  have hmem : p ∈ predecessors pieces start size t :=
    List.mem_filter.mpr ⟨hp, by simp [hsize, hedge]⟩
  exact List.mem_map.mpr ⟨⟨p, hmem⟩, List.mem_attach .., rfl⟩

private theorem compactedStart_path (pieces : List Piece) (start size : Piece → Nat)
    (f : Nat → Nat) (t : Nat) :
    ∃ xs : List Nat, xs.sum ≤ t ∧ (xs.map f).sum = compactedStart pieces start size f t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rw [compactedStart.eq_def]
    cases hmax : (List.map (fun p => compactedStart pieces start size f (start p.val) +
        f (size p.val)) (predecessors pieces start size t).attach).max? with
    | some value =>
      obtain ⟨p, _, heq⟩ := List.mem_map.mp (List.max?_mem hmax)
      have hp := (List.mem_filter.mp p.property).2
      simp only [decide_eq_true_eq] at hp
      obtain ⟨xs, hsum, hpath⟩ := ih (start p.val) (by omega)
      refine ⟨xs ++ [size p.val], ?_, ?_⟩
      · simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
        omega
      · simpa [List.map_append, List.sum_append, hpath] using heq
    | none => exact ⟨[], Nat.zero_le _, rfl⟩

private theorem compacted_axis_fits {capacity : Nat} {f : Nat → Nat}
    (hf : ChainPreserving capacity f) (pieces : List Piece) (start size : Piece → Nat)
    (p : Piece) (h : start p + size p ≤ capacity) :
    compactedStart pieces start size f (start p) + f (size p) ≤ f capacity := by
  obtain ⟨xs, hsum, hpath⟩ := compactedStart_path pieces start size f (start p)
  have hchain := hf (xs ++ [size p]) (by
    simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega)
  simpa [List.map_append, List.sum_append, hpath] using hchain

def transform (fx fy fz : Nat → Nat) (extent : Axes) : Axes :=
  ⟨fx extent.x, fy extent.y, fz extent.z⟩

/-- Preserve the order of the input pieces while compacting each axis independently. -/
def compactPiece (pieces : List Piece) (fx fy fz : Nat → Nat) (p : Piece) : Piece :=
  { p with
    origin :=
      ⟨compactedStart pieces (·.origin.x) (·.extent.x) fx p.origin.x,
       compactedStart pieces (·.origin.y) (·.extent.y) fy p.origin.y,
       compactedStart pieces (·.origin.z) (·.extent.z) fz p.origin.z⟩
    extent := transform fx fy fz p.extent }

def Inside (capacity : Axes) (p : Piece) : Prop :=
  p.origin.x + p.extent.x ≤ capacity.x ∧
  p.origin.y + p.extent.y ≤ capacity.y ∧
  p.origin.z + p.extent.z ≤ capacity.z

def Positive (extent : Axes) : Prop := 0 < extent.x ∧ 0 < extent.y ∧ 0 < extent.z

private instance (extent : Axes) : Decidable (Positive extent) := by
  unfold Positive
  infer_instance

private theorem forgetting_gap {gap : Nat} {a b : Piece} (h : Separated gap a b) :
    Separated 0 a b := by
  unfold Separated AxisSeparated at *
  rcases h with (h | h) | (h | h) | (h | h)
  · exact Or.inl (Or.inl (by omega))
  · exact Or.inl (Or.inr (by omega))
  · exact Or.inr (Or.inl (Or.inl (by omega)))
  · exact Or.inr (Or.inl (Or.inr (by omega)))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

private theorem compacted_axis_separated {pieces : List Piece}
    {start size : Piece → Nat} {f : Nat → Nat} {a b : Piece}
    (ha : a ∈ pieces) (hb : b ∈ pieces) (hpa : 0 < size a) (hpb : 0 < size b)
    (h : AxisSeparated 0 (start a) (size a) (start b) (size b)) :
    AxisSeparated 0 (compactedStart pieces start size f (start a)) (f (size a))
      (compactedStart pieces start size f (start b)) (f (size b)) := by
  rcases h with h | h
  · exact Or.inl (compactedStart_precedence ha hpa (by simpa using h))
  · exact Or.inr (compactedStart_precedence hb hpb (by simpa using h))

private theorem pairwise_map_of_mem {xs : List α} {r : α → α → Prop}
    {s : β → β → Prop} {f : α → β} (h : xs.Pairwise r)
    (hs : ∀ a ∈ xs, ∀ b ∈ xs, r a b → s (f a) (f b)) : (xs.map f).Pairwise s := by
  rw [List.pairwise_map]
  induction h with
  | nil => exact .nil
  | cons hhead _ ih =>
    exact .cons (fun b hb => hs _ (by simp) b (by simp [hb]) (hhead b hb))
      (ih (fun a ha b hb hab => hs a (by simp [ha]) b (by simp [hb]) hab))

private theorem sum_filter_positive (pieces : List Piece) :
    ((pieces.filter (fun p => decide (Positive p.extent))).map (volume ∘ Piece.extent)).sum =
      (pieces.map (volume ∘ Piece.extent)).sum := by
  induction pieces with
  | nil => rfl
  | cons p pieces ih =>
    by_cases h : Positive p.extent
    · simp [h, ih]
    · have hz : volume p.extent = 0 := by
        unfold Positive at h
        simp [volume, Nat.mul_eq_zero]
        omega
      simp [h, ih, hz]

/-- Zero transformed extents occupy no cells. Apply the existing grid-volume theorem
to the positive-volume subset. -/
private theorem volume_fits_inside (capacity : Axes) (pieces : List Piece)
    (hfit : ∀ p ∈ pieces, Inside capacity p) (hsep : pieces.Pairwise (Separated 0)) :
    (pieces.map (volume ∘ Piece.extent)).sum ≤ volume capacity := by
  let stock : Stock := ⟨"", capacity, capacity, 0, none⟩
  let layout : Layout :=
    ⟨"", capacity, pieces.filter (fun p => decide (Positive p.extent)), none⟩
  have valid : layout.Valid stock := by
    refine ⟨rfl, rfl, ?_, hsep.filter _, by simp [layout]⟩
    intro p hp
    obtain ⟨hm, hpos⟩ := List.mem_filter.mp hp
    simp only [decide_eq_true_eq] at hpos
    obtain ⟨hx, hy, hz⟩ := hfit p hm
    obtain ⟨px, py, pz⟩ := hpos
    change Fits ⟨"", capacity, capacity, 0, none⟩ p
    exact ⟨⟨px, show p.extent.x ≤ capacity.x by omega, hx⟩,
      ⟨py, show p.extent.y ≤ capacity.y by omega, hy⟩,
      ⟨pz, show p.extent.z ≤ capacity.z by omega, hz⟩⟩
  simpa [usedVolume, stock, layout, sum_filter_positive] using layout_volume_fits stock layout valid

/-- Longest-path compaction retains an original separating axis for every pair. -/
theorem transformed_layout_fits_3d (capacity : Axes) (pieces : List Piece)
    (fx fy fz : Nat → Nat)
    (hx : ChainPreserving capacity.x fx) (hy : ChainPreserving capacity.y fy)
    (hz : ChainPreserving capacity.z fz)
    (hfit : ∀ p ∈ pieces, Positive p.extent ∧ Inside capacity p)
    (hsep : pieces.Pairwise (Separated 0)) :
    let compacted := pieces.map (compactPiece pieces fx fy fz)
    (∀ p ∈ compacted, Inside (transform fx fy fz capacity) p) ∧
    compacted.Pairwise (Separated 0) ∧
    (pieces.map (fun p => volume (transform fx fy fz p.extent))).sum ≤
      volume (transform fx fy fz capacity) := by
  dsimp only
  have fits : ∀ p ∈ pieces.map (compactPiece pieces fx fy fz),
      Inside (transform fx fy fz capacity) p := by
    intro p hp
    obtain ⟨source, hm, rfl⟩ := List.mem_map.mp hp
    obtain ⟨_, bx, by', bz⟩ := hfit source hm
    exact ⟨compacted_axis_fits hx _ _ _ _ bx, compacted_axis_fits hy _ _ _ _ by',
      compacted_axis_fits hz _ _ _ _ bz⟩
  have separated := pairwise_map_of_mem (f := compactPiece pieces fx fy fz) hsep
    (s := Separated 0) (by
      intro a ha b hb hab
      obtain ⟨⟨ax, ay, az⟩, _⟩ := hfit a ha
      obtain ⟨⟨bx, by', bz⟩, _⟩ := hfit b hb
      rcases hab with hab | hab | hab
      · exact Or.inl (compacted_axis_separated ha hb ax bx hab)
      · exact Or.inr (Or.inl (compacted_axis_separated ha hb ay by' hab))
      · exact Or.inr (Or.inr (compacted_axis_separated ha hb az bz hab)))
  refine ⟨fits, separated, ?_⟩
  simpa [List.map_map, Function.comp_def, compactPiece] using
    volume_fits_inside _ _ fits separated

/-- A sheet is the unit-depth case. Its transformed load is the sum of transformed areas. -/
theorem transformed_layout_fits_2d (width height : Nat) (pieces : List Piece)
    (fx fy : Nat → Nat) (hx : ChainPreserving width fx) (hy : ChainPreserving height fy)
    (hfit : ∀ p ∈ pieces, Positive p.extent ∧ Inside ⟨width, height, 1⟩ p)
    (hsep : pieces.Pairwise (Separated 0)) :
    let compacted := pieces.map (compactPiece pieces fx fy id)
    (∀ p ∈ compacted, Inside ⟨fx width, fy height, 1⟩ p) ∧
    compacted.Pairwise (Separated 0) ∧
    (pieces.map (fun p => fx p.extent.x * fy p.extent.y)).sum ≤ fx width * fy height := by
  obtain ⟨fits, separated, load⟩ := transformed_layout_fits_3d ⟨width, height, 1⟩ pieces
    fx fy id hx hy (by simp [ChainPreserving]) hfit hsep
  refine ⟨fits, separated, ?_⟩
  apply Nat.le_trans _ (by simpa [volume, transform] using load)
  apply sum_map_le
  intro p hp
  have h := (hfit p hp).1.2.2
  simpa [volume, transform] using Nat.mul_le_mul_left (fx p.extent.x * fy p.extent.y) h

/-- The dimensions and cutting options that affect the 2D bound. -/
structure Sheet2D where
  name : String
  width : Nat
  height : Nat
  quantity : Option Nat := none
  kerf : Nat := 0
  edgeKerfRelief : Bool := false

def Sheet2D.toStock (sheet : Sheet2D) : Stock :=
  let raw : Axes := ⟨sheet.width, sheet.height, 1⟩
  let cap := 2^32 - 1
  let effective :=
    if sheet.edgeKerfRelief then
      ⟨min cap (sheet.width + sheet.kerf), min cap (sheet.height + sheet.kerf), 1⟩
    else raw
  ⟨sheet.name, raw, effective, sheet.kerf, sheet.quantity⟩

structure RectDemand2D where
  name : String
  width : Nat
  height : Nat
  quantity : Nat
  canRotate : Bool := true

def RectDemand2D.toDemand (d : RectDemand2D) : Demand :=
  let raw : Axes := ⟨d.width, d.height, 1⟩
  let quarter := if d.canRotate then
    [("quarter", ⟨d.height, d.width, 1⟩)] else []
  ⟨d.name, raw, d.quantity, ("identity", raw) :: quarter⟩

structure TwoDProblem where
  sheets : List Sheet2D
  demands : List RectDemand2D

structure Bin3D where
  name : String
  extent : Axes
  quantity : Option Nat := none

def Bin3D.toStock (bin : Bin3D) : Stock :=
  ⟨bin.name, bin.extent, bin.extent, 0, bin.quantity⟩

structure BoxDemand3D where
  name : String
  extent : Axes
  quantity : Nat
  rotationMask : Nat := 63

private def BoxDemand3D.rotations (d : BoxDemand3D) : List (String × Axes) :=
  let ⟨x, y, z⟩ := d.extent
  [("xyz", ⟨x, y, z⟩), ("xzy", ⟨x, z, y⟩), ("yxz", ⟨y, x, z⟩),
    ("yzx", ⟨y, z, x⟩), ("zxy", ⟨z, x, y⟩), ("zyx", ⟨z, y, x⟩)]

def BoxDemand3D.toDemand (d : BoxDemand3D) : Demand :=
  ⟨d.name, d.extent, d.quantity,
    (d.rotations.zipIdx.filter (fun (_, bit) => d.rotationMask.testBit bit)).map Prod.fst⟩

structure ThreeDProblem where
  bins : List Bin3D
  demands : List BoxDemand3D

private theorem rect_orientation_volume (d : RectDemand2D) (o : String × Axes)
    (h : o ∈ d.toDemand.orientations) : volume o.2 = volume d.toDemand.extent := by
  dsimp [RectDemand2D.toDemand] at h ⊢
  split at h <;> simp at h
  · rcases h with rfl | rfl <;> simp [volume, Nat.mul_comm]
  · subst o
    rfl

private theorem box_orientation_volume (d : BoxDemand3D) (o : String × Axes)
    (h : o ∈ d.toDemand.orientations) : volume o.2 = volume d.toDemand.extent := by
  obtain ⟨indexed, hm, rfl⟩ := List.mem_map.mp h
  have horientation : indexed.1 ∈ d.rotations := by
    have hzip := (List.mem_filter.mp hm).1
    exact List.fst_mem_of_mem_zipIdx hzip
  simp [BoxDemand3D.rotations] at horientation
  rcases horientation with heq | heq | heq | heq | heq | heq <;>
    rw [heq] <;> simp [BoxDemand3D.toDemand, volume, Nat.mul_left_comm, Nat.mul_comm]

private theorem box_xyz (d : BoxDemand3D) (h : d.rotationMask = 1) :
    d.toDemand.orientations = [("xyz", d.extent)] := by
  cases d with
  | mk name extent quantity mask =>
    change mask = 1 at h
    subst mask
    cases extent
    simp [BoxDemand3D.toDemand, BoxDemand3D.rotations, Nat.testBit]

private def demandCopies (demands : List Demand) : List Demand :=
  demands.flatMap (fun d => List.replicate d.quantity d)

/-- Each placed copy is assigned to its originating demand. Assignment by record
also handles different demands sharing a name, which Rust permits. -/
structure CompletePacking (stocks : List Stock) (demands : List Demand)
    (layouts : List Layout) : Prop where
  validLayout : ∀ layout ∈ layouts, ∃ stock ∈ stocks, layout.Valid stock
  assigned : ∃ copies : List (Demand × Piece),
    (copies.map Prod.fst).Perm (demandCopies demands) ∧
    (copies.map Prod.snd).Perm (layouts.flatMap Layout.pieces) ∧
    ∀ copy ∈ copies, Matches copy.2 copy.1

def TwoDProblem.Complete (problem : TwoDProblem) (layouts : List Layout) : Prop :=
  CompletePacking (problem.sheets.map Sheet2D.toStock)
    (problem.demands.map RectDemand2D.toDemand) layouts

def ThreeDProblem.Complete (problem : ThreeDProblem) (layouts : List Layout) : Prop :=
  CompletePacking (problem.bins.map Bin3D.toStock)
    (problem.demands.map BoxDemand3D.toDemand) layouts

private def weightedLoad (demands : List Demand) (weight : Demand → Nat) : Nat :=
  (demands.map (fun d => weight d * d.quantity)).sum

private theorem weightedLoad_eq (demands : List Demand) (weight : Demand → Nat) :
    weightedLoad demands weight = ((demandCopies demands).map weight).sum := by
  induction demands with
  | nil => rfl
  | cons d ds ih =>
    simp [weightedLoad, demandCopies, List.sum_append, List.sum_replicate_nat, Nat.mul_comm] at *
    exact ih

private theorem sum_of_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h <;> simp_all [Nat.add_left_comm]

private theorem placement_load_le {stocks : List Stock} {demands : List Demand}
    {layouts : List Layout} (h : CompletePacking stocks demands layouts)
    (weight : Demand → Nat) (load : Piece → Nat)
    (hle : ∀ layout ∈ layouts, ∀ p ∈ layout.pieces, ∀ d ∈ demands,
      Matches p d → weight d ≤ load p) :
    weightedLoad demands weight ≤ ((layouts.flatMap Layout.pieces).map load).sum := by
  obtain ⟨copies, hd, hp, hmatch⟩ := h.assigned
  rw [weightedLoad_eq, ← sum_of_perm (hd.map weight), ← sum_of_perm (hp.map load)]
  simp only [List.map_map]
  apply sum_map_le
  intro copy hm
  have demandMem := hd.mem_iff.mp (List.mem_map.mpr ⟨copy, hm, rfl⟩)
  obtain ⟨d, hd, hrep⟩ := List.mem_flatMap.mp demandMem
  have heq := List.eq_of_mem_replicate hrep
  have pieceMem := hp.mem_iff.mp (List.mem_map.mpr ⟨copy, hm, rfl⟩)
  obtain ⟨layout, hl, hpiece⟩ := List.mem_flatMap.mp pieceMem
  exact hle layout hl copy.2 hpiece copy.1 (heq.symm ▸ hd) (hmatch copy hm)

private theorem total_placement_load_le (layouts : List Layout) (load : Piece → Nat)
    (capacity : Nat) (hfit : ∀ layout ∈ layouts, (layout.pieces.map load).sum ≤ capacity) :
    ((layouts.flatMap Layout.pieces).map load).sum ≤ capacity * layouts.length := by
  induction layouts with
  | nil => simp
  | cons layout rest ih =>
    have hfirst := hfit layout (by simp)
    have hrest := ih (fun l hl => hfit l (by simp [hl]))
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons, Nat.mul_succ]
    omega

private def ceilDiv (load capacity : Nat) : Nat :=
  (load + (capacity - 1)) / capacity

private theorem ceilDiv_le {load capacity count : Nat} (h : load ≤ capacity * count) :
    ceilDiv load capacity ≤ count := by
  by_cases hcap : capacity = 0
  · simp [ceilDiv, hcap]
  · apply (Nat.div_le_iff_le_mul_add_pred (Nat.pos_of_ne_zero hcap)).mpr
    exact Nat.add_le_add_right h _

/-- In a rotation branch, any area that cannot use an open sheet must
fit into the unopened sheets allowed by the incumbent. -/
theorem rotation_capacity {active best load free capacity : Nat}
    (under : active ≤ best) (positive : 0 < capacity) :
    active + ceilDiv (load - free) capacity ≤ best ↔
      load - free ≤ capacity * (best - active) := by
  rw [Nat.add_comm, ← Nat.le_sub_iff_add_le under, ceilDiv,
    Nat.div_le_iff_le_mul_add_pred positive]
  omega

/-- The heap picks a minimum of the original keys (fit, sheet index).
For a singleton run, a linear minimum over the same keys is sufficient. -/
theorem rotation_singleton {α : Type} [Min α] [LE α] [Std.IsLinearOrder α]
    [Std.LawfulOrderMin α] {scores rest : List α} {winner : α}
    (heap : scores.Perm (winner :: rest)) (top : ∀ other ∈ rest, winner ≤ other) :
    scores.min? = some winner := by
  apply List.min?_eq_some_iff.mpr
  refine ⟨heap.mem_iff.mpr (.head _), ?_⟩
  intro x hx
  rcases List.mem_cons.mp (heap.mem_iff.mp hx) with rfl | h
  · exact Std.le_refl _
  · exact top x h

/-- Compare the high halves before the low halves, as in the guide's
exact cross-products. The two operands need not fit in a single word. -/
theorem density_words (x y : Nat) :
    x > y ↔ x / 2^128 > y / 2^128 ∨
      (x / 2^128 = y / 2^128 ∧ x % 2^128 > y % 2^128) := by
  omega

/-- A minimum sheet count computed from any scale pair is at most the
one computed from a pair of maximum density. Only that pair needs division. -/
theorem density_ceiling {load capacity bestLoad bestCapacity : Nat}
    (positive : 0 < bestCapacity) (cross : load * bestCapacity ≤ bestLoad * capacity) :
    ceilDiv load capacity ≤ ceilDiv bestLoad bestCapacity := by
  have bound : bestLoad ≤ bestCapacity * ceilDiv bestLoad bestCapacity := by
    have h := (Nat.div_le_iff_le_mul_add_pred positive).mp
      (Nat.le_refl ((bestLoad + (bestCapacity - 1)) / bestCapacity))
    unfold ceilDiv
    omega
  apply ceilDiv_le
  apply Nat.le_of_mul_le_mul_right _ positive
  refine Nat.le_trans cross ?_
  rw [Nat.mul_comm bestLoad, Nat.mul_assoc, Nat.mul_comm _ bestCapacity]
  exact Nat.mul_le_mul_left capacity bound

private def maxLoad (loads : List Nat) : Nat := loads.max?.getD 0

/-- A scale pair that cannot improve the sheet count needs no division.
The guide still inspects ties to choose its prices. -/
theorem sheet_count_step {best load capacity : Nat} (positive : 0 < capacity) :
    (if load > best * capacity then ceilDiv load capacity else best) =
      max best (ceilDiv load capacity) := by
  split
  · rename_i exceeds
    have le : best ≤ ceilDiv load capacity := by
      apply (Nat.le_div_iff_mul_le positive).mpr
      exact Nat.le_trans (Nat.le_of_lt exceeds) (Nat.le_add_right _ _)
    exact (Nat.max_eq_right le).symm
  · rename_i small
    have bound : load ≤ capacity * best := by
      rw [Nat.mul_comm]
      exact Nat.le_of_not_lt small
    exact (Nat.max_eq_left (ceilDiv_le bound)).symm

/-- The guarded scan over (load, capacity) cells returns the maximum
of the starting count and all the unconditionally rounded loads. -/
theorem sheet_count_scan (cells : List (Nat × Nat)) (best : Nat)
    (positive : ∀ c ∈ cells, 0 < c.2) :
    cells.foldl (fun n c => if c.1 > n * c.2 then ceilDiv c.1 c.2 else n) best =
      maxLoad (best :: cells.map (fun c => ceilDiv c.1 c.2)) := by
  induction cells generalizing best with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons, sheet_count_step (positive c (by simp))]
    exact ih (max best (ceilDiv c.1 c.2)) (fun t ht => positive t (List.mem_cons_of_mem _ ht))

/-- Each fitting copy costs at most one transformed sheet. This keeps
the running maximum within the validated sum of demand quantities. -/
theorem sheet_count_le_copies (ds : List Demand) (weight : Demand → Nat)
    {best capacity : Nat} (prev : best ≤ (ds.map Demand.quantity).sum)
    (fits : ∀ d ∈ ds, weight d ≤ capacity) :
    max best (ceilDiv (weightedLoad ds weight) capacity) ≤ (ds.map Demand.quantity).sum := by
  refine Nat.max_le.mpr ⟨prev, ceilDiv_le ?_⟩
  exact sum_scaled_le ds (fun d => weight d * d.quantity) Demand.quantity capacity
    (fun d hd => Nat.mul_le_mul_right d.quantity (fits d hd))

/-- The count is at most u32::MAX and each axis scales by at most six.
The product used in the comparison therefore fits in u128. -/
theorem sheet_count_product_fits {best capacity : Nat}
    (copies : best ≤ 2^32 - 1) (cap : capacity ≤ 36 * (2^32 - 1)^2) :
    best * capacity < 2^128 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul copies cap) (by decide)

private theorem le_maxLoad {loads : List Nat} {load : Nat} (h : load ∈ loads) :
    load ≤ maxLoad loads :=
  List.le_max?_getD_of_mem h

private theorem maxLoad_le {loads : List Nat} {capacity : Nat}
    (h : ∀ load ∈ loads, load ≤ capacity) : maxLoad loads ≤ capacity := by
  unfold maxLoad
  cases hm : loads.max? with
  | none => exact Nat.zero_le _
  | some load => exact h load (List.max?_mem hm)

private def volumeBound (stocks : List Stock) (demands : List Demand) : Nat :=
  ceilDiv (weightedLoad demands (volume ∘ Demand.extent))
    (max 1 (maxLoad (stocks.map (volume ∘ Stock.bounds))))

private theorem volume_bound_sound {stocks : List Stock} {demands : List Demand}
    {layouts : List Layout} (h : CompletePacking stocks demands layouts)
    (hvol : ∀ d ∈ demands, ∀ o ∈ d.orientations, volume o.2 = volume d.extent) :
    volumeBound stocks demands ≤ layouts.length := by
  apply ceilDiv_le
  apply Nat.le_trans (placement_load_le h _ (volume ∘ Piece.extent) ?_)
  · apply total_placement_load_le
    intro layout hl
    obtain ⟨stock, hs, hv⟩ := h.validLayout layout hl
    apply Nat.le_trans (layout_volume_fits stock layout hv)
    exact Nat.le_trans (le_maxLoad (List.mem_map.mpr ⟨stock, hs, rfl⟩)) (Nat.le_max_right ..)
  · intro _ _ p _ d hd hm
    exact Nat.le_of_eq (hvol d hd (p.rotation, p.extent) hm.2).symm

private def FitsShape (stock shape : Axes) : Prop :=
  shape.x ≤ stock.x ∧ shape.y ≤ stock.y ∧ shape.z ≤ stock.z

private instance (stock shape : Axes) : Decidable (FitsShape stock shape) := by
  unfold FitsShape
  infer_instance

local instance : BEq Axes := ⟨fun a b => decide (a = b)⟩

local instance : LawfulBEq Axes where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

private structure ScaleTriple where
  x : AxisScale
  y : AxisScale
  z : AxisScale

private def ScaleTriple.transform (scales : ScaleTriple) (capacity size : Axes) : Axes :=
  Bounds.transform (scales.x.apply capacity.x) (scales.y.apply capacity.y)
    (scales.z.apply capacity.z) size

private def ScaleTriple.Chains (scales : ScaleTriple) (capacity : Axes) : Prop :=
  ChainPreserving capacity.x (scales.x.apply capacity.x) ∧
  ChainPreserving capacity.y (scales.y.apply capacity.y) ∧
  ChainPreserving capacity.z (scales.z.apply capacity.z)

private def scaleTriples (xs ys zs : List AxisScale) : List ScaleTriple :=
  (cartesian xs (cartesian ys zs)).map (fun (x, y, z) => ⟨x, y, z⟩)

private theorem scaleTriples_chains {xs ys zs : List AxisScale} {capacity : Axes}
    (hx : ∀ x ∈ xs, ChainPreserving capacity.x (x.apply capacity.x))
    (hy : ∀ y ∈ ys, ChainPreserving capacity.y (y.apply capacity.y))
    (hz : ∀ z ∈ zs, ChainPreserving capacity.z (z.apply capacity.z))
    {s : ScaleTriple} (hs : s ∈ scaleTriples xs ys zs) : s.Chains capacity := by
  obtain ⟨⟨x, y, z⟩, hm, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hmx, hmyz⟩ := mem_cartesian.mp hm
  obtain ⟨hmy, hmz⟩ := mem_cartesian.mp hmyz
  exact ⟨hx x hmx, hy y hmy, hz z hmz⟩

private def minFittingCharge (capacity : Axes) (charge : Axes → Nat) (d : Demand) : Nat :=
  -- Rust emits a single candidate for a square. A placement may still carry
  -- either permitted rotation label.
  let fitting := (d.orientations.map Prod.snd).eraseDups.filter
    (fun shape => decide (FitsShape capacity shape))
  (fitting.map charge).min?.getD 0

private def minFittingVolume (capacity : Axes) (scales : ScaleTriple) (d : Demand) : Nat :=
  minFittingCharge capacity (fun shape => volume (scales.transform capacity shape)) d

private theorem min_charge_le (charge : Axes → Nat) {capacity : Axes} {d : Demand}
    {o : String × Axes} (ho : o ∈ d.orientations) (hfit : FitsShape capacity o.2) :
    minFittingCharge capacity charge d ≤ charge o.2 := by
  apply List.min?_getD_le_of_mem
  have hm : o.2 ∈ (d.orientations.map Prod.snd).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨o, ho, rfl⟩)
  exact List.mem_map.mpr ⟨o.2, List.mem_filter.mpr ⟨hm, decide_eq_true hfit⟩, rfl⟩

private theorem min_fitting_le (scales : ScaleTriple) {capacity : Axes} {d : Demand}
    {o : String × Axes} (ho : o ∈ d.orientations) (hfit : FitsShape capacity o.2) :
    minFittingVolume capacity scales d ≤ volume (scales.transform capacity o.2) :=
  min_charge_le (fun shape => volume (scales.transform capacity shape)) ho hfit

private def geometricBound (capacity : Axes) (demands : List Demand)
    (scales : List ScaleTriple) (weight : ScaleTriple → Demand → Nat) : Nat :=
  maxLoad (scales.map (fun s =>
    ceilDiv (weightedLoad demands (weight s)) (volume (s.transform capacity capacity))))

private theorem geometric_bound_sound {stock : Stock} {demands : List Demand}
    {layouts : List Layout} (h : CompletePacking [stock] demands layouts)
    (hraw : stock.bounds = stock.extent) {scales : List ScaleTriple}
    (hscales : ∀ s ∈ scales, s.Chains stock.extent) (weight : ScaleTriple → Demand → Nat)
    (hweight : ∀ s ∈ scales, ∀ d ∈ demands, ∀ o ∈ d.orientations,
      FitsShape stock.extent o.2 → weight s d ≤ volume (s.transform stock.extent o.2)) :
    geometricBound stock.extent demands scales weight ≤ layouts.length := by
  have hvalid : ∀ layout ∈ layouts, layout.Valid stock := by
    intro layout hm
    obtain ⟨source, hsource, hv⟩ := h.validLayout layout hm
    simp only [List.mem_singleton] at hsource
    exact hsource ▸ hv
  apply maxLoad_le
  intro candidate hm
  obtain ⟨scale, hs, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hx, hy, hz⟩ := hscales scale hs
  let load := fun p : Piece => volume (scale.transform stock.extent p.extent)
  apply ceilDiv_le
  apply Nat.le_trans (placement_load_le h (weight scale) load ?_)
  · apply total_placement_load_le
    intro layout hl
    have hlayout := hvalid layout hl
    exact (transformed_layout_fits_3d stock.extent layout.pieces
      (scale.x.apply stock.extent.x) (scale.y.apply stock.extent.y)
      (scale.z.apply stock.extent.z) hx hy hz (by
        intro p hp
        obtain ⟨⟨px, _, bx⟩, ⟨py, _, by'⟩, ⟨pz, _, bz⟩⟩ := hlayout.2.2.1 p hp
        exact ⟨⟨px, py, pz⟩, hraw ▸ ⟨bx, by', bz⟩⟩)
      (hlayout.2.2.2.1.imp fun hab => forgetting_gap hab)).2.2
  · intro layout hl p hp d hd hm
    obtain ⟨⟨_, ax, _⟩, ⟨_, ay, _⟩, ⟨_, az, _⟩⟩ := (hvalid layout hl).2.2.1 p hp
    exact hweight scale hs d hd (p.rotation, p.extent) hm.2 ⟨ax, ay, az⟩

def areaBound2D (problem : TwoDProblem) : Nat :=
  volumeBound (problem.sheets.map Sheet2D.toStock) (problem.demands.map RectDemand2D.toDemand)

private def padXY (kerf : Nat) (a : Axes) : Axes :=
  ⟨a.x + kerf, a.y + kerf, a.z⟩

private def paddedRow (sheet : Sheet2D) (d : Demand) : Nat × List Axes :=
  (d.quantity, ((d.orientations.map Prod.snd).eraseDups.filter
      (fun a => decide (FitsShape sheet.toStock.extent a))).map (padXY sheet.kerf))

private def rowX (fx : Nat → Nat) (row : Nat × List Axes) : Nat × List Nat :=
  (row.1, row.2.map fun a => fx a.x)

private def rowY (fy : Nat → Nat) (row : Nat × List Axes) : List Nat :=
  row.2.map fun a => fy a.y * a.z

private def rowLoad (x : Nat × List Nat) (y : List Nat) : Nat :=
  ((List.zipWith (· * ·) x.2 y).min?.getD 0) * x.1

private theorem zip_mapped (xs : List α) (f : α → β) (g : α → γ) (h : β → γ → δ) :
    List.zipWith h (xs.map f) (xs.map g) = xs.map (fun x => h (f x) (g x)) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]

/-- Caching the two axes keeps the orientations paired within each
demand. Minimize their products, never the sides independently. -/
theorem cached_sheet_load (sheet : Sheet2D) (ds : List Demand) (fx fy : Nat → Nat) :
    let rows := ds.map (paddedRow sheet)
    (List.zipWith rowLoad (rows.map (rowX fx)) (rows.map (rowY fy))).sum =
      weightedLoad ds (minFittingCharge sheet.toStock.extent fun a =>
        volume (transform fx fy id (padXY sheet.kerf a))) := by
  simp only [List.map_map, Function.comp_def, zip_mapped, rowLoad, rowX, rowY, paddedRow,
    weightedLoad, minFittingCharge, volume, transform, padXY, Nat.mul_assoc, id_eq]

/-- Use only orientations fitting the physical sheet, then pad both
the part and the stock by the kerf before applying each pair of scales. -/
def geometricBound2D (sheet : Sheet2D) (demands : List RectDemand2D) : Nat :=
  let cap := padXY sheet.kerf sheet.toStock.extent
  let rows := (demands.map RectDemand2D.toDemand).map (paddedRow sheet)
  let sizes := rows.flatMap Prod.snd
  let xs := (enhancedAxisScales cap.x (sizes.map Axes.x)).map fun x =>
    (x.apply cap.x cap.x, rows.map (rowX (x.apply cap.x)))
  let ys := (enhancedAxisScales cap.y (sizes.map Axes.y)).map fun y =>
    (y.apply cap.y cap.y, rows.map (rowY (y.apply cap.y)))
  maxLoad ((cartesian xs ys).map fun (x, y) =>
    ceilDiv (List.zipWith rowLoad x.2 y.2).sum (x.1 * y.1))

/-- Enlarging the upper edge of each footprint by the blade width
turns physical clearance into ordinary separation in the padded stock.
Unit depth is unchanged. No through-cut assumption is needed. -/
theorem padded_layout_load {stock : Stock} {layout : Layout}
    (valid : layout.Valid stock) (raw : stock.bounds = stock.extent)
    (fx fy fz : Nat → Nat)
    (hx : ChainPreserving (stock.extent.x + stock.gap) fx)
    (hy : ChainPreserving (stock.extent.y + stock.gap) fy)
    (hz : ChainPreserving stock.extent.z fz) :
    (layout.pieces.map (fun p => volume (transform fx fy fz (padXY stock.gap p.extent)))).sum ≤
      volume (transform fx fy fz (padXY stock.gap stock.extent)) := by
  let pad := fun p : Piece => { p with extent := padXY stock.gap p.extent }
  have fits : ∀ p ∈ layout.pieces.map pad, Positive p.extent ∧
      Inside (padXY stock.gap stock.extent) p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have h := valid.2.2.1 q hq
    simp only [Fits, AxisFits, raw, pad, padXY, Positive, Inside] at h ⊢
    omega
  have apart : (layout.pieces.map pad).Pairwise (Separated 0) := by
    apply List.pairwise_map.mpr
    apply valid.2.2.2.1.imp
    intro p q h
    simp only [Separated, AxisSeparated, pad, padXY] at h ⊢
    omega
  simpa only [List.map_map, Function.comp_def, pad] using
    (transformed_layout_fits_3d (padXY stock.gap stock.extent)
      (layout.pieces.map pad) fx fy fz hx hy hz fits apart).2.2

theorem geometric_bound_2d_sound {sheet : Sheet2D} {ds : List RectDemand2D}
    {layouts : List Layout} (h : CompletePacking [sheet.toStock]
      (ds.map RectDemand2D.toDemand) layouts) (hr : sheet.edgeKerfRelief = false) :
    geometricBound2D sheet ds ≤ layouts.length := by
  let cap := padXY sheet.kerf sheet.toStock.extent
  have valid : ∀ l ∈ layouts, l.Valid sheet.toStock := by
    intro l hl
    obtain ⟨stock, mem, v⟩ := h.validLayout l hl
    exact List.mem_singleton.mp mem ▸ v
  apply maxLoad_le
  intro _ hm
  obtain ⟨⟨x, y⟩, hs, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hx, hy⟩ := mem_cartesian.mp hs
  obtain ⟨sx, hsx, rfl⟩ := List.mem_map.mp hx
  obtain ⟨sy, hsy, rfl⟩ := List.mem_map.mp hy
  let fx := sx.apply cap.x
  let fy := sy.apply cap.y
  let cost := fun size => volume (transform fx fy id (padXY sheet.kerf size))
  apply ceilDiv_le
  rw [cached_sheet_load sheet (ds.map RectDemand2D.toDemand) fx fy]
  apply Nat.le_trans (placement_load_le h (minFittingCharge sheet.toStock.extent cost)
    (cost ∘ Piece.extent) ?_)
  · apply total_placement_load_le
    intro l hl
    have hload := padded_layout_load (valid l hl) (by simp [Sheet2D.toStock, hr])
      fx fy id (enhanced_scale_preserves_chain hsx) (enhanced_scale_preserves_chain hsy)
      (by simp [ChainPreserving])
    change (l.pieces.map (cost ∘ Piece.extent)).sum ≤ fx cap.x * fy cap.y
    simpa [Function.comp_def, cost, volume, transform, cap, padXY, Sheet2D.toStock] using hload
  · intro l hl p hp d _ hm
    obtain ⟨⟨_, x, _⟩, ⟨_, y, _⟩, ⟨_, z, _⟩⟩ := (valid l hl).2.2.1 p hp
    exact min_charge_le cost (o := (p.rotation, p.extent)) hm.2 ⟨x, y, z⟩

def lowerBound2D (problem : TwoDProblem) : Nat :=
  let area := areaBound2D problem
  match problem.sheets with
  | [sheet] => if sheet.edgeKerfRelief then area else max area (geometricBound2D sheet problem.demands)
  | _ => area

/-- Both bounds hold for a complete packing. Each copy may use its own permitted
orientation and each layout may have a nonnegative kerf. -/
theorem lower_bound_2d_sound (problem : TwoDProblem) (layouts : List Layout)
    (h : problem.Complete layouts) :
    areaBound2D problem ≤ layouts.length ∧
    (∀ sheet, problem.sheets = [sheet] → sheet.edgeKerfRelief = false →
      geometricBound2D sheet problem.demands ≤ layouts.length) ∧
    lowerBound2D problem ≤ layouts.length := by
  have harea : areaBound2D problem ≤ layouts.length := by
    apply volume_bound_sound h
    intro demand hd o ho
    obtain ⟨source, _, rfl⟩ := List.mem_map.mp hd
    exact rect_orientation_volume source o ho
  have hgeom : ∀ sheet, problem.sheets = [sheet] → sheet.edgeKerfRelief = false →
      geometricBound2D sheet problem.demands ≤ layouts.length := by
    intro sheet hs hr
    have hsingle : CompletePacking [sheet.toStock] (problem.demands.map RectDemand2D.toDemand)
        layouts := by simpa [TwoDProblem.Complete, hs] using h
    exact geometric_bound_2d_sound hsingle hr
  refine ⟨harea, hgeom, ?_⟩
  unfold lowerBound2D
  split
  · rename_i sheet hs
    cases hr : sheet.edgeKerfRelief
    · simpa [hr] using Nat.max_le.mpr ⟨harea, hgeom sheet hs hr⟩
    · simpa [hr] using harea
  · exact harea

private def axisScales3D (capacity : Nat) : List AxisScale :=
  (.floor 1 :: slots.map (fun slot => .floor (capacity / (slot + 1) + 1))).eraseDups

private theorem scales3d_preserve_chain {capacity : Nat} {s : AxisScale}
    (hs : s ∈ axisScales3D capacity) : ChainPreserving capacity (s.apply capacity) := by
  rw [axisScales3D, List.mem_eraseDups, List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨_, _, rfl⟩
  · exact floor_preserves_chain (by decide)
  · exact floor_preserves_chain (Nat.succ_pos _)

def volumeBound3D (problem : ThreeDProblem) : Nat :=
  volumeBound (problem.bins.map Bin3D.toStock) (problem.demands.map BoxDemand3D.toDemand)

-- Close the eligible lengths under repeated addition. Seven doubling shifts
-- per distinct length suffice below 128. The scale checks closure itself,
-- so neither the choice of generators nor convergence is a proof premise.
private def axisMask (capacity : Nat) (lengths : List Nat) : Nat :=
  let sizes := (lengths.map (· / Conditional.unit capacity)).eraseDups
  sizes.foldl (fun mask a =>
    (List.range 7).foldl (fun bits k =>
      let shift := a * 2^k
      if shift < 128 then (bits ||| (bits <<< shift)) % (2^128) else bits) mask) 1

private def conditionalScales (capacity : Axes) (demands : List Demand) : ScaleTriple :=
  let fitting := (demands.flatMap (fun d => d.orientations.map Prod.snd)).filter
    (fun a => decide (FitsShape capacity a))
  ⟨.conditional (axisMask capacity.x (fitting.map Axes.x)),
   .conditional (axisMask capacity.y (fitting.map Axes.y)),
   .conditional (axisMask capacity.z (fitting.map Axes.z))⟩

def conditionalBound3D (bin : Bin3D) (demands : List BoxDemand3D) : Nat :=
  let ds := demands.map BoxDemand3D.toDemand
  geometricBound bin.extent ds [conditionalScales bin.extent ds] (minFittingVolume bin.extent)

/-- Each copy may independently choose a fitting rotation. The minimum of the
transformed volumes over those rotations is safe, including with capped stock. -/
theorem conditional_bound_3d_sound (problem : ThreeDProblem) (layouts : List Layout)
    (h : problem.Complete layouts) (bin : Bin3D) (hb : problem.bins = [bin]) :
    conditionalBound3D bin problem.demands ≤ layouts.length := by
  have hsingle : CompletePacking [bin.toStock] (problem.demands.map BoxDemand3D.toDemand)
      layouts := by simpa [ThreeDProblem.Complete, hb] using h
  apply geometric_bound_sound hsingle rfl
  · intro s hs
    rw [List.mem_singleton] at hs
    subst s
    exact ⟨Conditional.scale_preserves _ _, Conditional.scale_preserves _ _,
      Conditional.scale_preserves _ _⟩
  · exact fun s _ _ _ _ ho hf => min_fitting_le s ho hf

def geometricBound3D (bin : Bin3D) (demands : List BoxDemand3D) : Nat :=
  let capacity := bin.extent
  max (conditionalBound3D bin demands) <|
  geometricBound capacity (demands.map BoxDemand3D.toDemand)
    (scaleTriples (axisScales3D capacity.x) (axisScales3D capacity.y) (axisScales3D capacity.z))
    (fun scale d => volume (scale.transform capacity d.extent))

/-- The volume bound allows any stock and rotation. The geometric bound uses the
fixed XYZ orientation and a single stock type. It also holds for finite inventory. -/
theorem lower_bound_3d_sound (problem : ThreeDProblem) (layouts : List Layout)
    (h : problem.Complete layouts) :
    volumeBound3D problem ≤ layouts.length ∧
    (∀ bin, problem.bins = [bin] → (∀ d ∈ problem.demands, d.rotationMask = 1) →
      geometricBound3D bin problem.demands ≤ layouts.length) := by
  constructor
  · apply volume_bound_sound h
    intro demand hd o ho
    obtain ⟨source, _, rfl⟩ := List.mem_map.mp hd
    exact box_orientation_volume source o ho
  · intro bin hb hxyz
    apply Nat.max_le.mpr
    refine ⟨conditional_bound_3d_sound problem layouts h bin hb, ?_⟩
    have hsingle : CompletePacking [bin.toStock] (problem.demands.map BoxDemand3D.toDemand)
        layouts := by simpa [ThreeDProblem.Complete, hb] using h
    apply geometric_bound_sound hsingle rfl
    · apply scaleTriples_chains <;> exact fun _ hm => scales3d_preserve_chain hm
    · intro scale _ demand hd o ho _
      obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hd
      rw [box_xyz source (hxyz source hsource), List.mem_singleton] at ho
      rw [ho]
      exact Nat.le_refl _

private theorem min_fitting_mono (capacity : Axes) (d : Demand) {f g : Axes → Nat}
    (h : ∀ a, f a ≤ g a) : minFittingCharge capacity f d ≤ minFittingCharge capacity g d := by
  dsimp only [minFittingCharge]
  generalize (d.orientations.map Prod.snd).eraseDups.filter
    (fun shape => decide (FitsShape capacity shape)) = fitting
  cases hm : (fitting.map g).min? with
  | none =>
    have empty := List.min?_eq_none_iff.mp hm
    simp at empty
    simp [empty]
  | some n =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.min?_mem hm)
    exact Nat.le_trans (List.min?_getD_le_of_mem (List.mem_map_of_mem ha)) (h a)

-- Row 9 only bounds the scores of the other rows. It has no chain theorem
-- and cannot appear in the list of scales used by the certificate.
private def fsRow (i c x : Nat) : Nat :=
  if i = 9 then maxLoad ((0 :: slots).map (fun k => commonFS k c x))
  else commonFS i c x

private theorem envelope_dominates {i : Nat} (hi : i < 9) (c x : Nat) :
    fsRow i c x ≤ fsRow 9 c x := by
  simp only [fsRow, Nat.ne_of_lt hi, ite_false, ite_true]
  apply le_maxLoad
  apply List.mem_map_of_mem
  simp [slots]
  omega

def fsLoad (bin : Bin3D) (ds : List BoxDemand3D) (i j k : Nat) : Nat :=
  let c := bin.extent
  weightedLoad (ds.map BoxDemand3D.toDemand) (minFittingCharge c (fun a =>
    fsRow i c.x a.x * fsRow j c.y a.y * fsRow k c.z a.z))

/-- A single envelope on z, or a pair on y and z, bounds every score that
Rust skips. The minimum over rotations is taken after multiplying the rows. -/
theorem fs_prune_sound (bin : Bin3D) (ds : List BoxDemand3D) (i j k y bound : Nat)
    (hj : j < 9) (hk : k < 9) (hy : y = j ∨ y = 9)
    (h : fsLoad bin ds i y 9 ≤ volume bin.extent * 840^3 * bound) :
    ceilDiv (fsLoad bin ds i j k) (volume bin.extent * 840^3) ≤ bound := by
  apply ceilDiv_le
  apply Nat.le_trans _ h
  apply sum_map_le
  intro d _
  apply Nat.mul_le_mul_right
  apply min_fitting_mono
  intro a
  apply Nat.mul_le_mul _ (envelope_dominates hk _ _)
  apply Nat.mul_le_mul_left
  rcases hy with rfl | rfl
  · exact Nat.le_refl _
  · exact envelope_dominates hj _ _

/-- Every triple sees the same oriented box. Repeating a triple gives it
an integer weight. Row 9 is an envelope and is excluded by the theorem. -/
def combinedFS (c : Axes) (triples : List (Nat × Nat × Nat)) (size : Axes) : Nat :=
  (triples.map fun (i, j, k) =>
    volume (transform (commonFS i c.x) (commonFS j c.y) (commonFS k c.z) size)).sum

def combinedFSLoad (bin : Bin3D) (ds : List BoxDemand3D) (triples : List (Nat × Nat × Nat)) : Nat :=
  weightedLoad (ds.map BoxDemand3D.toDemand)
    (minFittingCharge bin.extent (combinedFS bin.extent triples))

def LegalFS (triples : List (Nat × Nat × Nat)) : Prop :=
  ∀ t ∈ triples, t.1 < 9 ∧ t.2.1 < 9 ∧ t.2.2 < 9

theorem combined_fs_capacity (c : Axes) (triples : List (Nat × Nat × Nat)) :
    combinedFS c triples c = volume c * 840^3 * triples.length := by
  induction triples with
  | nil => simp [combinedFS]
  | cons t ts ih =>
    obtain ⟨i, j, k⟩ := t
    simp only [combinedFS, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.mul_succ _ ts.length, Nat.add_comm]
    congr 1
    simp [commonFS, transform, volume, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private theorem fs_chain {i : Nat} (hi : i < 9) (c : Nat) :
    ChainPreserving c (commonFS i c) := by
  apply common_fs_preserves_chain (s := .feketeSchepers i)
  apply List.mem_map_of_mem
  simp [slots]
  omega

private theorem sum_charges (ps : List Piece) (f g : Piece → Nat) :
    (ps.map (fun p => f p + g p)).sum = (ps.map f).sum + (ps.map g).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih, Nat.add_assoc, Nat.add_left_comm]

private theorem combined_layout_fits (bin : Bin3D) (layout : Layout) (hv : layout.Valid bin.toStock)
    (triples : List (Nat × Nat × Nat)) (legal : LegalFS triples) :
    (layout.pieces.map (fun p => combinedFS bin.extent triples p.extent)).sum ≤
      combinedFS bin.extent triples bin.extent := by
  induction triples with
  | nil => simp [combinedFS, List.sum_eq_zero_iff_forall_eq_nat]
  | cons t ts ih =>
    obtain ⟨i, j, k⟩ := t
    obtain ⟨hi, hj, hk⟩ := legal (i, j, k) (by simp)
    simp only [combinedFS, List.map_cons, List.sum_cons]
    rw [sum_charges]
    apply Nat.add_le_add _ (ih fun t ht => legal t (by simp [ht]))
    exact (transformed_layout_fits_3d bin.extent layout.pieces _ _ _
      (fs_chain hi _) (fs_chain hj _) (fs_chain hk _) (by
        intro p hp
        obtain ⟨⟨px, _, bx⟩, ⟨py, _, by'⟩, ⟨pz, _, bz⟩⟩ := hv.2.2.1 p hp
        exact ⟨⟨px, py, pz⟩, bx, by', bz⟩) hv.2.2.2.1).2.2

/-- Each actual placement witnesses a fitting rotation for the entire sum.
Taking the minimum only after summing prevents different triples from
charging the same box in mutually incompatible orientations. -/
theorem combined_fs_3d_sound (problem : ThreeDProblem) (layouts : List Layout)
    (h : problem.Complete layouts) (bin : Bin3D) (hb : problem.bins = [bin])
    (triples : List (Nat × Nat × Nat)) (legal : LegalFS triples) :
    combinedFSLoad bin problem.demands triples ≤
      combinedFS bin.extent triples bin.extent * layouts.length := by
  have hs : CompletePacking [bin.toStock] (problem.demands.map BoxDemand3D.toDemand)
      layouts := by simpa [ThreeDProblem.Complete, hb] using h
  have valid (l : Layout) (hl : l ∈ layouts) : l.Valid bin.toStock := by
    obtain ⟨stock, hm, hv⟩ := hs.validLayout l hl
    exact List.mem_singleton.mp hm ▸ hv
  let load := fun p : Piece => combinedFS bin.extent triples p.extent
  apply Nat.le_trans (placement_load_le hs _ load ?_)
  · exact total_placement_load_le layouts load _ fun l hl =>
      combined_layout_fits bin l (valid l hl) triples legal
  · intro l hl p hp d _ hm
    obtain ⟨⟨_, ax, _⟩, ⟨_, ay, _⟩, ⟨_, az, _⟩⟩ := (valid l hl).2.2.1 p hp
    exact min_charge_le _ (o := (p.rotation, p.extent)) hm.2 ⟨ax, ay, az⟩

/-- Recompute all 9³ products independently of the solver's pruning order.
One triple is shared by the entire demand list. Each copy may rotate. -/
def hybridBound3D (problem : ThreeDProblem) (bin : Bin3D) : Nat :=
  max (max (volumeBound3D problem) (conditionalBound3D bin problem.demands)) <|
  geometricBound bin.extent (problem.demands.map BoxDemand3D.toDemand)
    (scaleTriples fsScales fsScales fsScales) (minFittingVolume bin.extent)

theorem hybrid_bound_3d_sound (problem : ThreeDProblem) (layouts : List Layout)
    (h : problem.Complete layouts) (bin : Bin3D) (hb : problem.bins = [bin]) :
    hybridBound3D problem bin ≤ layouts.length := by
  refine Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨(lower_bound_3d_sound _ _ h).1,
    conditional_bound_3d_sound problem layouts h bin hb⟩, ?_⟩
  have hsingle : CompletePacking [bin.toStock] (problem.demands.map BoxDemand3D.toDemand)
      layouts := by simpa [ThreeDProblem.Complete, hb] using h
  apply geometric_bound_sound hsingle rfl
  · apply scaleTriples_chains <;> exact fun _ hm => common_fs_preserves_chain hm
  · exact fun s _ _ _ _ ho hf => min_fitting_le s ho hf

private def maxQuantity : Nat := 2^32 - 1

private def readStockLimit (j : Json) : Except String (Option Nat) := do
  let quantity ← readDefault j "quantity" (none : Option Nat)
  if quantity.any (fun n => n ≥ 2^64) then
    throw "stock quantity exceeds 64-bit usize"
  return quantity

private def checkStockCost (j : Json) : Except String Unit := do
  let raw ← readDefault j "cost" (Json.num 1)
  let value := (← raw.getNum?).toFloat
  unless value.isFinite && !value.lt 0 do
    throw "stock cost must be finite and nonnegative"

private def readSheet2D (j : Json) : Except String Sheet2D := do
  checkStockCost j
  let size ← readExtent .sheet j
  return ⟨← j.getObjValAs? String "name", size.x, size.y, ← readStockLimit j,
    ← readDefault j "kerf" 0, ← readDefault j "edge_kerf_relief" false⟩

private def readRectDemand2D (j : Json) : Except String RectDemand2D := do
  let size ← readExtent .sheet j
  return ⟨← j.getObjValAs? String "name", size.x, size.y, ← j.getObjValAs? Nat "quantity",
    ← readDefault j "can_rotate" true⟩

def readLowerBoundProblem2D (j : Json) : Except String TwoDProblem := do
  return ⟨← (← j.getObjValAs? (List Json) "sheets").mapM readSheet2D,
    ← (← j.getObjValAs? (List Json) "demands").mapM readRectDemand2D⟩

private def dimensionsValid (maximum : Nat) (size : Axes) : Bool :=
  decide (Positive size ∧ FitsShape ⟨maximum, maximum, maximum⟩ size)

private def totalQuantityValid (demands : List Demand) : Bool :=
  demands.all (fun d => 0 < d.quantity) && (demands.map Demand.quantity).sum ≤ maxQuantity

private def eachDemandFits (stocks : List Stock) (demands : List Demand) : Bool :=
  demands.all (fun d => stocks.any (fun stock =>
    d.orientations.any (fun o => decide (FitsShape stock.extent o.2))))

def TwoDProblem.validInput (problem : TwoDProblem) : Bool :=
  let stocks := problem.sheets.map Sheet2D.toStock
  let demands := problem.demands.map RectDemand2D.toDemand
  !stocks.isEmpty && !demands.isEmpty && decide (stocks.map Stock.name).Nodup &&
  problem.sheets.all (fun s =>
    dimensionsValid (2^30) s.toStock.extent && 2 * s.kerf < min s.width s.height) &&
  demands.all (fun d => dimensionsValid (2^30) d.extent) && totalQuantityValid demands &&
  eachDemandFits stocks demands

/-- Recompute the Rust 2D bound from its problem JSON and require its integer
return value to match exactly. Inventory is relaxed by the bound. -/
def checkLowerBound2D (problem output : Json) : Except String Bool := do
  let decoded ← readLowerBoundProblem2D problem
  let reported ← output.getNat?
  return decoded.validInput && reported == lowerBound2D decoded

theorem checkLowerBound2D_iff (problem output : Json) :
    checkLowerBound2D problem output = .ok true ↔
      ∃ decoded reported, readLowerBoundProblem2D problem = .ok decoded ∧
        output.getNat? = .ok reported ∧ decoded.validInput = true ∧
        reported = lowerBound2D decoded := by
  cases hproblem : readLowerBoundProblem2D problem <;>
    cases houtput : output.getNat? <;>
    simp [checkLowerBound2D, hproblem, houtput, bind, Except.bind, pure, Except.pure]

theorem checkLowerBound2D_sound {problem output : Json} {decoded : TwoDProblem} {reported : Nat}
    (hcheck : checkLowerBound2D problem output = .ok true)
    (hproblem : readLowerBoundProblem2D problem = .ok decoded)
    (houtput : output.getNat? = .ok reported) (layouts : List Layout)
    (hpacking : decoded.Complete layouts) : reported ≤ layouts.length := by
  obtain ⟨_, _, hp, ho, _, heq⟩ := (checkLowerBound2D_iff problem output).mp hcheck
  cases hproblem.symm.trans hp
  cases houtput.symm.trans ho
  exact heq ▸ (lower_bound_2d_sound decoded layouts hpacking).2.2

private def readBin3D (j : Json) : Except String Bin3D := do
  checkStockCost j
  return ⟨← j.getObjValAs? String "name", ← readExtent .box j, ← readStockLimit j⟩

private def readBoxDemand3D (j : Json) : Except String BoxDemand3D := do
  return ⟨← j.getObjValAs? String "name", ← readExtent .box j,
    ← j.getObjValAs? Nat "quantity", ← readDefault j "allowed_rotations" 63⟩

private def readLowerBoundProblem3D (j : Json) : Except String ThreeDProblem := do
  return ⟨← (← j.getObjValAs? (List Json) "bins").mapM readBin3D,
    ← (← j.getObjValAs? (List Json) "demands").mapM readBoxDemand3D⟩

private def ThreeDProblem.validInput (problem : ThreeDProblem) : Bool :=
  let stocks := problem.bins.map Bin3D.toStock
  let demands := problem.demands.map BoxDemand3D.toDemand
  !stocks.isEmpty && !demands.isEmpty && decide (stocks.map Stock.name).Nodup &&
  problem.bins.all (fun b => dimensionsValid (2^15) b.extent &&
    b.quantity.all (fun n => 0 < n)) &&
  problem.demands.all (fun d => dimensionsValid (2^15) d.extent &&
    decide (0 < d.rotationMask ∧ d.rotationMask < 64)) &&
  totalQuantityValid demands && eachDemandFits stocks demands

private def readReported3D (j : Json) : Except String Nat := do
  let number ← j.getNum?
  let magnitude := number.mantissa.natAbs
  if number.mantissa < 0 then throw "expected a nonnegative 3D bound"
  if magnitude == 0 then return 0
  unless number.exponent ≤ magnitude.log2 do throw "expected an integral 3D bound"
  let divisor := 10^number.exponent
  unless magnitude % divisor == 0 do throw "expected an integral 3D bound"
  return magnitude / divisor

/-- Check the numeric `lower_bound` field of a 3D branch-and-bound solution.
Rust serializes this integer-valued field as an f64. -/
def checkLowerBound3D (problem output : Json) : Except String Bool := do
  let decoded ← readLowerBoundProblem3D problem
  let reported ← readReported3D output
  match decoded.bins with
  | [bin] =>
    return decoded.validInput && bin.quantity.isNone &&
      decoded.demands.all (fun d => d.rotationMask == 1) &&
      reported == geometricBound3D bin decoded.demands
  | _ => return false

/-- Check the exact maximum of the conditional and raw volume bounds,
without the XYZ-only restrictions of the branch-and-bound algorithm. -/
def checkConditional3D (problem output : Json) : Except String Bool := do
  let decoded ← readLowerBoundProblem3D problem
  let reported ← readReported3D output
  match decoded.bins with
  | [bin] => return decoded.validInput &&
      reported == max (volumeBound3D decoded) (conditionalBound3D bin decoded.demands)
  | _ => return false

theorem checkConditional3D_sound {problem output : Json} {decoded : ThreeDProblem} {reported : Nat}
    (hcheck : checkConditional3D problem output = .ok true)
    (hproblem : readLowerBoundProblem3D problem = .ok decoded)
    (houtput : readReported3D output = .ok reported) (layouts : List Layout)
    (hpacking : decoded.Complete layouts) : reported ≤ layouts.length := by
  simp only [checkConditional3D, hproblem, houtput, bind, Except.bind, pure, Except.pure] at hcheck
  split at hcheck
  · rename_i bin hb
    simp at hcheck
    rw [hcheck.2]
    exact Nat.max_le.mpr ⟨(lower_bound_3d_sound _ _ hpacking).1,
      conditional_bound_3d_sound decoded layouts hpacking bin hb⟩
  · simp at hcheck

/-- Certify a positive lower bound from volume, conditional charges or
individual triples. Joint rotation certificates use checkJoint3D below. -/
def checkHybrid3D (problem output : Json) : Except String Bool := do
  let decoded ← readLowerBoundProblem3D problem
  let reported ← readReported3D output
  match decoded.bins with
  | [bin] =>
    return decoded.validInput && decide (0 < reported) && decide (reported ≤ hybridBound3D decoded bin)
  | _ => return false

theorem checkHybrid3D_sound {problem output : Json} {decoded : ThreeDProblem} {reported : Nat}
    (hcheck : checkHybrid3D problem output = .ok true)
    (hproblem : readLowerBoundProblem3D problem = .ok decoded)
    (houtput : readReported3D output = .ok reported) (layouts : List Layout)
    (hpacking : decoded.Complete layouts) : reported ≤ layouts.length := by
  simp only [checkHybrid3D, hproblem, houtput, bind, Except.bind, pure, Except.pure] at hcheck
  split at hcheck
  · rename_i bin hb
    simp at hcheck
    exact Nat.le_trans hcheck.2 (hybrid_bound_3d_sound decoded layouts hpacking bin hb)
  · simp at hcheck

private def readJoint3D (j : Json) : Except String (Nat × List (Nat × Nat × Nat)) := do
  let reported ← readReported3D (← j.getObjVal? "lower_bound")
  let rows ← j.getObjValAs? (List (List Nat)) "triples"
  let triples ← rows.mapM fun row => match row with
    | [i, j, k] => pure (i, j, k)
    | _ => throw "expected three scale indices per row"
  return (reported, triples)

/-- Replay only the proposed scales. Their source and order are irrelevant.
The checker recomputes the minimum joint charge over all legal fitting rotations. -/
def checkJoint3D (problem output : Json) : Except String Bool := do
  let decoded ← readLowerBoundProblem3D problem
  let (reported, ts) ← readJoint3D output
  match decoded.bins with
  | [bin] =>
    return decoded.validInput && decide (0 < reported) && decide (0 < ts.length) &&
      decide (ts.length ≤ 16) && ts.all (fun (i, j, k) => decide (i < 9 ∧ j < 9 ∧ k < 9)) &&
      decide (reported ≤ ceilDiv (combinedFSLoad bin decoded.demands ts)
        (volume bin.extent * 840^3 * ts.length))
  | _ => return false

theorem checkJoint3D_sound {problem output : Json} {decoded : ThreeDProblem} {reported : Nat}
    {ts : List (Nat × Nat × Nat)}
    (hcheck : checkJoint3D problem output = .ok true)
    (hproblem : readLowerBoundProblem3D problem = .ok decoded)
    (houtput : readJoint3D output = .ok (reported, ts)) (layouts : List Layout)
    (hpacking : decoded.Complete layouts) : reported ≤ layouts.length := by
  simp only [checkJoint3D, hproblem, houtput, bind, Except.bind, pure, Except.pure] at hcheck
  split at hcheck
  · rename_i bin hb
    simp at hcheck
    have legal : LegalFS ts := by
      intro t ht
      exact hcheck.1.2 t.1 t.2.1 t.2.2 ht
    have bound := combined_fs_3d_sound decoded layouts hpacking bin hb ts legal
    rw [combined_fs_capacity] at bound
    exact Nat.le_trans hcheck.2 (ceilDiv_le bound)
  · simp at hcheck

/-! Separation bounds for selected copies from an order. The lower bound
on any subset remains valid when more pieces are packed. -/

/-- No coordinate can separate this pair inside one bin. -/
def Incompatible3D (capacity a b : Axes) : Prop :=
  capacity.x < a.x + b.x ∧ capacity.y < a.y + b.y ∧ capacity.z < a.z + b.z

/-- Every coordinate other than the named axis is too short for this pair. -/
def ForcedAxis3D (axis : Axes → Nat) (capacity a b : Axes) : Prop :=
  (axis = Axes.x ∨ capacity.x < a.x + b.x) ∧
  (axis = Axes.y ∨ capacity.y < a.y + b.y) ∧
  (axis = Axes.z ∨ capacity.z < a.z + b.z)

/-- Testing one shape against itself suffices for membership in the
set of copies larger than half the stock in every dimension. -/
theorem incompatible_of_self {s a b : Axes}
    (ha : Incompatible3D s a a) (hb : Incompatible3D s b b) :
    Incompatible3D s a b := by
  unfold Incompatible3D at *
  omega

/-- The same linear test applies when one projection is unrestricted. -/
theorem forced_axis_of_self {s a b : Axes} {axis : Axes → Nat}
    (ha : ForcedAxis3D axis s a a) (hb : ForcedAxis3D axis s b b) :
    ForcedAxis3D axis s a b := by
  have step {P : Prop} {x y c : Nat} (hx : P ∨ c < x + x) (hy : P ∨ c < y + y) :
      P ∨ c < x + y := by
    rcases hx with h | h
    · exact .inl h
    rcases hy with h' | h'
    · exact .inl h'
    exact .inr (by omega)
  exact ⟨step ha.1 hb.1, step ha.2.1 hb.2.1, step ha.2.2 hb.2.2⟩

/-- A coordinate-wise minimum may combine different fitting rotations.
If even those minima conflict, so do the actual orientations. -/
theorem incompatible_of_minima {s a b u v : Axes}
    (ha : u.x ≤ a.x ∧ u.y ≤ a.y ∧ u.z ≤ a.z)
    (hb : v.x ≤ b.x ∧ v.y ≤ b.y ∧ v.z ≤ b.z)
    (h : Incompatible3D s u v) : Incompatible3D s a b := by
  unfold Incompatible3D at *
  omega

theorem incompatible_bins {s : Stock} {a b : Piece} {i j : Nat}
    (ha : Fits s a) (hb : Fits s b) (sep : i = j → Separated 0 a b)
    (h : Incompatible3D s.bounds a.extent b.extent) : i ≠ j := by
  intro eq
  have apart := sep eq
  unfold Fits AxisFits at ha hb
  unfold Separated AxisSeparated at apart
  unfold Incompatible3D at h
  omega

private theorem forced_axis_separated {s : Stock} {a b : Piece} {axis : Axes → Nat}
    (ha : Fits s a) (hb : Fits s b) (sep : Separated 0 a b)
    (h : ForcedAxis3D axis s.bounds a.extent b.extent) :
    AxisSeparated 0 (axis a.origin) (axis a.extent) (axis b.origin) (axis b.extent) := by
  unfold Fits AxisFits at ha hb
  rcases sep with x | y | z
  · rcases h.1 with rfl | short
    · exact x
    · unfold AxisSeparated at x
      omega
  · rcases h.2.1 with rfl | short
    · exact y
    · unfold AxisSeparated at y
      omega
  · rcases h.2.2 with rfl | short
    · exact z
    · unfold AxisSeparated at z
      omega

/-- Conservative coordinate minima preserve a forced separation direction.
They need not all be attained by the same rotation. -/
theorem forced_axis_of_minima {s a b u v : Axes} {axis : Axes → Nat}
    (ha : u.x ≤ a.x ∧ u.y ≤ a.y ∧ u.z ≤ a.z)
    (hb : v.x ≤ b.x ∧ v.y ≤ b.y ∧ v.z ≤ b.z)
    (h : ForcedAxis3D axis s u v) : ForcedAxis3D axis s a b := by
  unfold ForcedAxis3D at *
  exact ⟨h.1.imp_right (by omega), h.2.1.imp_right (by omega), h.2.2.imp_right (by omega)⟩

/- Selected copies carry the assigned bin number, their physical placement,
and the minimum extent on each axis over all fitting rotations. The selected
copies may be any subset of an order, including several from the same row. -/
abbrev SeparationCopy := Nat × Piece × Axes

def SeparationCopy.fits (s : Stock) (n : Nat) (p : SeparationCopy) : Prop :=
  p.1 < n ∧ Fits s p.2.1 ∧ p.2.2.x ≤ p.2.1.extent.x ∧
    p.2.2.y ≤ p.2.1.extent.y ∧ p.2.2.z ≤ p.2.1.extent.z

def SeparationCopy.apart (a b : SeparationCopy) : Prop :=
  a.1 = b.1 → Separated 0 a.2.1 b.2.1

/-- Copies that conflict on all three axes must occupy distinct bins. -/
theorem incompatible_count {s : Stock} {n : Nat} (xs : List SeparationCopy)
    (fits : ∀ p ∈ xs, SeparationCopy.fits s n p)
    (pairs : xs.Pairwise fun a b =>
      SeparationCopy.apart a b ∧ Incompatible3D s.bounds a.2.2 b.2.2) :
    xs.length ≤ n := by
  have nodup : (xs.map Prod.fst).Nodup := by
    apply pairwise_map_of_mem pairs
    intro a ha b hb h
    exact incompatible_bins (fits a ha).2.1 (fits b hb).2.1 h.1
      (incompatible_of_minima (fits a ha).2.2 (fits b hb).2.2 h.2)
  have sub : xs.map Prod.fst ⊆ List.range n := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (fits p hp).1
  simpa using nodup.length_le_of_subset sub

/-- If all selected pairs can separate only on the chosen axis, each bin
contributes one interval of available length on that axis. Project onto
a grid whose first coordinate is the assigned bin. -/
theorem forced_axis_count {s : Stock} {n : Nat} (xs : List SeparationCopy)
    (axis : Axes → Nat) (haxis : axis = Axes.x ∨ axis = Axes.y ∨ axis = Axes.z)
    (fits : ∀ p ∈ xs, SeparationCopy.fits s n p)
    (pairs : xs.Pairwise fun a b =>
      SeparationCopy.apart a b ∧ ForcedAxis3D axis s.bounds a.2.2 b.2.2) :
    ceilDiv (xs.map (fun p => axis p.2.2)).sum (axis s.bounds) ≤ n := by
  let project : SeparationCopy → Piece := fun p => { p.2.1 with
    origin := ⟨p.1, axis p.2.1.origin, 0⟩, extent := ⟨1, axis p.2.2, 1⟩ }
  have minlen : ∀ p ∈ xs, axis p.2.2 ≤ axis p.2.1.extent := by
    intro p hp
    obtain ⟨x, y, z⟩ := (fits p hp).2.2
    rcases haxis with rfl | rfl | rfl <;> assumption
  have inside : ∀ p ∈ xs.map project, Inside ⟨n, axis s.bounds, 1⟩ p := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    have h := (fits a ha).2.1
    have edge : axis a.2.1.origin + axis a.2.1.extent ≤ axis s.bounds := by
      rcases haxis with rfl | rfl | rfl
      · exact h.1.2.2
      · exact h.2.1.2.2
      · exact h.2.2.2.2
    exact ⟨(fits a ha).1, Nat.le_trans (Nat.add_le_add_left (minlen a ha) _) edge, Nat.le_refl 1⟩
  have sep : (xs.map project).Pairwise (Separated 0) := by
    apply pairwise_map_of_mem pairs
    intro a ha b hb h
    by_cases same : a.1 = b.1
    · have forced := forced_axis_of_minima (fits a ha).2.2 (fits b hb).2.2 h.2
      have apart := forced_axis_separated (fits a ha).2.1 (fits b hb).2.1 (h.1 same) forced
      have la := minlen a ha
      have lb := minlen b hb
      apply Or.inr
      apply Or.inl
      simp only [project, AxisSeparated] at apart ⊢
      omega
    · apply Or.inl
      simp only [project, AxisSeparated]
      omega
  apply ceilDiv_le
  simpa [project, Function.comp_def, volume, Nat.mul_comm] using
    volume_fits_inside ⟨n, axis s.bounds, 1⟩ _ inside sep

/-- Aggregating equal copies preserves their exact contribution. -/
theorem separation_copies (rows : List (Nat × Nat)) :
    (rows.flatMap (fun row => List.replicate row.1 row.2)).sum =
      (rows.map (fun row => row.1 * row.2)).sum := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp [List.sum_replicate_nat, ih]

/-- A validated order's projected load fits in Rust's u64 accumulator. -/
theorem separation_sum_fits (rows : List (Nat × Nat))
    (limit : (rows.map Prod.fst).sum < 2^32) (extent : ∀ r ∈ rows, r.2 ≤ 2^15) :
    (rows.map (fun row => row.1 * row.2)).sum < 2^64 := by
  have h : (rows.map (fun row => row.1 * row.2)).sum ≤ (rows.map Prod.fst).sum * 2^15 := by
    clear limit
    induction rows with
    | nil => simp
    | cons row rows ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (extent row (by simp)))
        (ih fun r hr => extent r (List.mem_cons_of_mem _ hr))
  omega

/-- Three disjoint intervals occupy at most the length of their container. -/
theorem three_intervals_fit {p q r x y z cap : Nat}
    (hp : p + x ≤ cap) (hq : q + y ≤ cap) (hr : r + z ≤ cap)
    (pq : AxisSeparated 0 p x q y) (pr : AxisSeparated 0 p x r z)
    (qr : AxisSeparated 0 q y r z) : x + y + z ≤ cap := by
  unfold AxisSeparated at pq pr qr
  omega

/-- Bin numbers are zero-based. Only pairs assigned to the same bin must
be separated. This also applies to three copies within a larger order. -/
theorem three_box_count {s : Stock} {a b c : Piece} {i j k n : Nat}
    (ha : Fits s a) (hb : Fits s b) (hc : Fits s c)
    (hi : i < n) (hj : j < n) (hk : k < n)
    (ab : i = j → Separated 0 a b) (ac : i = k → Separated 0 a c)
    (bc : j = k → Separated 0 b c) :
    let u := Incompatible3D s.bounds a.extent b.extent
    let v := Incompatible3D s.bounds a.extent c.extent
    let w := Incompatible3D s.bounds b.extent c.extent
    (u ∧ v ∧ w → 3 ≤ n) ∧ (u ∨ v ∨ w → 2 ≤ n) ∧
    ∀ axis : Axes → Nat, (axis = Axes.x ∨ axis = Axes.y ∨ axis = Axes.z) →
      ForcedAxis3D axis s.bounds a.extent b.extent →
      ForcedAxis3D axis s.bounds a.extent c.extent →
      ForcedAxis3D axis s.bounds b.extent c.extent →
      axis s.bounds < axis a.extent + axis b.extent + axis c.extent → 2 ≤ n := by
  have u := incompatible_bins ha hb ab
  have v := incompatible_bins ha hc ac
  have w := incompatible_bins hb hc bc
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩
    have ij := u x
    have ik := v y
    have jk := w z
    omega
  · rintro (x | y | z)
    · have := u x
      omega
    · have := v y
      omega
    · have := w z
      omega
  · intro axis haxis fab fac fbc overflow
    apply Nat.le_of_not_lt
    intro small
    have fits : ∀ p : Piece, Fits s p → axis p.origin + axis p.extent ≤ axis s.bounds := by
      intro p hp
      rcases haxis with rfl | rfl | rfl
      · exact hp.1.2.2
      · exact hp.2.1.2.2
      · exact hp.2.2.2.2
    exact Nat.not_lt_of_ge (three_intervals_fit (fits a ha) (fits b hb) (fits c hc)
      (forced_axis_separated ha hb (ab (by omega)) fab)
      (forced_axis_separated ha hc (ac (by omega)) fac)
      (forced_axis_separated hb hc (bc (by omega)) fbc)) overflow

/-! Replay a pair or a forced triple independently of Rust's conflict
graph. Enumerate legal orientations, including any that the search may
have skipped. Other rows can only add constraints. -/
private def conflict (s a b c : Axes) : Bool :=
  let blockedX := s.x < a.x + b.x ∧ s.x < a.x + c.x ∧ s.x < b.x + c.x
  let blockedY := s.y < a.y + b.y ∧ s.y < a.y + c.y ∧ s.y < b.y + c.y
  let blockedZ := s.z < a.z + b.z ∧ s.z < a.z + c.z ∧ s.z < b.z + c.z
  decide ((s.x < a.x + b.x ∧ s.y < a.y + b.y ∧ s.z < a.z + b.z) ∨
    (blockedY ∧ blockedZ ∧ s.x < a.x + b.x + c.x) ∨ (blockedX ∧ blockedZ ∧ s.y < a.y + b.y + c.y) ∨
    (blockedX ∧ blockedY ∧ s.z < a.z + b.z + c.z))

private theorem conflict_sound {s : Stock} {a b c : Piece}
    (ha : Fits s a) (hb : Fits s b) (hc : Fits s c)
    (ab : Separated 0 a b) (ac : Separated 0 a c) (bc : Separated 0 b c)
    (bad : conflict s.bounds a.extent b.extent c.extent = true) : False := by
  have h := three_box_count (i := 0) (j := 0) (k := 0) (n := 1)
    ha hb hc (by decide) (by decide) (by decide) (fun _ => ab) (fun _ => ac) (fun _ => bc)
  apply Nat.not_le_of_gt (show 1 < 2 by decide)
  simp only [conflict, decide_eq_true_eq] at bad
  rcases bad with pair | ⟨y,z,over⟩ | ⟨x,z,over⟩ | ⟨x,y,over⟩
  · exact h.2.1 (.inl pair)
  · exact h.2.2 Axes.x (.inl rfl)
      ⟨.inl rfl, .inr y.1, .inr z.1⟩ ⟨.inl rfl, .inr y.2.1, .inr z.2.1⟩
      ⟨.inl rfl, .inr y.2.2, .inr z.2.2⟩ over
  · exact h.2.2 Axes.y (.inr (.inl rfl))
      ⟨.inr x.1, .inl rfl, .inr z.1⟩ ⟨.inr x.2.1, .inl rfl, .inr z.2.1⟩
      ⟨.inr x.2.2, .inl rfl, .inr z.2.2⟩ over
  · exact h.2.2 Axes.z (.inr (.inr rfl))
      ⟨.inr x.1, .inr y.1, .inl rfl⟩ ⟨.inr x.2.1, .inr y.2.1, .inl rfl⟩
      ⟨.inr x.2.2, .inr y.2.2, .inl rfl⟩ over

private theorem distinct_apart {xs : List Piece} {a b : Piece} {gap : Nat}
    (apart : xs.Pairwise (Separated gap)) (ha : a ∈ xs) (hb : b ∈ xs)
    (ne : a.name ≠ b.name) : Separated 0 a b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have pairs := List.pairwise_iff_getElem.mp apart
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have h := pairs i j hi hj lt
    unfold Separated AxisSeparated at h ⊢
    omega
  · subst j; exact False.elim (ne rfl)
  · have h := pairs j i hj hi gt
    unfold Separated AxisSeparated at h ⊢
    omega

def checkConflict (cert : Certificate) : Bool :=
  match cert.stock with
  | [s] =>
    cert.check && cert.shortages.isEmpty && decide (cert.layoutCount = 2) &&
    cert.demands.any fun a => cert.demands.any fun b => cert.demands.any fun c =>
      decide (0 < a.quantity ∧ 0 < b.quantity ∧ 0 < c.quantity ∧
        a.name ≠ b.name ∧ a.name ≠ c.name ∧ b.name ≠ c.name) &&
      a.orientations.all fun x => b.orientations.all fun y => c.orientations.all fun z =>
        conflict s.bounds x.2 y.2 z.2
  | _ => false

theorem checkConflict_sound {cert : Certificate} {s : Stock}
    (stock : cert.stock = [s]) (checked : checkConflict cert = true) :
    cert.Valid ∧ cert.shortages = [] ∧ ∀ layouts,
      CompletePacking cert.stock cert.demands layouts → cert.layoutCount ≤ layouts.length := by
  simp only [checkConflict, stock, Bool.and_eq_true, Certificate.check_iff, List.isEmpty_iff,
    decide_eq_true_eq, List.any_eq_true, List.all_eq_true] at checked
  obtain ⟨⟨⟨valid, full⟩, count⟩, a, ha, b, hb, c, hc, ⟨qa,qb,qc,ab,ac,bc⟩, bad⟩ := checked
  refine ⟨valid, full, ?_⟩
  intro layouts packed
  have placed (d : Demand) (mem : d ∈ cert.demands) (qty : 0 < d.quantity) :
      ∃ p ∈ layouts.flatMap Layout.pieces, Matches p d := by
    obtain ⟨copies, hd, hp, hmatch⟩ := packed.assigned
    have hm : d ∈ demandCopies cert.demands := List.mem_flatMap.mpr
      ⟨d, mem, List.mem_replicate.mpr ⟨Nat.ne_of_gt qty, rfl⟩⟩
    obtain ⟨copy, h, rfl⟩ := List.mem_map.mp (hd.mem_iff.mpr hm)
    exact ⟨copy.2, hp.mem_iff.mp (List.mem_map.mpr ⟨copy, h, rfl⟩), hmatch copy h⟩
  obtain ⟨p, hp, np, op⟩ := placed a ha qa
  obtain ⟨q, hq, nq, oq⟩ := placed b hb qb
  obtain ⟨r, hr, nr, orr⟩ := placed c hc qc
  rw [count]
  match layouts with
  | [] => simp at hp
  | _ :: _ :: _ => simp
  | [l] =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp hq hr
    obtain ⟨bin, hbin, ok⟩ := packed.validLayout l (by simp)
    simp only [stock, List.mem_singleton] at hbin
    subst bin
    have apart := ok.2.2.2.1
    exact False.elim (conflict_sound (ok.2.2.1 p hp) (ok.2.2.1 q hq) (ok.2.2.1 r hr)
      (distinct_apart apart hp hq (by simpa only [np, nq] using ab))
      (distinct_apart apart hp hr (by simpa only [np, nr] using ac))
      (distinct_apart apart hq hr (by simpa only [nq, nr] using bc))
      (bad _ op _ oq _ orr))

end Packing.Bounds

open Lean

-- This includes private helpers and generated theorems introduced in this file.
run_cmd do
  let env ← getEnv
  let standard := [`propext, `Quot.sound, `Classical.choice]
  for (theoremName, info) in env.constants do
    if !env.isImportedConst theoremName && info.isTheorem then
      for assumption in ← Lean.collectAxioms theoremName do
        unless standard.contains assumption do
          throwError "unexpected axiom {assumption} in {theoremName}"
