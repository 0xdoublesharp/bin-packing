import Lean

set_option warningAsError true

/-!
Exact insertion cost for a fixed order of horizontal difference constraints.
An earlier occurrence i may require xᵢ + d ≤ xⱼ for a later occurrence j.
The separation d is signed. Omitting an edge imposes no relative constraint.
The order orients the edges. Origins can decrease along the sequence.

All coordinates are integers. The model assumes the pairwise constraints
are given. It makes no claim about polygon geometry, conversion to integer
coordinates, the choice of order, or the search for a transverse position.
-/

namespace Packing.Insertion

structure Model (α : Type) where
  size : α → Nat
  separation : α → α → Option Int

variable {α : Type} (m : Model α)

/-- After placing i at x, retain all earlier lower bounds and impose its
outgoing edges on every possible next item. -/
def push (g : α → Int) (i : α) (x : Int) (j : α) : Int :=
  match m.separation i j with
  | none => g j
  | some d => max (g j) (x + d)

theorem push_le_iff (g : α → Int) (i j : α) (x y : Int) :
    push m g i x j ≤ y ↔ g j ≤ y ∧ ∀ d, m.separation i j = some d → x + d ≤ y := by
  cases h : m.separation i j <;> simp [push, h, Int.max_le]

/-- A feasible assignment chooses one origin per occurrence and keeps each
right end within W. Initializing g to zero enforces the left wall. -/
def Fits (W : Int) : (α → Int) → List α → Prop
  | _, [] => 0 ≤ W
  | g, i :: rest => ∃ x, g i ≤ x ∧ x + m.size i ≤ W ∧ Fits W (push m g i x) rest

/-- Forward longest paths from the initial lower bounds through the prefix.
At each step g i is the earliest allowed origin of the next item i. -/
def earliest (g : α → Int) : List α → α → Int
  | [] => g
  | i :: rest => earliest (push m g i (g i)) rest

/-- Backward longest path from i to the right wall. Either end at the
right edge of i, or take a forward edge to an item in the suffix. -/
def remaining : List α → α → Int
  | [], i => m.size i
  | j :: rest, i =>
    match m.separation i j with
    | none => remaining rest i
    | some d => max (remaining rest i) (d + remaining rest j)

/-- Maximum path length from a starting lower bound to the right wall,
including the zero-length path for an empty strip. -/
def width (g : α → Int) : List α → Int
  | [] => 0
  | i :: rest => max (g i + remaining m rest i) (width g rest)

private theorem width_mono {g h : α → Int} (s : List α) (le : ∀ i, g i ≤ h i) :
    width m g s ≤ width m h s := by
  induction s with
  | nil => exact Int.le_refl _
  | cons i rest ih =>
    have := le i
    rw [width, width]
    omega

/-- Account for the first vertex at its earliest origin. A path through it
can end immediately or reach a later vertex via one of the pushed bounds. -/
private theorem width_cons (g : α → Int) (i : α) (s : List α) :
    width m g (i :: s) =
      max (g i + m.size i) (width m (push m g i (g i)) s) := by
  rw [width]
  induction s with
  | nil => rfl
  | cons j rest ih =>
    rw [width, width, remaining]
    cases h : m.separation i j <;> simp only [push, h] at * <;> omega

/-- The longest path bound is necessary and sufficient. For sufficiency
choose the earliest origin at every step, even with negative separations. -/
theorem fits_iff (g : α → Int) (s : List α) (W : Int) :
    Fits m W g s ↔ width m g s ≤ W := by
  induction s generalizing g with
  | nil => rfl
  | cons i rest ih =>
    rw [Fits, width_cons, Int.max_le]
    constructor
    · rintro ⟨x, hx, hw, hr⟩
      have le : ∀ j, push m g i (g i) j ≤ push m g i x j := by
        intro j
        cases h : m.separation i j <;> simp only [push, h] <;> omega
      exact ⟨by omega, Int.le_trans (width_mono m rest le) ((ih _).mp hr)⟩
    · rintro ⟨hw, hr⟩
      exact ⟨g i, Int.le_refl _, hw, (ih _).mpr hr⟩

/-- At a specified cut, all old paths survive. Every additional path
passes through j, where its longest incoming and outgoing paths can join. -/
theorem insert_width (g : α → Int) (before after : List α) (j : α) :
    width m g (before ++ j :: after) =
      max (width m g (before ++ after)) (earliest m g before j + remaining m after j) := by
  induction before generalizing g with
  | nil =>
    simp only [List.nil_append, width, earliest]
    omega
  | cons i rest ih =>
    simp only [List.cons_append, earliest]
    rw [width_cons m g, width_cons m g, ih]
    omega

/-- With a left wall at zero the insertion score is attainable, and every
feasible assignment after inserting j needs at least this width. -/
theorem minimum_inserted (before after : List α) (j : α) :
    let g := fun _ : α => (0 : Int)
    let W := max (width m g (before ++ after)) (earliest m g before j + remaining m after j)
    Fits m W g (before ++ j :: after) ∧
      ∀ w, Fits m w g (before ++ j :: after) → W ≤ w := by
  dsimp only
  simp only [fits_iff, insert_width]
  exact ⟨Int.le_refl _, fun _ h => h⟩

end Packing.Insertion
