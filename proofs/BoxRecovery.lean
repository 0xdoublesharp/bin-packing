import Slicing
import Contour

set_option warningAsError true

namespace Packing.BoxRecovery
open Packing.Slicing

/-- The two subtrees need not have matching faces. Empty space along
either transverse axis is reserved inside the resulting block. -/
def enclose (a b : Axes) : Axis → Axes
  | .x => ⟨a.x + b.x, max a.y b.y, max a.z b.z⟩
  | .y => ⟨max a.x b.x, a.y + b.y, max a.z b.z⟩
  | .z => ⟨max a.x b.x, max a.y b.y, a.z + b.z⟩

def volume (e : Axes) : Nat := e.x * e.y * e.z

def resize (cap : Axes) (length : Nat) : Axis → Axes
  | .x => {cap with x := length}
  | .y => {cap with y := length}
  | .z => {cap with z := length}

/-- Replacing the cut length by one gives exactly the face formerly
computed by division, with no loss of precision on any axis. -/
theorem face_area (e : Axes) (axis : Axis) (pos : 0 < side e axis) :
    volume e / side e axis = volume (resize e 1 axis) := by
  cases axis <;> simp only [side, volume, resize, Nat.one_mul, Nat.mul_one] at *
  · rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ pos]
  · rw [Nat.mul_comm e.x, Nat.mul_assoc, Nat.mul_div_cancel_left _ pos]
  · exact Nat.mul_div_cancel _ pos

/-- A 2D edge or a 3D face of two lengths at most 2^15 fits the
32-bit numerator field. The fixed-point score fits in a single word. -/
theorem face_score {a b area : Nat}
    (bound : (a < 2^32 ∧ b = 1) ∨ (a ≤ 2^15 ∧ b ≤ 2^15)) :
    a * b * 2^32 < 2^64 ∧ a * b * 2^32 / area < 2^64 := by
  have lim : a * b < 2^32 := by
    rcases bound with ⟨h, rfl⟩ | ⟨ha, hb⟩
    · simpa using h
    · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul ha hb) (by decide)
  have fits : a * b * 2^32 < 2^64 := by omega
  exact ⟨fits, Nat.lt_of_le_of_lt (Nat.div_le_self ..) fits⟩

theorem encloses (a b : Axes) (axis : Axis) :
    CutFits (enclose a b axis) a b (side a axis) axis := by
  cases axis <;> simp only [CutFits, enclose, side] <;> omega

/-- Joining cannot restore space already spent in either subtree. -/
theorem volume_le (a b : Axes) (axis : Axis) :
    volume a + volume b ≤ volume (enclose a b axis) := by
  have mono {x y z u v w : Nat} (hx : x ≤ u) (hy : y ≤ v) (hz : z ≤ w) :
      x * y * z ≤ u * v * w := Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz
  cases axis <;> simp only [enclose, volume, Nat.add_mul, Nat.mul_add] <;>
    apply Nat.add_le_add <;> apply mono <;> omega

/-- Compare a join cost with the current budget before subtraction.
This is an equivalence for the chosen pair of subtrees only. -/
theorem budget {capacity rest spare : Nat} {a b : Axes} {axis : Axis}
    (account : rest + volume a + volume b + spare = capacity) :
    let loss := volume (enclose a b axis) - volume a - volume b
    (loss ≤ spare ↔ rest + volume (enclose a b axis) ≤ capacity) ∧
    (loss ≤ spare → rest + volume (enclose a b axis) + (spare - loss) = capacity) := by
  have := volume_le a b axis
  dsimp
  omega

/-- A leaf corresponds to one oriented physical copy. Only origins
are assigned during replay. -/
inductive Tree : Axes → List Piece → Type where
  | leaf (p : Piece) (positive : 0 < p.extent.x ∧ 0 < p.extent.y ∧ 0 < p.extent.z) :
      Tree p.extent [p]
  | join (axis : Axis) (left : Tree a xs) (right : Tree b ys) :
      Tree (enclose a b axis) (xs ++ ys)

def Tree.emit {cap : Axes} {ps : List Piece} (t : Tree cap ps) (o : Axes) : List Piece :=
  match t with
  | .leaf p _ => [{ p with origin := o }]
  | .join (a := a) axis left right =>
    left.emit o ++ right.emit (shift o (side a axis) axis)

theorem Tree.sound {cap : Axes} {ps : List Piece} (t : Tree cap ps) (o : Axes) :
    Sliced o cap (t.emit o) ∧ (t.emit o).map orientedLeaf = ps.map orientedLeaf := by
  induction t generalizing o with
  | leaf p positive =>
    refine ⟨.box ?_, rfl⟩
    simp only [Inside]
    omega
  | @join a xs b ys axis l r ihl ihr =>
    obtain ⟨ltree, lnames⟩ := ihl o
    obtain ⟨rtree, rnames⟩ := ihr (shift o (side a axis) axis)
    simp only [emit, List.map_append, lnames, rnames]
    exact ⟨.cut (encloses a b axis) ltree rtree, trivial⟩

theorem valid {cap : Axes} {ps : List Piece} {bin : Stock} (t : Tree cap ps)
    (bounds : bin.bounds = bin.extent) (gap : bin.gap = 0)
    (fits : cap.x ≤ bin.extent.x ∧ cap.y ≤ bin.extent.y ∧ cap.z ≤ bin.extent.z) :
    Layout.Valid ⟨bin.name, bin.extent, t.emit ⟨0, 0, 0⟩, none⟩ bin := by
  exact trimmed_valid bounds gap (((t.sound _).1).widen fits) (List.Sublist.refl _)

/-- The search uses oriented dimensions, never a source label as a geometric
key. Each copy retains its own row index for replay. Splitting or merging
adjacent equal rows gives the same expanded sequence of geometric choices. -/
theorem split_copies {α : Type} (before after : List α) (choices : α) (m n : Nat) :
    before ++ List.replicate (m + n) choices ++ after =
    before ++ List.replicate m choices ++ List.replicate n choices ++ after := by
  have split : List.replicate (m + n) choices =
      List.replicate m choices ++ List.replicate n choices := by
    induction m with
    | zero => simp
    | succ m ih => simp only [Nat.succ_add, List.replicate_succ, List.cons_append, ih]
  simp only [split, List.append_assoc]

/-- A complete replay checked one box at a time is disjoint, irrespective
of the search policy, order or budget that proposed it. -/
def replay (bin : Stock) : List Piece → Prop
  | [] => True
  | p :: ps => Fits bin p ∧ (∀ q ∈ ps, Separated bin.gap p q) ∧ replay bin ps

theorem replay_valid {bin : Stock} {ps : List Piece} (h : replay bin ps) :
    Layout.Valid ⟨bin.name, bin.extent, ps, none⟩ bin := by
  refine ⟨rfl, rfl, ?_, ?_, by simp⟩
  · induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [replay] at h
      exact List.forall_mem_cons.mpr ⟨h.1, ih h.2.2⟩
  · induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [replay] at h
      exact List.pairwise_cons.mpr ⟨h.2.1, ih h.2.2⟩

/-- In a full transverse section, every line crossing a proposed tile
must cover the complementary length using other copies at most once.
Excluding the proposed copy gives a stronger test than using all rows.
This test does not apply to the sweep direction or to general packings. -/
theorem transverse_support {α : Type} (sizes : α → List Nat) (use : α → Nat)
    (others : List α) (capacity extent : Nat)
    (allowed : ∀ p ∈ others, use p = 0 ∨ use p ∈ sizes p)
    (complete : extent + (others.map use).sum = capacity) {mode : Contour.Mode}
    (limit : mode = .cyclic ∨ capacity < 128) :
    ((others.map sizes).foldl (Contour.sectionStep mode) 1#128).getLsbD
      ((capacity - extent) % 128) = true := by
  have eq : capacity - extent = (others.map use).sum := by omega
  rw [eq]
  exact Contour.section_projection sizes use others allowed (limit.imp_right (by omega))

/-- When a row divides evenly, each representative stands for exactly
one copy in each bin. Expanding them recovers that row in order. -/
theorem uniform_slots {α : Type} (row : α) (quantity copies : Nat)
    (divisible : copies ∣ quantity) :
    ((List.replicate (quantity / copies) row).map (List.replicate copies)).flatten =
      List.replicate quantity row := by
  have expand (n : Nat) :
      ((List.replicate n row).map (List.replicate copies)).flatten =
        List.replicate (copies * n) row := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.replicate_succ, List.map_cons, List.flatten_cons, ih, Nat.mul_succ]
      rw [Nat.add_comm (copies * n) copies]
      simp
  rw [expand, Nat.mul_div_cancel' divisible]

/-- A slot in a repeated layout may use different source labels if
every copy admits the slot geometry. Concatenating the assignments
accounts for each original label once, up to a permutation of copies. -/
theorem assign_slots {α β : Type} (slots : List (List α)) (demand : List α)
    (shape : α → β) (representative : List α → β) (copies : Nat)
    (all : slots.flatten.Perm demand)
    (compatible : ∀ row ∈ slots, row.length = copies ∧
      ∀ x ∈ row, shape x = representative row) :
    (slots.flatten.map shape).Perm (demand.map shape) ∧
    slots.map (List.map shape) =
      (slots.map representative).map (List.replicate copies) := by
  refine ⟨all.map shape, ?_⟩
  rw [List.map_map]
  apply List.map_congr_left
  intro row mem
  obtain ⟨size, ok⟩ := compatible row mem
  have eq : row.map shape = row.map (fun _ => representative row) := List.map_congr_left ok
  simp only [eq, List.map_const', size, Function.comp_apply]

/-- Recursing from a stock cut uses the exact complement of the
first child's span. The cut separates all left and right descendants,
even if either child has unused space. -/
theorem partition {cap origin : Axes} {cut : Nat} {axis : Axis} {xs ys : List Piece}
    (fits : cut ≤ side cap axis)
    (left : Sliced origin (resize cap cut axis) xs)
    (right : Sliced (shift origin cut axis) (resize cap (side cap axis - cut) axis) ys) :
    Sliced origin cap (xs ++ ys) := by
  refine .cut ?_ left right
  cases axis <;> simp only [resize, CutFits, side] at * <;> omega

end Packing.BoxRecovery
