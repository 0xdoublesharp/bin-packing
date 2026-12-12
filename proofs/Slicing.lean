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

/-- A tight join uses the whole common face. Its children may differ only
in their lengths along the join axis. Unit depth gives the sheet case. -/
def SameFace (a b : Axes) : Axis → Prop
  | .x => a.y = b.y ∧ a.z = b.z
  | .y => a.x = b.x ∧ a.z = b.z
  | .z => a.x = b.x ∧ a.y = b.y

def side (a : Axes) : Axis → Nat
  | .x => a.x
  | .y => a.y
  | .z => a.z

/-- The indices record the outer extent and the original oriented leaves
in traversal order. Internal nodes record no placement coordinates. -/
inductive FaceTree : Axes → List Piece → Type where
  | leaf (p : Piece) (positive : 0 < p.extent.x ∧ 0 < p.extent.y ∧ 0 < p.extent.z) :
      FaceTree p.extent [p]
  | join (axis : Axis) (equal : SameFace a b axis)
      (left : FaceTree a xs) (right : FaceTree b ys) :
      FaceTree (shift a (side b axis) axis) (xs ++ ys)

/-- Replay at an arbitrary lower corner, shifting the second child by
the full span of the first. -/
def FaceTree.emit {cap : Axes} {ps : List Piece} (t : FaceTree cap ps) (o : Axes) :
    List Piece :=
  match t with
  | .leaf p _ => [{ p with origin := o }]
  | .join (a := a) axis _ left right =>
    left.emit o ++ right.emit (shift o (side a axis) axis)

def orientedLeaf (p : Piece) : String × String × Axes := (p.name, p.rotation, p.extent)

def blockVolume (p : Piece) : Nat := p.extent.x * p.extent.y * p.extent.z

/-- Replay gives a slicing witness, preserves every oriented leaf including
its label, and fills the block by volume. For a padded sheet at depth one
the last equality is conservation of padded area. -/
theorem FaceTree.sound {cap : Axes} {ps : List Piece} (t : FaceTree cap ps) (o : Axes) :
    Sliced o cap (t.emit o) ∧
    (t.emit o).map orientedLeaf = ps.map orientedLeaf ∧
    ((t.emit o).map blockVolume).sum = cap.x * cap.y * cap.z := by
  induction t generalizing o with
  | leaf p positive =>
    refine ⟨.box ?_, rfl, by simp [emit, blockVolume]⟩
    simp only [Inside]
    omega
  | @join a b xs ys axis equal left right ihLeft ihRight =>
    obtain ⟨ltree, lnames, lvol⟩ := ihLeft o
    obtain ⟨rtree, rnames, rvol⟩ := ihRight (shift o (side a axis) axis)
    simp only [emit, List.map_append, List.sum_append, lnames, rnames, lvol, rvol]
    refine ⟨.cut ?_ ltree rtree, trivial, ?_⟩
    · cases axis <;> simp only [CutFits, SameFace, shift, side] at equal ⊢ <;> omega
    · cases axis <;> simp only [SameFace, shift, side] at equal ⊢ <;>
        rw [equal.1, equal.2] <;> simp [Nat.add_mul, Nat.mul_add]

/-- A face join places the second child at the first child's extent along
the join axis. A valid packing of the resulting blocks can be expanded
back to the leaves of their local cut trees. Only the blocks need such
trees, so the outer packing need not admit guillotine cuts. -/
theorem expand_blocks_valid {bin : Stock} {layout : Layout}
    (valid : layout.Valid bin) (gap : bin.gap = 0) (parts : Piece → List Piece)
    (trees : ∀ b ∈ layout.pieces, Sliced b.origin b.extent (parts b)) :
    Layout.Valid { layout with pieces := layout.pieces.flatMap parts, linear := none } bin := by
  obtain ⟨name, extent, fits, apart, _⟩ := valid
  refine ⟨name, extent, ?_, ?_, by simp⟩
  · intro p hp
    obtain ⟨b, hb, leaf⟩ := List.mem_flatMap.mp hp
    have inside := (trees b hb).sound.1 p leaf
    have bound := fits b hb
    simp only [Inside, Fits, AxisFits] at inside bound ⊢
    omega
  · rw [gap] at apart ⊢
    refine List.pairwise_flatMap.mpr ⟨fun b hb => (trees b hb).sound.2,
      apart.imp_of_mem ?_⟩
    intro a b ha hb sep p hp q hq
    have left := (trees a ha).sound.1 p hp
    have right := (trees b hb).sound.1 q hq
    simp only [Inside, Separated, AxisSeparated] at left right sep ⊢
    omega

/-- Replacing each block in a valid outer packing by its face tree
preserves the combined inventory of oriented leaves and the total occupied
volume, even when different roots interlock. -/
theorem expand_face_trees {bin : Stock} {layout : Layout}
    (valid : layout.Valid bin) (gap : bin.gap = 0) (original parts : Piece → List Piece)
    (trees : ∀ b ∈ layout.pieces, ∃ t : FaceTree b.extent (original b),
      parts b = t.emit b.origin) :
    Layout.Valid { layout with pieces := layout.pieces.flatMap parts, linear := none } bin ∧
    (layout.pieces.flatMap parts).map orientedLeaf =
      (layout.pieces.flatMap original).map orientedLeaf ∧
    ((layout.pieces.flatMap parts).map blockVolume).sum = (layout.pieces.map blockVolume).sum := by
  refine ⟨expand_blocks_valid valid gap parts ?_, ?_⟩
  · intro b hb
    obtain ⟨t, h⟩ := trees b hb
    rw [h]
    exact (t.sound b.origin).1
  · generalize layout.pieces = blocks at trees ⊢
    induction blocks with
    | nil => simp
    | cons b bs ih =>
      obtain ⟨t, h⟩ := trees b (by simp)
      obtain ⟨_, ids, fill⟩ := t.sound b.origin
      obtain ⟨rest, total⟩ := ih (fun x hx => trees x (List.mem_cons_of_mem _ hx))
      simp only [List.flatMap_cons, List.map_append, h, ids, rest, List.sum_append,
        List.map_cons, List.sum_cons, fill, total]
      exact ⟨trivial, rfl⟩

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

/-- The six axis permutations of the symmetric group S3. -/
inductive Rot3D where
  | xyz | xzy | yxz | yzx | zxy | zyx

def Rot3D.applyAxes (r : Rot3D) (a : Axes) : Axes :=
  match r with
  | .xyz => ⟨a.x, a.y, a.z⟩
  | .xzy => ⟨a.x, a.z, a.y⟩
  | .yxz => ⟨a.y, a.x, a.z⟩
  | .yzx => ⟨a.y, a.z, a.x⟩
  | .zxy => ⟨a.z, a.x, a.y⟩
  | .zyx => ⟨a.z, a.y, a.x⟩

def Rot3D.applyAxis (r : Rot3D) (ax : Axis) : Axis :=
  match r, ax with
  | .xyz, .x => .x | .xyz, .y => .y | .xyz, .z => .z
  | .xzy, .x => .x | .xzy, .y => .z | .xzy, .z => .y
  | .yxz, .x => .y | .yxz, .y => .x | .yxz, .z => .z
  | .yzx, .x => .z | .yzx, .y => .x | .yzx, .z => .y
  | .zxy, .x => .y | .zxy, .y => .z | .zxy, .z => .x
  | .zyx, .x => .z | .zyx, .y => .y | .zyx, .z => .x

def Rot3D.applyPiece (r : Rot3D) (p : Piece) : Piece :=
  { p with origin := r.applyAxes p.origin, extent := r.applyAxes p.extent }

theorem Rot3D.volume_eq (r : Rot3D) (a : Axes) :
    (r.applyAxes a).x * (r.applyAxes a).y * (r.applyAxes a).z = a.x * a.y * a.z := by
  cases r <;> simp only [applyAxes] <;> ac_rfl

theorem Rot3D.sameFace (r : Rot3D) {a b : Axes} {ax : Axis} (h : SameFace a b ax) :
    SameFace (r.applyAxes a) (r.applyAxes b) (r.applyAxis ax) := by
  cases r <;> cases ax <;> simp only [applyAxes, applyAxis, SameFace] at h ⊢ <;> omega

theorem Rot3D.shift_eq (r : Rot3D) (a : Axes) (d : Nat) (ax : Axis) :
    r.applyAxes (shift a d ax) = shift (r.applyAxes a) d (r.applyAxis ax) := by
  cases r <;> cases ax <;> rfl

theorem Rot3D.side_eq (r : Rot3D) (a : Axes) (ax : Axis) :
    side (r.applyAxes a) (r.applyAxis ax) = side a ax := by
  cases r <;> cases ax <;> rfl

/-- S3 group action on a `FaceTree`: rotating every leaf and cut axis by `r`
yields a valid `FaceTree` whose outer bounding box is `r.applyAxes cap`. -/
def FaceTree.rotate (r : Rot3D) : {cap : Axes} → {ps : List Piece} →
    FaceTree cap ps → FaceTree (r.applyAxes cap) (ps.map r.applyPiece)
  | _, _, .leaf p hpos =>
    .leaf (r.applyPiece p) (by cases r <;> simp only [Rot3D.applyPiece, Rot3D.applyAxes] <;> omega)
  | _, _, .join (a := a) (b := b) axis eq left right =>
    (r.shift_eq a (side b axis) axis ▸ r.side_eq b axis ▸ List.map_append ▸
      FaceTree.join (r.applyAxis axis) (r.sameFace eq) (left.rotate r) (right.rotate r))

/-- Rotating a `FaceTree` by any element of S3 preserves slicing validity and
exact occupied volume. -/
theorem FaceTree.rotate_sound {cap : Axes} {ps : List Piece} (t : FaceTree cap ps)
    (r : Rot3D) (o : Axes) :
    Sliced o (r.applyAxes cap) ((t.rotate r).emit o) ∧
    (((t.rotate r).emit o).map blockVolume).sum = cap.x * cap.y * cap.z := by
  obtain ⟨hs, _, hv⟩ := (t.rotate r).sound o
  exact ⟨hs, hv.trans (r.volume_eq cap)⟩

/-- Enlarging the outer bounding box preserves guillotine slicing validity. -/
theorem Sliced.widen {o cap cap' : Axes} {ps : List Piece}
    (tree : Sliced o cap ps)
    (grow : cap.x ≤ cap'.x ∧ cap.y ≤ cap'.y ∧ cap.z ≤ cap'.z) :
    Sliced o cap' ps := by
  cases tree with
  | empty => exact .empty
  | box fits =>
    exact .box (by simp only [Inside] at fits ⊢; omega)
  | cut fits left right =>
    exact .cut (by cases ‹Axis› <;> simp only [CutFits] at fits ⊢ <;> omega) left right

/-- Monotone sub-bin embedding: any valid layout inside a smaller bin
`inner ≤ outer` remains valid after relabeling its stock metadata to `outer`
(covers widened-bin recovery and sub-sheet envelope tightening). -/
theorem sub_bin_valid {inner outer : Stock} {layout : Layout}
    (valid : layout.Valid inner)
    (growBounds : inner.bounds.x ≤ outer.bounds.x ∧ inner.bounds.y ≤ outer.bounds.y ∧
      inner.bounds.z ≤ outer.bounds.z)
    (growExt : inner.extent.x ≤ outer.extent.x ∧ inner.extent.y ≤ outer.extent.y ∧
      inner.extent.z ≤ outer.extent.z)
    (sameGap : outer.gap ≤ inner.gap)
    (noLin : layout.linear = none) :
    ({ layout with stock := outer.name, extent := outer.extent } : Layout).Valid outer := by
  obtain ⟨_, _, fits, apart, _⟩ := valid
  refine ⟨rfl, rfl, ?_, ?_, by simp [noLin]⟩
  · intro p hp
    have h := fits p hp
    simp only [Fits, AxisFits] at h ⊢
    omega
  · exact apart.imp fun {a b} h => by
      simp only [Separated, AxisSeparated] at h ⊢
      omega

end Packing.Slicing
