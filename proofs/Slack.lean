import Packing
import Slicing

set_option warningAsError true

/-!
Exactness of O(1) lazy slicing-tree slack (`room`) propagation in 2D and 3D,
connection to `Packing.Slicing.Sliced` guillotine cuttability, kerf-padding
soundness, ruin-and-recreate multiset conservation, and bitwise-exact 4-lane
2D and 6-lane 3D SWAR `u128` dominance/overlap arithmetic.
-/

namespace Packing.Slack

open Packing.Slicing

/-! ### 1. 2D Lazy Slicing Tree -/

inductive Cut where
  | leaf (w h : Nat)
  | x (a b : Cut)
  | y (a b : Cut)

namespace Cut

def w : Cut → Nat
  | .leaf w _ => w
  | .x a b => a.w + b.w
  | .y a b => max a.w b.w

def h : Cut → Nat
  | .leaf _ h => h
  | .x a b => max a.h b.h
  | .y a b => a.h + b.h

/-- Path from a node to the root, innermost sibling first. -/
inductive Ctx where
  | top
  | x (b : Cut) (c : Ctx) (left : Bool)
  | y (b : Cut) (c : Ctx) (left : Bool)

def plug : Ctx → Cut → Cut
  | .top, t => t
  | .x b c true, t => plug c (.x t b)
  | .x b c false, t => plug c (.x b t)
  | .y b c true, t => plug c (.y t b)
  | .y b c false, t => plug c (.y b t)

/-- Room available to the node, propagated from the root down. -/
def room (W H : Int) : Ctx → Int × Int
  | .top => (W, H)
  | .x b c _ => ((room W H c).1 - b.w, (room W H c).2)
  | .y b c _ => ((room W H c).1, (room W H c).2 - b.h)

/-- Conditions that mention only the siblings along the path. -/
def side (W H : Int) : Ctx → Prop
  | .top => True
  | .x b c _ => (b.h : Int) ≤ (room W H c).2 ∧ side W H c
  | .y b c _ => (b.w : Int) ≤ (room W H c).1 ∧ side W H c

def Fits (W H : Int) (t : Cut) : Prop := (t.w : Int) ≤ W ∧ (t.h : Int) ≤ H

theorem fits_plug (W H : Int) (c : Ctx) (t : Cut) :
    Fits W H (plug c t) ↔ Fits (room W H c).1 (room W H c).2 t ∧ side W H c := by
  induction c generalizing t with
  | top => simp [plug, room, side]
  | x b c l ih =>
    by_cases hs : side W H c <;> cases l <;> rw [plug, ih] <;>
      simp only [room, side, Fits, w, h, hs, and_true, and_false] <;> omega
  | y b c l ih =>
    by_cases hs : side W H c <;> cases l <;> rw [plug, ih] <;>
      simp only [room, side, Fits, w, h, hs, and_true, and_false] <;> omega

/-- Replacing ANY subtree in a fitting tree preserves fit iff the replacement
fits the node's top-down room. Necessary as well as sufficient. -/
theorem replace_iff {W H : Int} {c : Ctx} {old new : Cut} (ok : Fits W H (plug c old)) :
    Fits W H (plug c new) ↔ Fits (room W H c).1 (room W H c).2 new := by
  have := (fits_plug W H c old).mp ok
  rw [fits_plug]
  exact ⟨And.left, fun h => ⟨h, this.2⟩⟩

/-- Exact O(1) insertion test for joining a part side-by-side (X axis). -/
theorem insert_x_iff {W H : Int} {c : Ctx} {t : Cut} {pw ph : Nat} (ok : Fits W H (plug c t)) :
    Fits W H (plug c (.x t (.leaf pw ph))) ↔
      (t.w : Int) + pw ≤ (room W H c).1 ∧ (ph : Int) ≤ (room W H c).2 := by
  have old := ((fits_plug W H c t).mp ok).1
  rw [replace_iff ok]
  simp only [Fits, w, h] at old ⊢
  omega

/-- Exact O(1) insertion test for stacking a part vertically (Y axis). -/
theorem insert_y_iff {W H : Int} {c : Ctx} {t : Cut} {pw ph : Nat} (ok : Fits W H (plug c t)) :
    Fits W H (plug c (.y t (.leaf pw ph))) ↔
      (t.h : Int) + ph ≤ (room W H c).2 ∧ (pw : Int) ≤ (room W H c).1 := by
  have old := ((fits_plug W H c t).mp ok).1
  rw [replace_iff ok]
  simp only [Fits, w, h] at old ⊢
  omega

def Pos : Cut → Prop
  | .leaf w h => 0 < w ∧ 0 < h
  | .x a b => a.Pos ∧ b.Pos
  | .y a b => a.Pos ∧ b.Pos

/-- Emit 2D slicing-tree leaves as unit-depth `Piece` records for `Packing.Slicing.Sliced`. -/
def emitPieces (X Y : Nat) : Cut → List Piece
  | .leaf w h => [{ name := "", rotation := "", origin := ⟨X, Y, 0⟩, extent := ⟨w, h, 1⟩ }]
  | .x a b => a.emitPieces X Y ++ b.emitPieces (X + a.w) Y
  | .y a b => a.emitPieces X Y ++ b.emitPieces X (Y + a.h)

/-- Every emitted 2D lazy slicing tree is a valid recursive guillotine `Sliced` layout
inside any sheet enclosing `(t.w, t.h)`. -/
theorem emit_sliced (t : Cut) (hp : t.Pos) (X Y W H : Nat) (hw : t.w ≤ W) (hh : t.h ≤ H) :
    Sliced ⟨X, Y, 0⟩ ⟨W, H, 1⟩ (t.emitPieces X Y) := by
  induction t generalizing X Y W H with
  | leaf lw lh =>
    simp only [Pos, w, h] at hp hw hh
    exact .box (by simp only [Inside]; omega)
  | x a b iha ihb =>
    simp only [Pos, w, h] at hp hw hh
    have la := iha hp.1 X Y a.w a.h (Nat.le_refl _) (Nat.le_refl _)
    have lb := ihb hp.2 (X + a.w) Y b.w b.h (Nat.le_refl _) (Nat.le_refl _)
    have cutFits : CutFits ⟨W, H, 1⟩ ⟨a.w, a.h, 1⟩ ⟨b.w, b.h, 1⟩ a.w .x := by
      simp only [CutFits]; omega
    exact .cut cutFits la (by simpa only [shift] using lb)
  | y a b iha ihb =>
    simp only [Pos, w, h] at hp hw hh
    have la := iha hp.1 X Y a.w a.h (Nat.le_refl _) (Nat.le_refl _)
    have lb := ihb hp.2 X (Y + a.h) b.w b.h (Nat.le_refl _) (Nat.le_refl _)
    have cutFits : CutFits ⟨W, H, 1⟩ ⟨a.w, a.h, 1⟩ ⟨b.w, b.h, 1⟩ a.h .y := by
      simp only [CutFits]; omega
    exact .cut cutFits la (by simpa only [shift] using lb)

end Cut

/-! ### 2. 3D Lazy Slicing Tree -/

inductive Cut3D where
  | leaf (w h d : Nat)
  | x (a b : Cut3D)
  | y (a b : Cut3D)
  | z (a b : Cut3D)

namespace Cut3D

def w : Cut3D → Nat
  | .leaf w _ _ => w
  | .x a b => a.w + b.w
  | .y a b => max a.w b.w
  | .z a b => max a.w b.w

def h : Cut3D → Nat
  | .leaf _ h _ => h
  | .x a b => max a.h b.h
  | .y a b => a.h + b.h
  | .z a b => max a.h b.h

def d : Cut3D → Nat
  | .leaf _ _ d => d
  | .x a b => max a.d b.d
  | .y a b => max a.d b.d
  | .z a b => a.d + b.d

inductive Ctx where
  | top
  | x (b : Cut3D) (c : Ctx) (left : Bool)
  | y (b : Cut3D) (c : Ctx) (left : Bool)
  | z (b : Cut3D) (c : Ctx) (left : Bool)

def plug : Ctx → Cut3D → Cut3D
  | .top, t => t
  | .x b c true, t => plug c (.x t b)
  | .x b c false, t => plug c (.x b t)
  | .y b c true, t => plug c (.y t b)
  | .y b c false, t => plug c (.y b t)
  | .z b c true, t => plug c (.z t b)
  | .z b c false, t => plug c (.z b t)

def room (W H D : Int) : Ctx → Int × Int × Int
  | .top => (W, H, D)
  | .x b c _ => ((room W H D c).1 - b.w, (room W H D c).2.1, (room W H D c).2.2)
  | .y b c _ => ((room W H D c).1, (room W H D c).2.1 - b.h, (room W H D c).2.2)
  | .z b c _ => ((room W H D c).1, (room W H D c).2.1, (room W H D c).2.2 - b.d)

def side (W H D : Int) : Ctx → Prop
  | .top => True
  | .x b c _ => (b.h : Int) ≤ (room W H D c).2.1 ∧ (b.d : Int) ≤ (room W H D c).2.2 ∧ side W H D c
  | .y b c _ => (b.w : Int) ≤ (room W H D c).1 ∧ (b.d : Int) ≤ (room W H D c).2.2 ∧ side W H D c
  | .z b c _ => (b.w : Int) ≤ (room W H D c).1 ∧ (b.h : Int) ≤ (room W H D c).2.1 ∧ side W H D c

def Fits (W H D : Int) (t : Cut3D) : Prop :=
  (t.w : Int) ≤ W ∧ (t.h : Int) ≤ H ∧ (t.d : Int) ≤ D

theorem fits_plug (W H D : Int) (c : Ctx) (t : Cut3D) :
    Fits W H D (plug c t) ↔
      Fits (room W H D c).1 (room W H D c).2.1 (room W H D c).2.2 t ∧ side W H D c := by
  induction c generalizing t with
  | top => simp [plug, room, side]
  | x b c l ih =>
    by_cases hs : side W H D c <;> cases l <;> rw [plug, ih] <;>
      simp only [room, side, Fits, w, h, d, hs, and_true, and_false] <;> omega
  | y b c l ih =>
    by_cases hs : side W H D c <;> cases l <;> rw [plug, ih] <;>
      simp only [room, side, Fits, w, h, d, hs, and_true, and_false] <;> omega
  | z b c l ih =>
    by_cases hs : side W H D c <;> cases l <;> rw [plug, ih] <;>
      simp only [room, side, Fits, w, h, d, hs, and_true, and_false] <;> omega

theorem replace_iff {W H D : Int} {c : Ctx} {old new : Cut3D} (ok : Fits W H D (plug c old)) :
    Fits W H D (plug c new) ↔
      Fits (room W H D c).1 (room W H D c).2.1 (room W H D c).2.2 new := by
  have := (fits_plug W H D c old).mp ok
  rw [fits_plug]
  exact ⟨And.left, fun h => ⟨h, this.2⟩⟩

def Pos : Cut3D → Prop
  | .leaf w h d => 0 < w ∧ 0 < h ∧ 0 < d
  | .x a b => a.Pos ∧ b.Pos
  | .y a b => a.Pos ∧ b.Pos
  | .z a b => a.Pos ∧ b.Pos

def emitPieces (o : Axes) : Cut3D → List Piece
  | .leaf w h d => [{ name := "", rotation := "", origin := o, extent := ⟨w, h, d⟩ }]
  | .x a b => a.emitPieces o ++ b.emitPieces (shift o a.w .x)
  | .y a b => a.emitPieces o ++ b.emitPieces (shift o a.h .y)
  | .z a b => a.emitPieces o ++ b.emitPieces (shift o a.d .z)

/-- Every emitted 3D lazy slicing tree is a valid recursive guillotine `Sliced` layout. -/
theorem emit_sliced (t : Cut3D) (hp : t.Pos) (o cap : Axes)
    (hw : t.w ≤ cap.x) (hh : t.h ≤ cap.y) (hd : t.d ≤ cap.z) :
    Sliced o cap (t.emitPieces o) := by
  induction t generalizing o cap with
  | leaf lw lh ld =>
    simp only [Pos, w, h, d] at hp hw hh hd
    exact .box (by simp only [Inside]; omega)
  | x a b iha ihb =>
    simp only [Pos, w, h, d] at hp hw hh hd
    exact .cut (by simp only [CutFits]; omega)
      (iha hp.1 o ⟨a.w, a.h, a.d⟩ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
      (ihb hp.2 (shift o a.w .x) ⟨b.w, b.h, b.d⟩ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
  | y a b iha ihb =>
    simp only [Pos, w, h, d] at hp hw hh hd
    exact .cut (by simp only [CutFits]; omega)
      (iha hp.1 o ⟨a.w, a.h, a.d⟩ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
      (ihb hp.2 (shift o a.h .y) ⟨b.w, b.h, b.d⟩ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
  | z a b iha ihb =>
    simp only [Pos, w, h, d] at hp hw hh hd
    exact .cut (by simp only [CutFits]; omega)
      (iha hp.1 o ⟨a.w, a.h, a.d⟩ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
      (ihb hp.2 (shift o a.d .z) ⟨b.w, b.h, b.d⟩ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))

end Cut3D

/-! ### 3. Kerf-Padding Soundness & Ruin-and-Recreate Conservation -/

/-- Padded 2D parts (on the common `z = 0` plane) in a padded 2D sheet unpad to a
valid kerfed 2D layout with genuine X/Y saw separation (no edge relief). -/
theorem unpad_2d {k W H : Nat} {a b : Piece}
    (ha : Inside ⟨0, 0, 0⟩ ⟨W + k, H + k, 1⟩ { a with extent := ⟨a.extent.x + k, a.extent.y + k, 1⟩ })
    (sep : Separated 0 { a with extent := ⟨a.extent.x + k, a.extent.y + k, 1⟩ }
                       { b with extent := ⟨b.extent.x + k, b.extent.y + k, 1⟩ })
    (posA : 0 < a.extent.x ∧ 0 < a.extent.y)
    (bz : b.origin.z = 0) :
    Inside ⟨0, 0, 0⟩ ⟨W, H, 1⟩ { a with extent := ⟨a.extent.x, a.extent.y, 1⟩ } ∧
    (a.origin.x + a.extent.x + k ≤ b.origin.x ∨ b.origin.x + b.extent.x + k ≤ a.origin.x ∨
     a.origin.y + a.extent.y + k ≤ b.origin.y ∨ b.origin.y + b.extent.y + k ≤ a.origin.y) := by
  simp only [Inside, Separated, AxisSeparated] at ha sep ⊢
  omega

/-- Goal-driven ruin-and-recreate conserves the exact multiset of all parts. -/
theorem recreate_perm {α} {kept chosen fresh : List (List α)} {pool rest : List α}
    (local_ : (chosen.flatten ++ pool).Perm (fresh.flatten ++ rest)) :
    ((kept ++ chosen).flatten ++ pool).Perm ((kept ++ fresh).flatten ++ rest) := by
  simp only [List.flatten_append, List.append_assoc]
  exact local_.append_left _

/-! ### 4. Bitwise-Exact 4-Lane (2D) & 6-Lane (3D) SWAR `u128` Dominance & Overlap -/

private theorem and_pow2_eq_zero {x k : Nat} (h : (x / 2 ^ k) % 2 = 0) :
    x &&& 2 ^ k = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases hi : k = i
  · subst hi
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h]
  · simp [hi]

private theorem and_or_eq_zero {x y z : Nat} (hy : x &&& y = 0) (hz : x &&& z = 0) :
    x &&& (y ||| z) = 0 := by
  rw [Nat.and_or_distrib_left, hy, hz]
  rfl

private theorem and_div_two (x y : Nat) : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
  have h := Nat.testBit_and x y (i + 1)
  simpa only [Nat.testBit, Nat.shiftRight_eq_div_pow] using h

private theorem or_div_two (x y : Nat) : (x ||| y) / 2 = (x / 2) ||| (y / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
  have h := Nat.testBit_or x y (i + 1)
  simpa only [Nat.testBit, Nat.shiftRight_eq_div_pow] using h

private theorem and_mod_two (x y : Nat) : (x &&& y) % 2 = (x % 2) &&& (y % 2) := by
  have h := Nat.testBit_and x y 0
  have hx : x % 2 < 2 := Nat.mod_lt _ (by omega)
  have hy : y % 2 < 2 := Nat.mod_lt _ (by omega)
  have hxy : (x &&& y) % 2 < 2 := Nat.mod_lt _ (by omega)
  simp only [Nat.testBit, Nat.shiftRight_zero] at h
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hx0 | hx1 <;>
    rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with hy0 | hy1 <;>
    rcases (show (x &&& y) % 2 = 0 ∨ (x &&& y) % 2 = 1 by omega) with h0 | h1 <;>
    simp_all

private theorem or_mod_two (x y : Nat) : (x ||| y) % 2 = (x % 2) ||| (y % 2) := by
  have h := Nat.testBit_or x y 0
  have hx : x % 2 < 2 := Nat.mod_lt _ (by omega)
  have hy : y % 2 < 2 := Nat.mod_lt _ (by omega)
  have hxy : (x ||| y) % 2 < 2 := Nat.mod_lt _ (by omega)
  simp only [Nat.testBit, Nat.shiftRight_zero] at h
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hx0 | hx1 <;>
    rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with hy0 | hy1 <;>
    rcases (show (x ||| y) % 2 = 0 ∨ (x ||| y) % 2 = 1 by omega) with h0 | h1 <;>
    simp_all

private theorem add_eq_or_of_and_zero : ∀ x y : Nat, x &&& y = 0 → x + y = x ||| y := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y h
    by_cases hx : x = 0
    · subst hx; simp
    · have hlt : x / 2 < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by omega)
      have hdiv : (x / 2) &&& (y / 2) = 0 := by
        rw [← and_div_two, h]
      have ih' := ih (x / 2) hlt (y / 2) hdiv
      have hmod0 : (x % 2) &&& (y % 2) = 0 := by
        rw [← and_mod_two, h]
      have hor_div : (x ||| y) / 2 = (x / 2) ||| (y / 2) := or_div_two x y
      have hor_mod : (x ||| y) % 2 = (x % 2) ||| (y % 2) := or_mod_two x y
      have hx2 : x % 2 < 2 := Nat.mod_lt _ (by omega)
      have hy2 : y % 2 < 2 := Nat.mod_lt _ (by omega)
      have hbit : x % 2 + y % 2 = (x % 2) ||| (y % 2) := by
        rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hx0 | hx1 <;>
          rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with hy0 | hy1 <;>
          simp_all
      have h1 := Nat.div_add_mod x 2
      have h2 := Nat.div_add_mod y 2
      have h3 := Nat.div_add_mod (x ||| y) 2
      omega

private theorem pow2_add_eq_or {a k : Nat} (h : a < 2 ^ k) : a + 2 ^ k = a ||| 2 ^ k := by
  have hd : a &&& 2 ^ k = 0 := and_pow2_eq_zero (by simp [Nat.div_eq_of_lt h])
  exact add_eq_or_of_and_zero a (2 ^ k) hd

private theorem digit_mod {B d r : Nat} (hd : d < B) : (d + r * B) % B = d := by
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]

private theorem digit_div {B d r : Nat} (hB : 0 < B) (hd : d < B) : (d + r * B) / B = r := by
  rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hd, Nat.zero_add]

private theorem lane_sub {B G a b A I : Nat} (hb : b < G) (hI : I ≤ A) :
    ((a + G) + A * B) - (b + I * B) = (a + G - b) + (A - I) * B := by
  have h1 : b ≤ a + G := by omega
  have h2 : I * B ≤ A * B := Nat.mul_le_mul_right B hI
  rw [Nat.sub_mul]
  omega

/-- For any packed 4-lane word where every lane payload `< 2^31`,
bitwise OR with the guard mask equals arithmetic addition. -/
theorem swar4_or_eq_add {a0 a1 a2 a3 : Nat}
    (h0 : a0 < 2^31) (h1 : a1 < 2^31) (h2 : a2 < 2^31) (h3 : a3 < 2^31) :
    let word := a0 + a1 * 2^32 + a2 * 2^64 + a3 * 2^96
    let guard := 2^31 + 2^63 + 2^95 + 2^127
    (word ||| guard) =
      (a0 + 2^31) + (a1 + 2^31) * 2^32 + (a2 + 2^31) * 2^64 + (a3 + 2^31) * 2^96 := by
  intro word guard
  have hg : guard = (((2^31 ||| 2^63) ||| 2^95) ||| 2^127) := by
    simp only [guard]
    rw [pow2_add_eq_or (by omega), pow2_add_eq_or (by omega), pow2_add_eq_or (by omega)]
  have hdisj : word &&& guard = 0 := by
    rw [hg]
    refine and_or_eq_zero (and_or_eq_zero (and_or_eq_zero ?_ ?_) ?_) ?_ <;>
      exact and_pow2_eq_zero (by simp only [word]; omega)
  have hadd := add_eq_or_of_and_zero word guard hdisj
  simp only [word, guard] at hadd ⊢
  omega

/-- Four guarded 32-bit lanes: no borrow escapes across lanes, and the four guard
bits after `(word ||| guard) - inner` decide the four inequalities independently. -/
theorem swar4 {a0 a1 a2 a3 b0 b1 b2 b3 : Nat}
    (ha0 : a0 < 2^31) (ha1 : a1 < 2^31) (ha2 : a2 < 2^31) (ha3 : a3 < 2^31)
    (hb0 : b0 < 2^31) (hb1 : b1 < 2^31) (hb2 : b2 < 2^31) (hb3 : b3 < 2^31) :
    let word := a0 + a1 * 2^32 + a2 * 2^64 + a3 * 2^96
    let guard := 2^31 + 2^63 + 2^95 + 2^127
    let o := word ||| guard
    let i := b0 + b1 * 2^32 + b2 * 2^64 + b3 * 2^96
    o < 2^128 ∧ i ≤ o ∧
    ((2^31 ≤ (o - i) % 2^32 ∧ 2^31 ≤ (o - i) / 2^32 % 2^32 ∧
      2^31 ≤ (o - i) / 2^64 % 2^32 ∧ 2^31 ≤ (o - i) / 2^96 % 2^32) ↔
     (b0 ≤ a0 ∧ b1 ≤ a1 ∧ b2 ≤ a2 ∧ b3 ≤ a3)) := by
  intro word guard o i
  have ho : o = (a0 + 2^31) + (a1 + 2^31) * 2^32 + (a2 + 2^31) * 2^64 + (a3 + 2^31) * 2^96 :=
    swar4_or_eq_add ha0 ha1 ha2 ha3
  let d0 := a0 + 2^31 - b0
  let d1 := a1 + 2^31 - b1
  let d2 := a2 + 2^31 - b2
  let d3 := a3 + 2^31 - b3
  have e : o - i = d0 + (d1 + (d2 + d3 * 2^32) * 2^32) * 2^32 := by
    rw [ho]; simp only [i, d0, d1, d2, d3]; omega
  have m0 : (o - i) % 2^32 = d0 := by rw [e]; exact digit_mod (by omega)
  have q1 : (o - i) / 2^32 = d1 + (d2 + d3 * 2^32) * 2^32 := by
    rw [e]; exact digit_div (by omega) (by omega)
  have m1 : (o - i) / 2^32 % 2^32 = d1 := by rw [q1]; exact digit_mod (by omega)
  have q2 : (o - i) / 2^64 = d2 + d3 * 2^32 := by
    rw [show (2^64 : Nat) = 2^32 * 2^32 by rw [← Nat.pow_add], ← Nat.div_div_eq_div_mul, q1]
    exact digit_div (by omega) (by omega)
  have m2 : (o - i) / 2^64 % 2^32 = d2 := by rw [q2]; exact digit_mod (by omega)
  have q3 : (o - i) / 2^96 = d3 := by
    rw [show (2^96 : Nat) = 2^64 * 2^32 by rw [← Nat.pow_add], ← Nat.div_div_eq_div_mul, q2]
    exact digit_div (by omega) (by omega)
  have m3 : (o - i) / 2^96 % 2^32 = d3 := by rw [q3]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by rw [ho]; omega, by rw [ho]; simp only [i]; omega, ?_⟩
  rw [m0, m1, m2, m3]
  simp only [d0, d1, d2, d3]
  omega

/-- Six guarded 21-bit lanes for 3D SWAR `u128` (`6 * 21 = 126 < 128`): bitwise OR
with the 6-lane guard mask equals arithmetic addition when all coordinates `< 2^20`. -/
theorem swar6_or_eq_add {a0 a1 a2 a3 a4 a5 : Nat}
    (h0 : a0 < 2^20) (h1 : a1 < 2^20) (h2 : a2 < 2^20)
    (h3 : a3 < 2^20) (h4 : a4 < 2^20) (h5 : a5 < 2^20) :
    let word := a0 + a1 * 2^21 + a2 * 2^42 + a3 * 2^63 + a4 * 2^84 + a5 * 2^105
    let guard := 2^20 + 2^41 + 2^62 + 2^83 + 2^104 + 2^125
    (word ||| guard) =
      (a0 + 2^20) + (a1 + 2^20) * 2^21 + (a2 + 2^20) * 2^42 +
      (a3 + 2^20) * 2^63 + (a4 + 2^20) * 2^84 + (a5 + 2^20) * 2^105 := by
  intro word guard
  have hg : guard = (((((2^20 ||| 2^41) ||| 2^62) ||| 2^83) ||| 2^104) ||| 2^125) := by
    simp only [guard]
    rw [pow2_add_eq_or (by omega), pow2_add_eq_or (by omega), pow2_add_eq_or (by omega),
      pow2_add_eq_or (by omega), pow2_add_eq_or (by omega)]
  have hdisj : word &&& guard = 0 := by
    rw [hg]
    refine and_or_eq_zero (and_or_eq_zero (and_or_eq_zero
      (and_or_eq_zero (and_or_eq_zero ?_ ?_) ?_) ?_) ?_) ?_ <;>
      exact and_pow2_eq_zero (by simp only [word]; omega)
  have hadd := add_eq_or_of_and_zero word guard hdisj
  simp only [word, guard] at hadd ⊢
  omega

private theorem horner6 (B c0 c1 c2 c3 c4 c5 : Nat) :
    c0 + c1 * B + c2 * (B * B) + c3 * ((B * B) * B) +
    c4 * (((B * B) * B) * B) + c5 * ((((B * B) * B) * B) * B) =
    c0 + (c1 + (c2 + (c3 + (c4 + c5 * B) * B) * B) * B) * B := by
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

private theorem horner_le {B x y X Y : Nat} (h1 : x ≤ y) (h2 : X ≤ Y) :
    x + X * B ≤ y + Y * B :=
  Nat.add_le_add h1 (Nat.mul_le_mul_right B h2)

private theorem horner_lt {B x X M : Nat} (hx : x < B) (hX : X < M) :
    x + X * B < M * B := by
  have h1 : (X + 1) * B ≤ M * B := Nat.mul_le_mul_right B hX
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem guard_iff {G a b : Nat} (hb : b < G) : G ≤ a + G - b ↔ b ≤ a := by omega
private theorem lane_diff_lt {G a b : Nat} (ha : a < G) : a + G - b < 2 * G := by omega
private theorem lane_add_lt {G a : Nat} (ha : a < G) : a + G < 2 * G := by omega
private theorem lane_le_add {G a b : Nat} (hb : b < G) : b ≤ a + G := by omega

/-- Six guarded 21-bit lanes for 3D SWAR `u128`: no borrow crosses lanes, and the
six guard bits after `(word ||| guard) - inner` decide all 6 box inequalities at once. -/
theorem swar6 {a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Nat}
    (ha0 : a0 < 2^20) (ha1 : a1 < 2^20) (ha2 : a2 < 2^20)
    (ha3 : a3 < 2^20) (ha4 : a4 < 2^20) (ha5 : a5 < 2^20)
    (hb0 : b0 < 2^20) (hb1 : b1 < 2^20) (hb2 : b2 < 2^20)
    (hb3 : b3 < 2^20) (hb4 : b4 < 2^20) (hb5 : b5 < 2^20) :
    let word := a0 + a1 * 2^21 + a2 * 2^42 + a3 * 2^63 + a4 * 2^84 + a5 * 2^105
    let guard := 2^20 + 2^41 + 2^62 + 2^83 + 2^104 + 2^125
    let o := word ||| guard
    let i := b0 + b1 * 2^21 + b2 * 2^42 + b3 * 2^63 + b4 * 2^84 + b5 * 2^105
    o < 2^128 ∧ i ≤ o ∧
    ((2^20 ≤ (o - i) % 2^21 ∧ 2^20 ≤ (o - i) / 2^21 % 2^21 ∧
      2^20 ≤ (o - i) / 2^42 % 2^21 ∧ 2^20 ≤ (o - i) / 2^63 % 2^21 ∧
      2^20 ≤ (o - i) / 2^84 % 2^21 ∧ 2^20 ≤ (o - i) / 2^105 % 2^21) ↔
     (b0 ≤ a0 ∧ b1 ≤ a1 ∧ b2 ≤ a2 ∧ b3 ≤ a3 ∧ b4 ≤ a4 ∧ b5 ≤ a5)) := by
  intro word guard o i
  have ho : o = (a0 + 2^20) + (a1 + 2^20) * 2^21 + (a2 + 2^20) * 2^42 +
      (a3 + 2^20) * 2^63 + (a4 + 2^20) * 2^84 + (a5 + 2^20) * 2^105 :=
    swar6_or_eq_add ha0 ha1 ha2 ha3 ha4 ha5
  have h21 : (2^21 : Nat) = 2 * 2^20 := by rw [Nat.pow_succ']
  have h42 : (2^42 : Nat) = 2^21 * 2^21 := by rw [← Nat.pow_add]
  have h63 : (2^63 : Nat) = 2^42 * 2^21 := by rw [← Nat.pow_add]
  have h84 : (2^84 : Nat) = 2^63 * 2^21 := by rw [← Nat.pow_add]
  have h105 : (2^105 : Nat) = 2^84 * 2^21 := by rw [← Nat.pow_add]
  have hBpos : 0 < (2^21 : Nat) := Nat.pow_pos (by decide)
  have o_horner : o = (a0 + 2^20) + ((a1 + 2^20) + ((a2 + 2^20) + ((a3 + 2^20) +
      ((a4 + 2^20) + (a5 + 2^20) * 2^21) * 2^21) * 2^21) * 2^21) * 2^21 := by
    rw [ho, h105, h84, h63, h42, horner6]
  have i_horner : i = b0 + (b1 + (b2 + (b3 + (b4 + b5 * 2^21) * 2^21) * 2^21) * 2^21) * 2^21 := by
    simp only [i]
    rw [h105, h84, h63, h42, horner6]
  have l5 : b5 ≤ a5 + 2^20 := lane_le_add hb5
  have l4 := horner_le (B := 2^21) (lane_le_add (a := a4) hb4) l5
  have l3 := horner_le (B := 2^21) (lane_le_add (a := a3) hb3) l4
  have l2 := horner_le (B := 2^21) (lane_le_add (a := a2) hb2) l3
  have l1 := horner_le (B := 2^21) (lane_le_add (a := a1) hb1) l2
  have hle : i ≤ o := by
    rw [o_horner, i_horner]
    exact horner_le (lane_le_add hb0) l1
  have hlt126 : o < 2^126 := by
    rw [o_horner,
      show (2^126 : Nat) = (((((2^21 * 2^21) * 2^21) * 2^21) * 2^21) * 2^21) by
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]]
    exact horner_lt (by rw [h21]; exact lane_add_lt ha0)
      (horner_lt (by rw [h21]; exact lane_add_lt ha1)
        (horner_lt (by rw [h21]; exact lane_add_lt ha2)
          (horner_lt (by rw [h21]; exact lane_add_lt ha3)
            (horner_lt (by rw [h21]; exact lane_add_lt ha4)
              (by rw [h21]; exact lane_add_lt ha5)))))
  have hlt : o < 2^128 := Nat.lt_trans hlt126 (Nat.pow_lt_pow_right (by decide) (by decide))
  have e : o - i = (a0 + 2^20 - b0) + ((a1 + 2^20 - b1) + ((a2 + 2^20 - b2) +
      ((a3 + 2^20 - b3) + ((a4 + 2^20 - b4) + (a5 + 2^20 - b5) * 2^21) * 2^21) * 2^21) * 2^21) * 2^21 := by
    rw [o_horner, i_horner, lane_sub hb0 l1, lane_sub hb1 l2, lane_sub hb2 l3,
      lane_sub hb3 l4, lane_sub hb4 l5]
  have hd0 : a0 + 2^20 - b0 < 2^21 := by rw [h21]; exact lane_diff_lt ha0
  have hd1 : a1 + 2^20 - b1 < 2^21 := by rw [h21]; exact lane_diff_lt ha1
  have hd2 : a2 + 2^20 - b2 < 2^21 := by rw [h21]; exact lane_diff_lt ha2
  have hd3 : a3 + 2^20 - b3 < 2^21 := by rw [h21]; exact lane_diff_lt ha3
  have hd4 : a4 + 2^20 - b4 < 2^21 := by rw [h21]; exact lane_diff_lt ha4
  have hd5 : a5 + 2^20 - b5 < 2^21 := by rw [h21]; exact lane_diff_lt ha5
  have m0 : (o - i) % 2^21 = a0 + 2^20 - b0 := by rw [e]; exact digit_mod hd0
  have q1 : (o - i) / 2^21 = (a1 + 2^20 - b1) + ((a2 + 2^20 - b2) +
      ((a3 + 2^20 - b3) + ((a4 + 2^20 - b4) + (a5 + 2^20 - b5) * 2^21) * 2^21) * 2^21) * 2^21 := by
    rw [e]; exact digit_div hBpos hd0
  have m1 : (o - i) / 2^21 % 2^21 = a1 + 2^20 - b1 := by rw [q1]; exact digit_mod hd1
  have q2 : (o - i) / 2^42 = (a2 + 2^20 - b2) +
      ((a3 + 2^20 - b3) + ((a4 + 2^20 - b4) + (a5 + 2^20 - b5) * 2^21) * 2^21) * 2^21 := by
    rw [h42, ← Nat.div_div_eq_div_mul, q1]; exact digit_div hBpos hd1
  have m2 : (o - i) / 2^42 % 2^21 = a2 + 2^20 - b2 := by rw [q2]; exact digit_mod hd2
  have q3 : (o - i) / 2^63 = (a3 + 2^20 - b3) +
      ((a4 + 2^20 - b4) + (a5 + 2^20 - b5) * 2^21) * 2^21 := by
    rw [h63, ← Nat.div_div_eq_div_mul, q2]; exact digit_div hBpos hd2
  have m3 : (o - i) / 2^63 % 2^21 = a3 + 2^20 - b3 := by rw [q3]; exact digit_mod hd3
  have q4 : (o - i) / 2^84 = (a4 + 2^20 - b4) + (a5 + 2^20 - b5) * 2^21 := by
    rw [h84, ← Nat.div_div_eq_div_mul, q3]; exact digit_div hBpos hd3
  have m4 : (o - i) / 2^84 % 2^21 = a4 + 2^20 - b4 := by rw [q4]; exact digit_mod hd4
  have q5 : (o - i) / 2^105 = a5 + 2^20 - b5 := by
    rw [h105, ← Nat.div_div_eq_div_mul, q4]; exact digit_div hBpos hd4
  have m5 : (o - i) / 2^105 % 2^21 = a5 + 2^20 - b5 := by rw [q5]; exact Nat.mod_eq_of_lt hd5
  refine ⟨hlt, hle, ?_⟩
  rw [m0, m1, m2, m3, m4, m5,
    guard_iff hb0, guard_iff hb1, guard_iff hb2,
    guard_iff hb3, guard_iff hb4, guard_iff hb5]

/-- Geometric equivalence for 3D 6-lane containment (`pack_space_swar`). -/
theorem lanes3d_contain {M : Nat} {o i : Piece}
    (ho : o.origin.x ≤ M ∧ o.origin.y ≤ M ∧ o.origin.z ≤ M)
    (hi : i.origin.x ≤ M ∧ i.origin.y ≤ M ∧ i.origin.z ≤ M)
    (posI : 0 < i.extent.x ∧ 0 < i.extent.y ∧ 0 < i.extent.z) :
    Inside o.origin o.extent i ↔
      i.origin.x + i.extent.x ≤ o.origin.x + o.extent.x ∧
      i.origin.y + i.extent.y ≤ o.origin.y + o.extent.y ∧
      i.origin.z + i.extent.z ≤ o.origin.z + o.extent.z ∧
      M - i.origin.x ≤ M - o.origin.x ∧
      M - i.origin.y ≤ M - o.origin.y ∧
      M - i.origin.z ≤ M - o.origin.z := by
  simp only [Inside]
  omega

private theorem and_eq_iff_testBit {x g : Nat} :
    x &&& g = g ↔ ∀ i, g.testBit i = true → x.testBit i = true := by
  constructor
  · intro h i hi
    have hbit := congrArg (·.testBit i) h
    simp only [Nat.testBit_and, hi, Bool.and_true] at hbit
    exact hbit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hg : g.testBit i
    · simp
    · simp [h i hg]

private theorem testBit_iff_div_mod {x k : Nat} :
    x.testBit k = true ↔ (x / 2 ^ k) % 2 = 1 := by
  have hlt : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases (show (x / 2 ^ k) % 2 = 0 ∨ (x / 2 ^ k) % 2 = 1 by omega) with h0 | h1
  · simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h0]
  · simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h1]

private theorem guard_bit_iff {x s w : Nat} :
    2 ^ w ≤ (x / 2 ^ s) % 2 ^ (w + 1) ↔ x.testBit (s + w) = true := by
  rw [testBit_iff_div_mod, Nat.pow_add 2 s w, ← Nat.div_div_eq_div_mul]
  generalize x / 2 ^ s = q
  have h2w : 0 < 2 ^ w := Nat.pow_pos (by decide)
  have h1 : 2 ^ w * (q / 2 ^ w) + q % 2 ^ w = q := Nat.div_add_mod q (2 ^ w)
  have h2 : 2 * (q / 2 ^ w / 2) + q / 2 ^ w % 2 = q / 2 ^ w := Nat.div_add_mod (q / 2 ^ w) 2
  have hlt1 : q % 2 ^ w < 2 ^ w := Nat.mod_lt _ h2w
  have hlt2 : q / 2 ^ w % 2 < 2 := Nat.mod_lt _ (by decide)
  have h3 : q = (q % 2 ^ w + (q / 2 ^ w % 2) * 2 ^ w) + (q / 2 ^ w / 2) * 2 ^ (w + 1) := by
    calc
      q = 2 ^ w * (q / 2 ^ w) + q % 2 ^ w := h1.symm
      _ = 2 ^ w * (2 * (q / 2 ^ w / 2) + q / 2 ^ w % 2) + q % 2 ^ w :=
            congrArg (fun t => 2 ^ w * t + q % 2 ^ w) h2.symm
      _ = (q % 2 ^ w + (q / 2 ^ w % 2) * 2 ^ w) + (q / 2 ^ w / 2) * 2 ^ (w + 1) := by
            rw [Nat.mul_add, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (2 ^ w * 2),
                Nat.mul_comm (2 ^ w) (q / 2 ^ w % 2)]
            omega
  have hlt3 : q % 2 ^ w + (q / 2 ^ w % 2) * 2 ^ w < 2 ^ (w + 1) := by
    rw [Nat.pow_succ]
    rcases (show q / 2 ^ w % 2 = 0 ∨ q / 2 ^ w % 2 = 1 by omega) with hb | hb <;>
      (rw [hb]; omega)
  have hmod : q % 2 ^ (w + 1) = q % 2 ^ w + (q / 2 ^ w % 2) * 2 ^ w := by
    have hdm := digit_mod (r := q / 2 ^ w / 2) hlt3
    rwa [← h3] at hdm
  rw [hmod]
  rcases (show q / 2 ^ w % 2 = 0 ∨ q / 2 ^ w % 2 = 1 by omega) with hb | hb
  · rw [hb]
    simp
    omega
  · rw [hb]
    simp

/-- Exact Rust bitwise check `((outer | GUARD) - inner) & GUARD == GUARD` for 4-lane 2D SWAR. -/
theorem swar4_mask_iff {a0 a1 a2 a3 b0 b1 b2 b3 : Nat}
    (ha0 : a0 < 2^31) (ha1 : a1 < 2^31) (ha2 : a2 < 2^31) (ha3 : a3 < 2^31)
    (hb0 : b0 < 2^31) (hb1 : b1 < 2^31) (hb2 : b2 < 2^31) (hb3 : b3 < 2^31) :
    let word := a0 + a1 * 2^32 + a2 * 2^64 + a3 * 2^96
    let guard := 2^31 + 2^63 + 2^95 + 2^127
    let o := word ||| guard
    let i := b0 + b1 * 2^32 + b2 * 2^64 + b3 * 2^96
    ((o - i) &&& guard = guard) ↔ (b0 ≤ a0 ∧ b1 ≤ a1 ∧ b2 ≤ a2 ∧ b3 ≤ a3) := by
  intro word guard o i
  have hg : guard = (((2^31 ||| 2^63) ||| 2^95) ||| 2^127) := by
    simp only [guard]
    rw [pow2_add_eq_or (by omega), pow2_add_eq_or (by omega), pow2_add_eq_or (by omega)]
  have hbits : ((o - i) &&& guard = guard) ↔
      ((o - i).testBit 31 = true ∧ (o - i).testBit 63 = true ∧
       (o - i).testBit 95 = true ∧ (o - i).testBit 127 = true) := by
    rw [and_eq_iff_testBit]
    constructor
    · intro h
      refine ⟨h 31 ?_, h 63 ?_, h 95 ?_, h 127 ?_⟩ <;>
        (rw [hg]; simp only [Nat.testBit_or, Nat.testBit_two_pow]; decide)
    · intro ⟨h0, h1, h2, h3⟩ idx hidx
      rw [hg] at hidx
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hidx
      rcases hidx with ((rfl | rfl) | rfl) | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  have hsw := (swar4 ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3).2.2
  rw [hbits, ← hsw]
  have g0 := guard_bit_iff (x := o - i) (s := 0) (w := 31)
  have g1 := guard_bit_iff (x := o - i) (s := 32) (w := 31)
  have g2 := guard_bit_iff (x := o - i) (s := 64) (w := 31)
  have g3 := guard_bit_iff (x := o - i) (s := 96) (w := 31)
  simp only [Nat.pow_zero, Nat.div_one, Nat.zero_add] at g0
  rw [← g0, ← g1, ← g2, ← g3]

/-- Exact Rust bitwise check `((outer | GUARD) - inner) & GUARD == GUARD` for 6-lane 3D SWAR. -/
theorem swar6_mask_iff {a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Nat}
    (ha0 : a0 < 2^20) (ha1 : a1 < 2^20) (ha2 : a2 < 2^20)
    (ha3 : a3 < 2^20) (ha4 : a4 < 2^20) (ha5 : a5 < 2^20)
    (hb0 : b0 < 2^20) (hb1 : b1 < 2^20) (hb2 : b2 < 2^20)
    (hb3 : b3 < 2^20) (hb4 : b4 < 2^20) (hb5 : b5 < 2^20) :
    let word := a0 + a1 * 2^21 + a2 * 2^42 + a3 * 2^63 + a4 * 2^84 + a5 * 2^105
    let guard := 2^20 + 2^41 + 2^62 + 2^83 + 2^104 + 2^125
    let o := word ||| guard
    let i := b0 + b1 * 2^21 + b2 * 2^42 + b3 * 2^63 + b4 * 2^84 + b5 * 2^105
    ((o - i) &&& guard = guard) ↔
      (b0 ≤ a0 ∧ b1 ≤ a1 ∧ b2 ≤ a2 ∧ b3 ≤ a3 ∧ b4 ≤ a4 ∧ b5 ≤ a5) := by
  intro word guard o i
  have hg : guard = (((((2^20 ||| 2^41) ||| 2^62) ||| 2^83) ||| 2^104) ||| 2^125) := by
    simp only [guard]
    rw [pow2_add_eq_or (by omega), pow2_add_eq_or (by omega), pow2_add_eq_or (by omega),
      pow2_add_eq_or (by omega), pow2_add_eq_or (by omega)]
  have hbits : ((o - i) &&& guard = guard) ↔
      ((o - i).testBit 20 = true ∧ (o - i).testBit 41 = true ∧
       (o - i).testBit 62 = true ∧ (o - i).testBit 83 = true ∧
       (o - i).testBit 104 = true ∧ (o - i).testBit 125 = true) := by
    rw [and_eq_iff_testBit]
    constructor
    · intro h
      refine ⟨h 20 ?_, h 41 ?_, h 62 ?_, h 83 ?_, h 104 ?_, h 125 ?_⟩ <;>
        (rw [hg]; simp only [Nat.testBit_or, Nat.testBit_two_pow]; decide)
    · intro ⟨h0, h1, h2, h3, h4, h5⟩ idx hidx
      rw [hg] at hidx
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hidx
      rcases hidx with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
  have hsw := (swar6 ha0 ha1 ha2 ha3 ha4 ha5 hb0 hb1 hb2 hb3 hb4 hb5).2.2
  rw [hbits, ← hsw]
  have g0 := guard_bit_iff (x := o - i) (s := 0) (w := 20)
  have g1 := guard_bit_iff (x := o - i) (s := 21) (w := 20)
  have g2 := guard_bit_iff (x := o - i) (s := 42) (w := 20)
  have g3 := guard_bit_iff (x := o - i) (s := 63) (w := 20)
  have g4 := guard_bit_iff (x := o - i) (s := 84) (w := 20)
  have g5 := guard_bit_iff (x := o - i) (s := 105) (w := 20)
  simp only [Nat.pow_zero, Nat.div_one, Nat.zero_add] at g0
  rw [← g0, ← g1, ← g2, ← g3, ← g4, ← g5]

/-- Geometric equivalence for 3D 6-lane overlap dual (`pack_space_overlap_dual`). -/
theorem lanes3d_overlap {M : Nat} {a b : Piece}
    (ha : 0 < a.extent.x ∧ 0 < a.extent.y ∧ 0 < a.extent.z)
    (boundA : a.origin.x + a.extent.x ≤ M ∧ a.origin.y + a.extent.y ≤ M ∧ a.origin.z + a.extent.z ≤ M)
    (boundB : b.origin.x + b.extent.x ≤ M ∧ b.origin.y + b.extent.y ≤ M ∧ b.origin.z + b.extent.z ≤ M) :
    ¬ Separated 0 a b ↔
      b.origin.x + 1 ≤ a.origin.x + a.extent.x ∧
      b.origin.y + 1 ≤ a.origin.y + a.extent.y ∧
      b.origin.z + 1 ≤ a.origin.z + a.extent.z ∧
      M - (b.origin.x + b.extent.x) + 1 ≤ M - a.origin.x ∧
      M - (b.origin.y + b.extent.y) + 1 ≤ M - a.origin.y ∧
      M - (b.origin.z + b.extent.z) + 1 ≤ M - a.origin.z := by
  simp only [Separated, AxisSeparated]
  omega

/-- Incremental spine-update cutoff (X-parent): if an X-join's combined width is
    unchanged after replacing a child, the off-spine sibling's available room is
    identically preserved and requires no downward propagation. -/
theorem unchanged_x_parent_preserves_sibling_room {wChild wChild' wSib aw ah : Nat}
    (h : wChild' + wSib = wChild + wSib) :
    (aw - wChild', ah) = (aw - wChild, ah) := by
  have hw : wChild' = wChild := by omega
  rw [hw]

/-- Incremental spine-update cutoff (Y-parent): symmetric vertical preservation. -/
theorem unchanged_y_parent_preserves_sibling_room {hChild hChild' hSib aw ah : Nat}
    (h : hChild' + hSib = hChild + hSib) :
    (aw, ah - hChild') = (aw, ah - hChild) := by
  have hh : hChild' = hChild := by omega
  rw [hh]

/-- Permanent dead-node elimination in `SlicingTree2D`: once a node lacks enough
    slack for any `(pw, ph)` with `minW ≤ pw` and `minH ≤ ph`, further insertions
    (which can only grow `(w, h)` and shrink `(aw, ah)`) can never revive it. -/
theorem dead_node_monotone {w h aw ah w' h' aw' ah' minW minH pw ph : Nat}
    (hGrowW : w ≤ w') (hGrowH : h ≤ h') (hShrinkW : aw' ≤ aw) (hShrinkH : ah' ≤ ah)
    (hDeadX : aw - w < minW ∨ ah < minH)
    (hDeadY : ah - h < minH ∨ aw < minW)
    (hMinW : minW ≤ pw) (hMinH : minH ≤ ph) :
    ¬ (w' + pw ≤ aw' ∧ ph ≤ ah') ∧ ¬ (pw ≤ aw' ∧ h' + ph ≤ ah') := by
  omega

/-- Suffix `min_rem_side` sliver pruning in `maxrects.rs`: any free rectangle
    narrower than the smallest remaining side cannot host any remaining piece. -/
theorem sliver_cannot_fit_suffix {fw fh minSide pw ph : Nat}
    (hSliver : fw < minSide ∨ fh < minSide)
    (hRemW : minSide ≤ pw) (hRemH : minSide ≤ ph) :
    ¬ (pw ≤ fw ∧ ph ≤ fh) := by
  omega

/-- Mid-rebuild R&R early-abort soundness: once the prefix of unplaced weights
    exceeds `limit`, the full rebuild cannot meet `≤ limit`. -/
theorem early_abort_rejects_rebuild {prefixSum restSum limit : Nat}
    (hOver : limit < prefixSum) :
    ¬ (prefixSum + restSum ≤ limit) := by
  omega

end Packing.Slack
