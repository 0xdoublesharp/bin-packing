import GeneratedRustProduction
import ScaleLoad

set_option warningAsError true

namespace Packing.RustProduction

open GeneratedRustProduction

/-- BoxRecovery.volume_le supplies the precondition for arbitrary
orientations of the left and right subtrees. The checked build cannot
panic and the optimized build cannot wrap on either subtraction. -/
theorem enclosure_loss_refines (v a b : BitVec 64) (h : a.toNat + b.toNat ≤ v.toNat) :
    enclosure_loss_checked v a b = some (v.toNat - a.toNat - b.toNat) ∧
    enclosure_loss_optimized v a b = some (v.toNat - a.toNat - b.toNat) := by
  have left : ¬v.toNat < a.toNat := by omega
  have right : ¬v.toNat - a.toNat < b.toNat := by omega
  simp [enclosure_loss_checked, enclosure_loss_optimized, left, right]

/-- Kerf relief expands an axis up to the largest coordinate. -/
def effectiveBound (extent kerf : Nat) (relief : Bool) : Nat :=
  if relief then min (2^32 - 1) (extent + kerf) else extent

/-- A trimmed interval must start after the leading trim and end before the trailing trim. -/
def trimmedAxis (start extent trimLow trimHigh stock : Nat) : Prop :=
  trimLow ≤ start ∧ start + extent + trimHigh ≤ stock

instance (start extent trimLow trimHigh stock : Nat) :
    Decidable (trimmedAxis start extent trimLow trimHigh stock) := by
  unfold trimmedAxis
  infer_instance

/-- The integer threshold scale used by the geometric lower bound. -/
def thresholdScale (length threshold capacity : Nat) : Nat :=
  if length < threshold then 0
  else if capacity - threshold < length then capacity
  else length

private theorem widened_sums (start extent trimHigh : BitVec 32) :
    start.toNat + extent.toNat < 2^64 ∧ start.toNat + extent.toNat + trimHigh.toNat < 2^64 := by
  have := start.isLt
  have := extent.isLt
  have := trimHigh.isLt
  exact ⟨by omega, by omega⟩

private theorem widened_product (width height : BitVec 32) :
    width.toNat * height.toNat < 2^64 := by
  have h := Nat.mul_le_mul
    (show width.toNat ≤ 2^32 - 1 from by have := width.isLt; omega)
    (show height.toNat ≤ 2^32 - 1 from by have := height.isLt; omega)
  exact Nat.lt_of_le_of_lt h (by decide)

theorem effective_axis_bound_checked_refines (extent kerf : BitVec 32) (relief : Bool) :
    effective_axis_bound_checked extent kerf relief =
      some (effectiveBound extent.toNat kerf.toNat relief) := by
  cases relief <;> rfl

theorem effective_axis_bound_optimized_refines (extent kerf : BitVec 32) (relief : Bool) :
    effective_axis_bound_optimized extent kerf relief =
      some (effectiveBound extent.toNat kerf.toNat relief) := by
  cases relief <;> rfl

theorem fits_trimmed_axis_checked_refines (start extent trimLow trimHigh stock : BitVec 32) :
    fits_trimmed_axis_checked start extent trimLow trimHigh stock =
      some (decide (trimmedAxis start.toNat extent.toNat trimLow.toNat trimHigh.toNat stock.toNat)) := by
  obtain ⟨first, second⟩ := widened_sums start extent trimHigh
  by_cases h : trimLow.toNat ≤ start.toNat <;>
    simp [fits_trimmed_axis_checked, trimmedAxis, h, Nat.mod_eq_of_lt first,
      Nat.mod_eq_of_lt second, Nat.not_le_of_lt first, Nat.not_le_of_lt second]

theorem fits_trimmed_axis_optimized_refines (start extent trimLow trimHigh stock : BitVec 32) :
    fits_trimmed_axis_optimized start extent trimLow trimHigh stock =
      some (decide (trimmedAxis start.toNat extent.toNat trimLow.toNat trimHigh.toNat stock.toNat)) := by
  obtain ⟨first, second⟩ := widened_sums start extent trimHigh
  by_cases h : trimLow.toNat ≤ start.toNat <;>
    simp [fits_trimmed_axis_optimized, trimmedAxis, h, Nat.mod_eq_of_lt first,
      Nat.mod_eq_of_lt second]

theorem area_u64_checked_refines (width height : BitVec 32) :
    area_u64_checked width height = some (width.toNat * height.toNat) := by
  have bound := widened_product width height
  simp [area_u64_checked, Nat.not_le_of_lt bound, Nat.mod_eq_of_lt bound]

theorem area_u64_optimized_refines (width height : BitVec 32) :
    area_u64_optimized width height = some (width.toNat * height.toNat) := by
  simp [area_u64_optimized, Nat.mod_eq_of_lt (widened_product width height)]

theorem scale_load_limit_refines (w h copies : BitVec 32) :
    scale_load_limit_checked w h copies = some (ScaleLoad.limit w.toNat h.toNat copies.toNat) ∧
    scale_load_limit_optimized w h copies = some (ScaleLoad.limit w.toNat h.toNat copies.toNat) := by
  have side (x : BitVec 32) := Nat.mul_le_mul_left 6 (Nat.le_of_lt x.isLt)
  have axis (x : BitVec 32) : 6 * x.toNat < 2^128 :=
    Nat.lt_of_le_of_lt (side x) (by decide)
  have area : 6 * w.toNat * (6 * h.toNat) < 2^128 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (side w) (side h)) (by decide)
  have total := ScaleLoad.limit_fits w h copies
  unfold ScaleLoad.limit at total ⊢
  simp [scale_load_limit_checked, scale_load_limit_optimized,
    Nat.not_le_of_lt (axis w), Nat.not_le_of_lt (axis h), Nat.not_le_of_lt area,
    Nat.not_le_of_lt total, Nat.mod_eq_of_lt (axis w), Nat.mod_eq_of_lt (axis h),
    Nat.mod_eq_of_lt area, Nat.mod_eq_of_lt total]

/-- Bounds.sheet_count_product_fits supplies the range precondition.
Both builds take exactly the branch in Bounds.sheet_count_scan. -/
theorem exceeds_sheet_count_refines (load best capacity : BitVec 128)
    (fits : best.toNat * capacity.toNat < 2^128) :
    exceeds_sheet_count_checked load best capacity =
      some (decide (best.toNat * capacity.toNat < load.toNat)) ∧
    exceeds_sheet_count_optimized load best capacity =
      some (decide (best.toNat * capacity.toNat < load.toNat)) := by
  simp [exceeds_sheet_count_checked, exceeds_sheet_count_optimized,
    Nat.not_le_of_lt fits, Nat.mod_eq_of_lt fits]

theorem add_charge_u32_refines (n x y u v : BitVec 32)
    (first : x.toNat * y.toNat < 2^32) (second : u.toNat * v.toNat < 2^32)
    (total : n.toNat + ScaleLoad.charge x.toNat y.toNat u.toNat v.toNat < 2^32) :
    add_charge_u32_checked n x y u v =
      some (n.toNat + ScaleLoad.charge x.toNat y.toNat u.toNat v.toNat) ∧
    add_charge_u32_optimized n x y u v =
      some (n.toNat + ScaleLoad.charge x.toNat y.toNat u.toNat v.toNat) := by
  by_cases le : x.toNat * y.toNat ≤ u.toNat * v.toNat <;>
    simp only [ScaleLoad.charge, Nat.min_def, le, ite_true, ite_false] at total ⊢ <;>
    simp [add_charge_u32_checked, add_charge_u32_optimized, le, Nat.not_le_of_lt first,
      Nat.not_le_of_lt second, Nat.mod_eq_of_lt first, Nat.mod_eq_of_lt second,
      Nat.mod_eq_of_lt total, Nat.not_le_of_lt total]

theorem add_charge_u64_refines (n x y u v : BitVec 64)
    (first : x.toNat * y.toNat < 2^64) (second : u.toNat * v.toNat < 2^64)
    (total : n.toNat + ScaleLoad.charge x.toNat y.toNat u.toNat v.toNat < 2^64) :
    add_charge_u64_checked n x y u v =
      some (n.toNat + ScaleLoad.charge x.toNat y.toNat u.toNat v.toNat) ∧
    add_charge_u64_optimized n x y u v =
      some (n.toNat + ScaleLoad.charge x.toNat y.toNat u.toNat v.toNat) := by
  by_cases le : x.toNat * y.toNat ≤ u.toNat * v.toNat <;>
    simp only [ScaleLoad.charge, Nat.min_def, le, ite_true, ite_false] at total ⊢ <;>
    simp [add_charge_u64_checked, add_charge_u64_optimized, le, Nat.not_le_of_lt first,
      Nat.not_le_of_lt second, Nat.mod_eq_of_lt first, Nat.mod_eq_of_lt second,
      Nat.mod_eq_of_lt total, Nat.not_le_of_lt total]

theorem scale_threshold_checked_refines (length threshold capacity : BitVec 32)
    (h : threshold.toNat ≤ capacity.toNat) :
    scale_threshold_checked length threshold capacity =
      some (thresholdScale length.toNat threshold.toNat capacity.toNat) := by
  by_cases small : length.toNat < threshold.toNat <;>
    simp [scale_threshold_checked, thresholdScale, small, Nat.not_lt_of_ge h]
  split <;> rfl

theorem scale_threshold_optimized_refines (length threshold capacity : BitVec 32)
    (h : threshold.toNat ≤ capacity.toNat) :
    scale_threshold_optimized length threshold capacity =
      some (thresholdScale length.toNat threshold.toNat capacity.toNat) := by
  by_cases small : length.toNat < threshold.toNat <;>
    simp [scale_threshold_optimized, thresholdScale, small, Nat.not_lt_of_ge h]
  split <;> rfl

theorem scale_floor_checked_refines (length divisor : BitVec 32) (h : 0 < divisor.toNat) :
    scale_floor_checked length divisor = some (length.toNat / divisor.toNat) := by
  simp [scale_floor_checked, Nat.ne_of_gt h]

theorem scale_floor_optimized_refines (length divisor : BitVec 32) (h : 0 < divisor.toNat) :
    scale_floor_optimized length divisor = some (length.toNat / divisor.toNat) := by
  simp [scale_floor_optimized, Nat.ne_of_gt h]

theorem scale_floor_rejects_zero (length : BitVec 32) :
    scale_floor_checked length 0 = none ∧ scale_floor_optimized length 0 = none := by
  simp [scale_floor_checked, scale_floor_optimized]

theorem scale_threshold_checked_rejects_underflow (length threshold capacity : BitVec 32)
    (h : capacity.toNat < threshold.toNat) (large : threshold.toNat ≤ length.toNat) :
    scale_threshold_checked length threshold capacity = none := by
  simp [scale_threshold_checked, h, Nat.not_lt_of_ge large]

end Packing.RustProduction

open Lean Packing.RustProduction

run_cmd do
  let env ← getEnv
  let standard := [`propext, `Quot.sound, `Classical.choice]
  let mut audited := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if info.isAxiom then
        throwError "unexpected local axiom {name}"
      if info.isTheorem then
        for dependency in ← Lean.collectAxioms name do
          unless standard.contains dependency do
            throwError "unexpected axiom {dependency} in {name}"
        audited := audited + 1
  if audited == 0 then
    throwError "no local RustProduction theorems audited"
