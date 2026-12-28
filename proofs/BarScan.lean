import Lean

set_option warningAsError true

namespace Packing.BarScan

/-- Every open bar already contains a cut. The next cut pays exactly one gap. -/
def scannedWaste (capacity length kerf used : Nat) : Option Nat :=
  if used + length + kerf ≤ capacity then some (capacity - used - (length + kerf)) else none

def cachedWaste (length kerf remaining : Nat) : Option Nat :=
  if length + kerf ≤ remaining then some (remaining - (length + kerf)) else none

theorem same_waste (capacity length kerf used : Nat) (positive : 0 < length) :
    cachedWaste length kerf (capacity - used) = scannedWaste capacity length kerf used := by
  have fits : length + kerf ≤ capacity - used ↔ used + length + kerf ≤ capacity := by omega
  simp only [cachedWaste, scannedWaste, fits]

inductive Move where
  | existing (index : Nat)
  | fresh
  | shortage

/-- The ordered scores retain every bar's index, including ties and failed fits.
    The same argument works for first fit and for the first minimum waste. -/
abbrev Selector := List (Option Nat) → Option Nat

def choose (pick : Selector) (available : Option Nat) (capacity length : Nat)
    (scores : List (Option Nat)) : Move :=
  match pick scores with
  | some i => .existing i
  | none =>
    if length > capacity ∨ available.any (· ≤ scores.length) then .shortage else .fresh

def addUsed (used : List Nat) (length kerf : Nat) : Move → List Nat
  | .existing i => used.modify i (· + length + kerf)
  | .fresh => used ++ [length]
  | .shortage => used

def spendRoom (rooms : List Nat) (capacity length kerf : Nat) : Move → List Nat
  | .existing i => rooms.modify i (· - (length + kerf))
  | .fresh => rooms ++ [capacity - length]
  | .shortage => rooms

/-- Starting with no bars and fewer cuts than slots, even opening a new bar
    at every step leaves the active prefix within the fixed buffer. -/
theorem slots_preserved (rooms : List Nat) (capacity length kerf slots todo : Nat) (move : Move)
    (before : rooms.length + (todo + 1) < slots) :
    (spendRoom rooms capacity length kerf move).length + todo < slots := by
  cases move <;> simp [spendRoom] <;> omega

theorem refresh (capacity length kerf : Nat) (used : List Nat) (move : Move) :
    spendRoom (used.map (capacity - ·)) capacity length kerf move =
      (addUsed used length kerf move).map (capacity - ·) := by
  cases move with
  | fresh | shortage => simp [spendRoom, addUsed]
  | existing i =>
    induction used generalizing i with
    | nil => simp [spendRoom, addUsed]
    | cons bar bars ih =>
      cases i with
      | zero => simp [spendRoom, addUsed, Nat.sub_sub, Nat.add_assoc]
      | succ i => simp [spendRoom, addUsed] at ih ⊢; exact ih i

def scanned (pick : Selector) (available : Option Nat) (capacity kerf : Nat) :
    List Nat → List Nat → List Move
  | _, [] => []
  | used, length :: cuts =>
    let move := choose pick available capacity length (used.map (scannedWaste capacity length kerf))
    move :: scanned pick available capacity kerf (addUsed used length kerf move) cuts

def cached (pick : Selector) (available : Option Nat) (capacity kerf : Nat) :
    List Nat → List Nat → List Move
  | _, [] => []
  | rooms, length :: cuts =>
    let move := choose pick available capacity length (rooms.map (cachedWaste length kerf))
    move :: cached pick available capacity kerf (spendRoom rooms capacity length kerf move) cuts

/-- Every cut goes to the same bar or shortage list, in the same order, even
    when a short cut fits after a longer cut has exhausted the inventory. -/
theorem same_moves (pick : Selector) (available : Option Nat) (capacity kerf : Nat)
    (used cuts : List Nat) (positive : ∀ length ∈ cuts, 0 < length) :
    cached pick available capacity kerf (used.map (capacity - ·)) cuts =
      scanned pick available capacity kerf used cuts := by
  induction cuts generalizing used with
  | nil => rfl
  | cons length cuts ih =>
    have scores : cachedWaste length kerf ∘ (capacity - ·) = scannedWaste capacity length kerf :=
      funext fun bar => same_waste capacity length kerf bar (positive length (by simp))
    simp only [cached, scanned, List.map_map, scores, refresh]
    rw [ih _ (fun l h => positive l (List.mem_cons_of_mem _ h))]

end Packing.BarScan
