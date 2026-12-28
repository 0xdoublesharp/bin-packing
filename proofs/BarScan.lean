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

/-- Leaves store room after the next gap, in bar opening order. -/
inductive RoomTree where
  | leaf (room : Nat)
  | branch (left right : RoomTree)

def RoomTree.leaves : RoomTree → List Nat
  | .leaf room => [room]
  | .branch l r => l.leaves ++ r.leaves

def RoomTree.maximum : RoomTree → Nat
  | .leaf room => room
  | .branch l r => max l.maximum r.maximum

def RoomTree.descend (length : Nat) : RoomTree → Nat
  | .leaf _ => 0
  | .branch l r =>
    if length ≤ l.maximum then l.descend length else r.descend length + l.leaves.length

def RoomTree.firstFit (tree : RoomTree) (length : Nat) : Option Nat :=
  if length ≤ tree.maximum then some (tree.descend length) else none

/-- A single root check followed by left-first descent finds the same index
    as a scan, including ties and the case where no bar fits. -/
theorem first_fit_eq_scan (tree : RoomTree) (length : Nat) :
    tree.firstFit length = tree.leaves.findIdx? (fun room => decide (length ≤ room)) := by
  unfold RoomTree.firstFit
  induction tree with
  | leaf room =>
    by_cases fits : length ≤ room <;> simp [RoomTree.maximum, RoomTree.descend, RoomTree.leaves, fits]
  | branch l r ihl ihr =>
    rw [RoomTree.leaves, List.findIdx?_append, ← ihl, ← ihr, RoomTree.maximum, RoomTree.descend]
    by_cases fits : length ≤ l.maximum
    · have root := Nat.le_trans fits (Nat.le_max_left _ r.maximum)
      simp only [ite_eq_left root, ite_eq_left fits, Option.some_or]
    · have right : length ≤ max l.maximum r.maximum ↔ length ≤ r.maximum := by omega
      simp only [ite_eq_right fits, right, Option.none_or]
      split <;> rfl

/-- An opening always has a slot, even if the index is limited to stock
    or to the incumbent's bar count. Each existing bar consumed at least one cut. -/
theorem indexed_opening {bars done cuts stock cap : Nat}
    (used : bars ≤ done) (pending : done < cuts)
    (available : bars < stock) (improves : bars < cap) :
    bars < min (min cuts stock) cap := by omega

/-- Unopened bars and padding to the next power of two cannot fit a positive cut. -/
theorem first_fit_padded (tree : RoomTree) (rooms : List Nat) (padding length : Nat)
    (layout : tree.leaves = rooms ++ List.replicate padding 0) (positive : 0 < length) :
    tree.firstFit length = rooms.findIdx? (fun room => decide (length ≤ room)) := by
  have miss : ¬ (0 < padding ∧ decide (length ≤ 0) = true) :=
    fun h => Nat.not_le_of_gt positive (of_decide_eq_true h.2)
  rw [first_fit_eq_scan, layout, List.findIdx?_append, List.findIdx?_replicate,
    ite_eq_right miss, Option.map_none, Option.or_none]

end Packing.BarScan
