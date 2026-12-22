import StaticCorners
import DFlat.Cartwheel.TenNet

namespace DFlat.Cartwheel.Tree.Packet
open Minor

abbrev Columns := Index Nat

def column (t : Columns) (atom : Nat) := (t.get atom).getD 0

def span (lo hi : Nat) := ((1 <<< (hi-lo))-1) <<< lo

theorem span_bit (lo hi lane : Nat) :
    (span lo hi).testBit lane = decide (lo ≤ lane ∧ lane < hi) := by
  simp only [span,Nat.one_shiftLeft,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

def maskOf (atoms : List Nat) := union (atoms.map (fun n => 2^n))

theorem maskOf_bit (atoms : List Nat) (n : Nat) :
    (maskOf atoms).testBit n = decide (n ∈ atoms) := by
  induction atoms with
  | nil => simp [maskOf,union]
  | cons a atoms ih =>
    simp only [maskOf, List.map_cons, union, List.foldr_cons, Nat.testBit_or,
      Nat.testBit_two_pow]
    change (decide (a = n) || (maskOf atoms).testBit n) = decide (n ∈ a::atoms)
    rw [ih]
    simp [List.mem_cons,eq_comm]

def addColumn (t : Columns) (atom lanes : Nat) :=
  t.alter atom fun prev => some (prev.getD 0 ||| lanes)

theorem addColumn_eq (t : Columns) (p q lanes : Nat) :
    column (addColumn t p lanes) q = (column t q ||| (if p=q then lanes else 0)) := by
  simp only [column,addColumn,Index.get_alter]
  by_cases h : p=q <;> simp [h]

def lowerAtoms (i k : Nat) :=
  (List.range 10).filterMap fun j => if k ≤ j then some (20*i+2*j) else none

def upperAtoms (i k : Nat) :=
  (List.range 10).filterMap fun j => if j ≤ k then some (20*i+2*j+1) else none

theorem maskOf_lower (i k : Nat) : maskOf (lowerAtoms i k) = below i k := by
  unfold lowerAtoms below maskOf
  generalize List.range 10 = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons,List.map_cons,union,List.foldr_cons] at ih ⊢
    by_cases h : k ≤ x <;> simp [h,ih]

theorem maskOf_upper (i k : Nat) : maskOf (upperAtoms i k) = above i k := by
  unfold upperAtoms above maskOf
  generalize List.range 10 = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons,List.map_cons,union,List.foldr_cons] at ih ⊢
    by_cases h : x ≤ k <;> simp [h,ih]

/-- A certified non-charge leaf contributes no lane to the charge packet. -/
inductive Shape where
  | charge
  | other
  | fork (split : Nat) (l r : Shape)

def Shape.count : Shape → Nat
  | .charge => 1
  | .other => 0
  | .fork _ l r => l.count + r.count

def Shape.state (s lane : Nat) : Shape → Nat
  | .charge => s
  | .other => s
  | .fork id l r =>
    if lane < l.count then l.state (left s id) lane
    else r.state (right s id) (lane-l.count)

theorem Shape.state_or (tree : Shape) (s u lane : Nat) :
    tree.state (s ||| u) lane = s ||| tree.state u lane := by
  induction tree generalizing s u lane with
  | charge => rfl
  | other => rfl
  | fork id l r il ir =>
    simp only [Shape.state,left,right,Nat.or_assoc]
    split
    · exact il _ _ _
    · exact ir _ _ _

end DFlat.Cartwheel.Tree.Packet
