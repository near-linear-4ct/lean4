import EventColumns
namespace DFlat.Cartwheel.Tree.Packet
open Minor

def cell (matrix width event : Nat) :=
  (matrix >>> (width*event)) &&& (2^width-1)

def matrixColumn (matrix width atom : Nat) :=
  (eventKeys atom).foldr (fun k acc => cell matrix width k ||| acc) 0

def insertSpan (matrix width event lo hi : Nat) :=
  matrix ||| (span lo hi <<< (width*event))

private theorem cell_lane (matrix width event lane : Nat) (hl : lane < width) :
    (cell matrix width event).testBit lane = matrix.testBit (width*event+lane) := by
  simp [cell,Nat.testBit_shiftRight,hl]

private theorem insertSpan_lane (matrix width p q lo hi lane : Nat) (hl : lane < width)
    (hh : hi ≤ width) :
    (cell (insertSpan matrix width p lo hi) width q).testBit lane =
      ((cell matrix width q).testBit lane || (decide (p=q) && (span lo hi).testBit lane)) := by
  simp only [cell_lane _ _ _ _ hl, insertSpan,Nat.testBit_or,Nat.testBit_shiftLeft]
  rcases Nat.lt_trichotomy p q with h | h | h
  · have e := Nat.mul_le_mul_left width (show p+1 ≤ q by omega)
    rw [Nat.mul_succ] at e
    have start : width*p ≤ width*q+lane := by omega
    have stop : width ≤ width*q+lane-width*p := by omega
    simp [start,span_bit,show ¬(lo ≤ width*q+lane-width*p ∧ width*q+lane-width*p < hi) by omega,
      show p≠q by omega]
  · subst q
    simp
  · have e := Nat.mul_le_mul_left width (show q+1 ≤ p by omega)
    rw [Nat.mul_succ] at e
    have start : ¬width*p ≤ width*q+lane := by omega
    simp [start,show p≠q by omega]

def Fits (width matrix : Nat) (idx : Columns) :=
  ∀ event lane, lane < width → (cell matrix width event).testBit lane = (column idx event).testBit lane

private theorem fits_insert {width matrix : Nat} {idx : Columns}
    (h : Fits width matrix idx) (event lo hi : Nat) (hh : hi ≤ width) :
    Fits width (insertSpan matrix width event lo hi) (addColumn idx event (span lo hi)) := by
  intro j lane hl
  rw [insertSpan_lane _ _ _ _ _ _ _ hl hh, h _ _ hl,addColumn_eq,Nat.testBit_or]
  by_cases e : event=j <;> simp [e]

private theorem fits_zero (width : Nat) : Fits width 0 .nil := by
  intro j lane hl
  simp [cell_lane _ _ _ _ hl,column,Index.get]

theorem matrixColumn_eq {width matrix : Nat} {idx : Columns}
    (h : Fits width matrix idx) (atom lane : Nat) (hl : lane < width) :
    (matrixColumn matrix width atom).testBit lane = (eventColumn idx atom).testBit lane := by
  unfold matrixColumn eventColumn readKeys
  generalize eventKeys atom = ks
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldr_cons,Nat.testBit_or,h k lane hl,ih]

def Shape.emitMatrix (width start matrix : Nat) : Shape → Nat × Nat
  | .charge => (start+1,matrix)
  | .other => (start,matrix)
  | .fork id l r =>
    let (middle,lm) := l.emitMatrix width start matrix
    let (stop,rm) := r.emitMatrix width middle lm
    let afterLeft := insertSpan rm width (2*id) start middle
    (stop,insertSpan afterLeft width (2*id+1) middle stop)

theorem Shape.emitMatrix_count (tree : Shape) (width start matrix : Nat) :
    (tree.emitMatrix width start matrix).1 = start + tree.count := by
  induction tree generalizing start matrix with
  | charge => rfl
  | other => simp [Shape.emitMatrix,Shape.count]
  | fork id l r il ir =>
    simp only [Shape.emitMatrix,Shape.count]
    rw [ir,il,Nat.add_assoc]

theorem Shape.emitMatrix_fits (tree : Shape) (width start matrix : Nat) (idx : Columns)
    (h : Fits width matrix idx) (bound : start+tree.count ≤ width) :
    Fits width (tree.emitMatrix width start matrix).2 (tree.emitEvents start idx).2 := by
  induction tree generalizing start matrix idx with
  | charge => exact h
  | other => exact h
  | fork id l r il ir =>
    simp only [Shape.emitMatrix,Shape.emitEvents]
    rw [l.emitMatrix_count,l.emitEvents_count,r.emitMatrix_count,r.emitEvents_count]
    have lb : start+l.count ≤ width := by simp only [Shape.count] at bound; omega
    have rb : start+l.count+r.count ≤ width := by simp only [Shape.count] at bound; omega
    have lf := il start matrix idx h lb
    have rf := ir (start+l.count) (l.emitMatrix width start matrix).2 (l.emitEvents start idx).2 lf rb
    exact fits_insert (fits_insert rf (2*id) start (start+l.count) lb) (2*id+1)
      (start+l.count) (start+l.count+r.count) rb

theorem matrixColumn_lane (tree : Shape) (atom lane : Nat) (hl : lane < tree.count) :
    (matrixColumn (tree.emitMatrix tree.count 0 0).2 tree.count atom).testBit lane =
      (tree.state 0 lane).testBit atom := by
  rw [matrixColumn_eq (tree.emitMatrix_fits _ _ _ _ (fits_zero _) (by omega)) _ _ hl]
  simp [Shape.emitEvents_bit,eventColumn_nil,hl]

end DFlat.Cartwheel.Tree.Packet
