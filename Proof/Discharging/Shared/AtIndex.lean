import DFlat.Flat.Stage

namespace DFlat.Flat
open Plane Rules Cartwheel

def readLabel (code i : Nat) := (code >>> (6*i)) % 64
def decodeLabels (code : Nat) := (List.range 32).map (readLabel code)

def checkIndexed (want : Bool) (s : State) (code : Nat) : Test → Bool
  | .leaf v => v == want
  | .cut op a b =>
    let i := if op/3 < 32 then readLabel code (op/3) else 5*s.word.length+1
    i ≤ 5*s.word.length &&
      ((op%3+5 < s.lo i || checkIndexed want s code a) &&
       (s.hi i ≤ op%3+5 || checkIndexed want s code b))

theorem indexed_eq (want : Bool) (s : State) (code : Nat) (t : Test) :
    checkIndexed want s code t = t.check want s (decodeLabels code) := by
  induction t with
  | leaf v => rfl
  | cut op a b ih jh =>
    simp only [checkIndexed, Test.check, ih, jh, decodeLabels, List.getElem?_map]
    by_cases inRange : op/3 < 32 <;> simp [inRange]

structure LabelChart where
  word : List Nat
  forward : List Nat
  backward : List Nat
  direct : forward.map decodeLabels = (Rules.Wheel.rim word.length).map fun i => Edge.labels word i false
  reverse : backward.map decodeLabels = (Rules.Wheel.rim word.length).map fun i => Edge.labels word i true
  sound : Edge.soundWord word = true

def LabelChart.labels (c : LabelChart) (i : Nat) (back : Bool) :=
  ((if back then c.backward else c.forward)[i-1]?).getD 0

theorem LabelChart.labels_correct (c : LabelChart) {i : Nat} (hi : i ∈ Rules.Wheel.rim c.word.length)
    (back : Bool) : decodeLabels (c.labels i back) = Edge.labels c.word i back := by
  obtain ⟨j,lt,eq⟩ := List.mem_range'.mp hi
  have ej : i - 1 = j := by omega
  have lookup : (Rules.Wheel.rim c.word.length)[i-1]? = some i := by
    simp [Rules.Wheel.rim, lt, eq, Nat.add_comm]
  have listEq : (if back then c.backward else c.forward).map decodeLabels =
      (Rules.Wheel.rim c.word.length).map (fun i => Edge.labels c.word i back) := by
    cases back
    · exact c.direct
    · exact c.reverse
  have h := congrArg (fun l : List (List Nat) => l[i-1]?) listEq
  simp only [List.getElem?_map, lookup, Option.map_some] at h
  unfold LabelChart.labels
  cases code : (if back then c.backward else c.forward)[i-1]? with
  | none => simp [code] at h
  | some v =>
    simpa [code] using h

def chartAccept (t : Test) (s : State) (c : LabelChart) :=
  (Rules.Wheel.rim s.word.length).all fun j =>
    !s.heavy j || checkIndexed false s (c.labels j true) t

theorem chartAccept_ok {t : Test} {s : State} {c : LabelChart}
    (word : c.word = s.word) (ok : chartAccept t s c = true) : s.accept t = true := by
  refine Bool.and_eq_true_iff.mpr ⟨word ▸ c.sound, List.all_eq_true.mpr ?_⟩
  intro i hi
  have h := List.all_eq_true.mp ok i hi
  have hc : i ∈ Rules.Wheel.rim c.word.length := word.symm ▸ hi
  rw [indexed_eq, c.labels_correct hc, word] at h
  exact h

def chartCut (t : Test) (s : State) (c : LabelChart) (i : Nat) :=
  ((Rules.Wheel.rim s.word.length).contains i && s.heavy i) &&
    checkIndexed true s (c.labels i false) t

theorem chartCut_ok {t : Test} {s : State} {c : LabelChart} {i : Nat}
    (word : c.word = s.word) (ok : chartCut t s c i = true) : s.cutAt t i = true := by
  obtain ⟨h,test⟩ := Bool.and_eq_true_iff.mp ok
  have hi := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).1
  have hc : i ∈ Rules.Wheel.rim c.word.length := word.symm ▸ hi
  rw [indexed_eq, c.labels_correct hc, word] at test
  exact Bool.and_eq_true_iff.mpr ⟨h,test⟩

def screenIndexed (charts : List LabelChart) (t : Test) : List State → Nat → List State → Bool
  | [], _, ys => ys.isEmpty
  | x::xs, code, ys =>
    match charts.find? (fun c => c.word == x.word) with
    | none => false
    | some c =>
      chartAccept t x c &&
      (if code%16 = 0 then
        match ys with
        | [] => false
        | y::zs => (x.word == y.word && x.bits == y.bits) && screenIndexed charts t xs (code/16) zs
      else chartCut t x c (code%16) && screenIndexed charts t xs (code/16) ys)

theorem screenIndexed_ok {charts : List LabelChart} {t : Test} {xs ys : List State}
    {code : Nat} (h : screenIndexed charts t xs code ys = true) : screen t xs code ys = true := by
  induction xs generalizing code ys with
  | nil => exact h
  | cons x xs ih =>
    rw [screen.eq_def]
    cases e : charts.find? (fun c => c.word == x.word) with
    | none => rw [screenIndexed.eq_def] at h; dsimp only at h; rw [e] at h; contradiction
    | some c =>
      rw [screenIndexed.eq_def] at h; dsimp only at h; rw [e] at h
      have word : c.word = x.word := beq_iff_eq.mp (List.find?_some (p := fun (c : LabelChart) => c.word == x.word) e)
      obtain ⟨accept,tail⟩ := Bool.and_eq_true_iff.mp h
      refine Bool.and_eq_true_iff.mpr ⟨chartAccept_ok word accept,?_⟩
      by_cases zero : code % 16 = 0 <;> simp only [zero, ite_true, ite_false] at tail ⊢
      · cases ys with
        | nil => exact tail
        | cons y zs =>
          obtain ⟨same,more⟩ := Bool.and_eq_true_iff.mp tail
          exact Bool.and_eq_true_iff.mpr ⟨same,ih more⟩
      · obtain ⟨cut,more⟩ := Bool.and_eq_true_iff.mp tail
        exact Bool.and_eq_true_iff.mpr ⟨chartCut_ok word cut,ih more⟩

theorem checkedIndexed {t : Test} {xs ys} (charts) (code)
    (ok : screenIndexed charts t xs code ys = true) : Stage t xs ys :=
  checked code (screenIndexed_ok ok)

end DFlat.Flat
