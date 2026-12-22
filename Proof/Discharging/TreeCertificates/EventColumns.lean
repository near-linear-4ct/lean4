import Columns
namespace DFlat.Cartwheel.Tree.Packet
open Minor

def eventKeys (p : Nat) :=
  (List.range 4).filterMap fun k =>
    let event := 4*(p/20)+k
    if p%2=0 then
      if k+5 ≤ p/2%10 then some (2*event) else none
    else
      if p/2%10 ≤ k+5 then some (2*event+1) else none

private theorem mem_keys_lower (id p : Nat) :
    (2*id) ∈ eventKeys p ↔ (below (id/4) (id%4+5)).testBit p = true := by
  rw [← maskOf_lower,maskOf_bit,decide_eq_true_eq]
  simp only [eventKeys,lowerAtoms,List.mem_filterMap,List.mem_range]
  constructor
  · rintro ⟨k,hk,e⟩
    split at e <;> rename_i hp
    · split at e
      · next ht =>
        have eq : 2*(4*(p/20)+k) = 2*id := Option.some.inj e
        exact ⟨p/2%10, by omega, ite_eq_left (by omega : id % 4 + 5 ≤ p/2%10) |>.trans (congrArg some (by omega))⟩
      · contradiction
    · split at e
      · have eq := Option.some.inj e
        omega
      · contradiction
  · rintro ⟨j,hj,e⟩
    split at e
    · next ht =>
      have eq := Option.some.inj e
      refine ⟨id%4,by omega,?_⟩
      simp [show p % 2 = 0 by omega, show id%4+5 ≤ p/2%10 by omega, show 4*(p/20)+id%4=id by omega]
    · contradiction

private theorem mem_keys_upper (id p : Nat) :
    (2*id+1) ∈ eventKeys p ↔ (above (id/4) (id%4+5)).testBit p = true := by
  rw [← maskOf_upper,maskOf_bit,decide_eq_true_eq]
  simp only [eventKeys,upperAtoms,List.mem_filterMap,List.mem_range]
  constructor
  · rintro ⟨k,hk,e⟩
    split at e <;> rename_i hp
    · split at e
      · have eq := Option.some.inj e
        omega
      · contradiction
    · split at e
      · next ht =>
        have eq : 2*(4*(p/20)+k)+1 = 2*id+1 := Option.some.inj e
        exact ⟨p/2%10, by omega, ite_eq_left (by omega : p/2%10 ≤ id%4+5) |>.trans (congrArg some (by omega))⟩
      · contradiction
  · rintro ⟨j,hj,e⟩
    split at e
    · next ht =>
      have eq := Option.some.inj e
      refine ⟨id%4,by omega,?_⟩
      simp [show p % 2 ≠ 0 by omega, show p/2%10 ≤ id%4+5 by omega, show 4*(p/20)+id%4=id by omega]
    · contradiction

def readKeys (t : Columns) (ks : List Nat) := ks.foldr (fun k acc => column t k ||| acc) 0

def eventColumn (t : Columns) (p : Nat) := readKeys t (eventKeys p)

private theorem readKeys_add (t : Columns) (ks : List Nat) (id lanes lane : Nat) :
    (readKeys (addColumn t id lanes) ks).testBit lane =
      ((readKeys t ks).testBit lane || (decide (id ∈ ks) && lanes.testBit lane)) := by
  induction ks with
  | nil => simp [readKeys]
  | cons k ks ih =>
    change (column (addColumn t id lanes) k ||| readKeys (addColumn t id lanes) ks).testBit lane =
      ((column t k ||| readKeys t ks).testBit lane || (decide (id ∈ k::ks) && lanes.testBit lane))
    rw [Nat.testBit_or,Nat.testBit_or,ih,addColumn_eq,Nat.testBit_or]
    by_cases h : id=k
    · simp [h]
      cases (column t k).testBit lane <;> cases (readKeys t ks).testBit lane <;>
        cases lanes.testBit lane <;> simp
    · simp [h,Bool.or_assoc]

theorem eventColumn_add_lower (t : Columns) (id lanes atom lane : Nat) :
    (eventColumn (addColumn t (2*id) lanes) atom).testBit lane =
      ((eventColumn t atom).testBit lane ||
        ((below (id/4) (id%4+5)).testBit atom && lanes.testBit lane)) := by
  rw [eventColumn,readKeys_add]
  have eq : decide ((2*id) ∈ eventKeys atom) = (below (id/4) (id%4+5)).testBit atom := by
    apply Bool.eq_iff_iff.mpr
    simp [mem_keys_lower]
  rw [eq]
  rfl

theorem eventColumn_add_upper (t : Columns) (id lanes atom lane : Nat) :
    (eventColumn (addColumn t (2*id+1) lanes) atom).testBit lane =
      ((eventColumn t atom).testBit lane ||
        ((above (id/4) (id%4+5)).testBit atom && lanes.testBit lane)) := by
  rw [eventColumn,readKeys_add]
  have eq : decide ((2*id+1) ∈ eventKeys atom) = (above (id/4) (id%4+5)).testBit atom := by
    apply Bool.eq_iff_iff.mpr
    simp [mem_keys_upper]
  rw [eq]
  rfl

def Shape.emitEvents (start : Nat) (t : Columns) : Shape → Nat × Columns
  | .charge => (start+1,t)
  | .other => (start,t)
  | .fork id l r =>
    let (middle, lt) := l.emitEvents start t
    let (stop,rt) := r.emitEvents middle lt
    let afterLeft := addColumn rt (2*id) (span start middle)
    (stop,addColumn afterLeft (2*id+1) (span middle stop))

theorem Shape.emitEvents_count (tree : Shape) (start : Nat) (t : Columns) :
    (tree.emitEvents start t).1 = start + tree.count := by
  induction tree generalizing start t with
  | charge => rfl
  | other => simp [Shape.emitEvents,Shape.count]
  | fork id l r il ir =>
    simp only [Shape.emitEvents,Shape.count]
    rw [ir,il,Nat.add_assoc]

theorem Shape.emitEvents_bit (tree : Shape) (start : Nat) (t : Columns) (lane atom : Nat) :
    (eventColumn (tree.emitEvents start t).2 atom).testBit lane =
      ((eventColumn t atom).testBit lane || if start ≤ lane ∧ lane < start + tree.count then
        (tree.state 0 (lane-start)).testBit atom else false) := by
  induction tree generalizing start t with
  | charge =>
    simp [Shape.emitEvents,Shape.count,Shape.state]
  | other =>
    simp [Shape.emitEvents,Shape.count,Shape.state,Nat.zero_testBit]
  | fork id l r il ir =>
    simp only [Shape.emitEvents,Shape.count]
    rw [eventColumn_add_upper,eventColumn_add_lower,ir,il]
    simp only [Shape.emitEvents_count,span_bit,Shape.state,left,right,Nat.zero_or,Nat.add_assoc]
    by_cases h0 : start ≤ lane
    · by_cases h1 : lane < start+l.count
      · have hl : lane - start < l.count := by omega
        have h2 : lane < start + (l.count+r.count) := by omega
        have e : ¬ start + l.count ≤ lane := by omega
        have hs := l.state_or (below (id/4) (id%4+5)) 0 (lane-start)
        simp only [Nat.or_zero] at hs
        simp [h0,h1,hl,h2,e,hs,Nat.testBit_or,Bool.or_comm,Bool.or_left_comm]
      · have e : start + l.count ≤ lane := by omega
        have el : ¬ lane - start < l.count := by omega
        have sub : lane - start - l.count = lane - (start + l.count) := by omega
        rw [sub]
        by_cases h2 : lane < start + (l.count+r.count)
        · have hs := r.state_or (above (id/4) (id%4+5)) 0 (lane-(start+l.count))
          simp only [Nat.or_zero] at hs
          simp [h0,h1,h2,e,el,hs,Nat.testBit_or,Bool.or_comm,Bool.or_left_comm]
        · simp [h0,h1,h2,e]
    · have h1 : ¬ start + l.count ≤ lane := by omega
      simp [h0,h1]

theorem eventColumn_nil (p : Nat) : eventColumn .nil p = 0 := by
  unfold eventColumn
  induction eventKeys p with
  | nil => rfl
  | cons k ks ih =>
    change column .nil k ||| readKeys .nil ks = 0
    simp [column,Index.get,ih]

end DFlat.Cartwheel.Tree.Packet
