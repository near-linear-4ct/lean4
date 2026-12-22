import DFlat.Flat.FinalMask
import DFlat.Flat.FinalData
import DFlat.Flat.PairData

namespace DFlat.Flat
open Rules.Wheel

abbrev Tag := State × Nat × State × Nat

def sameState (x y : State) := x.bits == y.bits && x.word == y.word

theorem same_of_true {s t : State} (h : sameState s t = true) : s = t := by
  cases s
  cases t
  simp_all [sameState]

def matchesPair (s : State) (i : Nat) (r : State) (j : Nat) (p : Tag) :=
  i == p.2.1 && j == p.2.2.2 && sameState s p.1 && sameState r p.2.2.1

theorem matchesPair_ok {s r : State} {i j : Nat} {p : Tag}
    (h : matchesPair s i r j p = true) : (s,i,r,j) = p := by
  obtain ⟨u,k,v,l⟩ := p
  simp only [matchesPair,Bool.and_eq_true,beq_iff_eq] at h
  rw [h.1.1.1,h.1.1.2,same_of_true h.1.2,same_of_true h.2]

def foundPair (s : State) (i : Nat) (r : State) (j : Nat) :=
  blockedPairs.any fun p => matchesPair s i r j p || matchesPair r j s i p

theorem foundPair_ok {s r : State} {i j : Nat} (h : foundPair s i r j = true) :
    (s,i,r,j) ∈ blockedPairs ∨ (r,j,s,i) ∈ blockedPairs := by
  obtain ⟨q,m,e⟩ := List.any_eq_true.mp h
  rcases Bool.or_eq_true_iff.mp e with h|h
  · exact Or.inl ((matchesPair_ok h).symm ▸ m)
  · exact Or.inr ((matchesPair_ok h).symm ▸ m)

def candidates (A : List State) :=
  A.flatMap fun r => ((rim r.word.length).filter r.heavy).map fun j => (r,j,mask r j true)

def dropState (A : List State) (s : State) (i : Nat) :=
  ((rim s.word.length).contains i && s.heavy i) &&
  (candidates A).all (fun p => mask s i false &&& p.2.2 != 0 || foundPair s i p.1 p.2.1)

theorem picked {A : List State} {s : State} {i : Nat} (h : dropState A s i = true) :
    i ∈ rim s.word.length ∧ s.heavy i = true ∧
    ∀ r ∈ A, ∀ j ∈ rim r.word.length, r.heavy j = true → PairStep s r i j = true →
      (s,i,r,j) ∈ blockedPairs ∨ (r,j,s,i) ∈ blockedPairs := by
  simp only [dropState,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro r mr j mj hr maybe
  have q := h.2 (r,j,mask r j true) (List.mem_flatMap.mpr
    ⟨r,mr,List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨mj,hr⟩,rfl⟩⟩)
  exact foundPair_ok ((Bool.or_eq_true_iff.mp q).resolve_left
    (fun neq => bne_iff_ne.mp neq (beq_iff_eq.mp maybe)))

def checkOne (A : List State) (p : State × Nat) :=
  p.2 == 0 || dropState A p.1 p.2

def removed (A : List State) (ps : List (State × Nat)) :=
  ∀ p ∈ ps, checkOne A p = true

theorem head_test {A : List State} {ps : List (State × Nat)} (k : Nat)
    (left : (ps.take k).all (checkOne A) = true)
    (right : removed A (ps.drop k)) : removed A ps := by
  intro p hp
  rw [← List.take_append_drop k ps] at hp
  exact (List.mem_append.mp hp).elim (List.all_eq_true.mp left p) (right p)

theorem none_left (A : List State) : removed A [] := by simp [removed]

def keep (A : List State) (choices : List Nat) :=
  ((A.zip choices).filter (fun p => p.2 == 0)).map Prod.fst

theorem reduced {A : List State} {choices : List Nat} (len : A.length = choices.length)
    (done : removed A (A.zip choices)) {s : State} (m : s ∈ A) :
    s ∈ keep A choices ∨ ∃ i, dropState A s i = true := by
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp m
  have bound : k < (A.zip choices).length := by simp [← len,hk]
  have e := List.getElem_mem (l:=A.zip choices) bound
  have t := done _ e
  rcases Bool.or_eq_true_iff.mp t with keepIt|discard
  · refine .inl (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨e,keepIt⟩,?_⟩)
    simp
  · rw [List.getElem_zip] at discard
    exact .inr ⟨_,discard⟩

theorem keep_subset {A : List State} {choices : List Nat} :
    keep A choices ⊆ A := by
  intro s h
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
  exact (List.of_mem_zip (List.mem_filter.mp m).1).1

end DFlat.Flat
