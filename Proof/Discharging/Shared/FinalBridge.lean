import DFlat.Flat.FinalCheck

namespace DFlat.Flat
open Rules.Wheel

/-! Equality of a cache with the original candidate masks. This does not
assume masks computed by external code. Every entry is checked once. -/
noncomputable def endpoints (A : List State) :=
  A.flatMap fun r => ((rim r.word.length).filter r.heavy).map fun j => (r,j)

noncomputable def rebuild (A : List State) (ms : List Nat) :=
  (endpoints A).zipWith (fun p m => (p.1,p.2,m)) ms

theorem masks_eq {A : List State} {ms : List Nat}
    (h : (candidates A).map (fun t => t.2.2) = ms) :
    rebuild A ms = candidates A := by
  have ends : endpoints A = (candidates A).map fun p => (p.1,p.2.1) := by
    simp only [endpoints,candidates,List.map_flatMap,List.map_map,Function.comp_def]
  rw [rebuild,ends,← h]
  generalize candidates A = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.map_cons,List.zipWith_cons_cons,ih]

noncomputable def quick (A : List State) (ms : List Nat) (pair : State × Nat) :=
  let s := pair.1
  let i := pair.2
  i == 0 || (((rim s.word.length).contains i && s.heavy i) &&
  (rebuild A ms).all (fun p => mask s i false &&& p.2.2 != 0 || foundPair s i p.1 p.2.1))

theorem quick_eq {A : List State} {ms : List Nat}
    (h : (candidates A).map (fun t => t.2.2) = ms) : quick A ms = checkOne A := by
  funext p
  simp only [quick,checkOne,dropState,masks_eq h]

end DFlat.Flat
