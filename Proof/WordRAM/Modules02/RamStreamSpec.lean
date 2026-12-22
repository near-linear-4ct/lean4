import RamCycleStream

/-! Interpret the RAM output streams on any complete set of incident
rows and recover the data recorded by their word encodings. -/

namespace DFlat.Ram.Local
open Physical Plane Plane.Rotation DFlat.Trace DFlat.Structure DFlat.Find

variable {n m f : ℕ} {G : Rotation n m f}

def inducedAt (r : G.Rows) (g : Patch) (v : Find.MapV n) : Bool :=
  (vertices g).all fun j => (vertices g).all fun k =>
    !(neighborsAt r (v j)).contains (v k) || (neighbors g j).contains k

def patchWords (r : G.Rows) (g : Patch) (a : Spoke) (l : List Spoke)
    (x : Fin (n+1)) : List ℕ :=
  let candidates := Find.enumerate r [a.1] (fun _ => x) (routes g 5)
  (candidates.filter (fun v => Find.check r g a l v && inducedAt r g v)).flatMap (record g)

def cycleWords (r : G.Rows) (x : Fin (n+1)) : List ℕ :=
  ((r.candidates x).filter r.check).flatMap encodeCycle

@[simp] theorem inducedAt_row (i : Site) (g : Patch) (v : Find.MapV i.n) :
    inducedAt (row i) g v = inducedTest i g v := rfl

@[simp] theorem patchWords_row (i : Site) (g : Patch) (a : Spoke) (l : List Spoke) (x : V i) :
    patchWords (row i) g a l x = patchStream i g a l x := rfl

@[simp] theorem cycleWords_row (i : Site) (x : V i) :
    cycleWords (row i) x = cycleStream i x := rfl

theorem cycleWords_all (r : G.Rows) :
    (List.finRange (n+1)).flatMap (cycleWords r) = r.search.flatMap encodeCycle := by
  simp only [Rows.search,List.filter_flatMap,List.flatMap_assoc]
  rfl

theorem patchWords_all (r : G.Rows) (g : Patch) (a : Spoke) (l : List Spoke) :
    (List.finRange (n+1)).flatMap (patchWords r g a l) =
      ((Find.candidates r g a l).filter (inducedAt r g)).flatMap (record g) := by
  simp only [Find.candidates,List.filter_filter,List.filter_flatMap,List.flatMap_assoc,
    Bool.and_comm]
  rfl

/-- The record fixes every vertex label indexed by the patch. -/
theorem record_eq_agrees {g : Patch} {v u : Find.MapV n} (h : record g v = record g u) :
    Find.agrees g v u := by
  intro j hj
  apply Fin.ext
  unfold record at h
  exact (List.map_inj_left.mp h j (List.mem_range.mpr hj)).symm

/-- The length word determines where each cycle ends, so both the order
of cycles and the order of darts in each cycle are preserved. -/
theorem encodeCycle_flatMap_injective (m : ℕ) :
    Function.Injective (fun xs : List (List (Plane.Dart m)) => xs.flatMap encodeCycle) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons ys yss => simp [encodeCycle] at h
  | cons xs xss ih =>
    intro ys h
    cases ys with
    | nil => simp [encodeCycle] at h
    | cons ys yss =>
      change xs.length :: (xs.map idx ++ xss.flatMap encodeCycle) =
        ys.length :: (ys.map idx ++ yss.flatMap encodeCycle) at h
      injection h with len records
      have head := congrArg (List.take xs.length) records
      rw [List.take_left' (by simp),List.take_left' (by simp [len])] at head
      have cycle : xs = ys := (List.map_inj_right (fun _ _ h => Add.code_injective h)).mp head
      subst ys
      have tail : xss = yss := ih (List.append_cancel_left records)
      rw [tail]

#print axioms cycleWords_all
#print axioms patchWords_all
#print axioms record_eq_agrees
#print axioms encodeCycle_flatMap_injective

end DFlat.Ram.Local
