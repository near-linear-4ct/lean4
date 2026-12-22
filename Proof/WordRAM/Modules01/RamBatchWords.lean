import RamStreamSpec

/-! In a vertex-major batch, the first block per vertex belongs to the
cycle search. The following blocks belong to the patch descriptors in order. -/

namespace DFlat.Ram.Local
open Plane Plane.Rotation

structure Descriptor where
  g : Trace.Patch
  a : Structure.Spoke
  l : List Structure.Spoke
  belt : Structure.Belt g a l

variable {n m f : ℕ} {G : Rotation n m f}

def blocksAt (ds : List Descriptor) (r : G.Rows) (x : Fin (n+1)) : List (List ℕ) :=
  cycleWords r x :: ds.map (fun d => patchWords r d.g d.a d.l x)

/-- Take block `j`, then every `stride`-th block, and concatenate their words. -/
def column (stride j : ℕ) (blocks : List (List ℕ)) : List ℕ :=
  (blocks[j]?).getD [] ++
    if 0 < stride ∧ 0 < blocks.length then column stride j (blocks.drop stride) else []
termination_by blocks.length
decreasing_by
  rw [List.length_drop]
  omega

private theorem column_flatMap {α : Type} (xs : List α) (blocks : α → List (List ℕ))
    {stride j : ℕ} (size : ∀ x, (blocks x).length = stride) (hj : j < stride) :
    column stride j (xs.flatMap blocks) =
      xs.flatMap (fun x => ((blocks x)[j]?).getD []) := by
  induction xs with
  | nil => simp [column]
  | cons x xs ih =>
    have more : 0 < (blocks x ++ xs.flatMap blocks).length := by simp [size]; omega
    have drop : (blocks x ++ xs.flatMap blocks).drop stride = xs.flatMap blocks := by
      rw [← size x, List.drop_left]
    have here : j < (blocks x).length := (size x).symm ▸ hj
    rw [List.flatMap_cons, List.flatMap_cons, column, ite_eq_left ⟨by omega, more⟩,
      drop, List.getElem?_append_left here, ih]

theorem cycle_column (ds : List Descriptor) (r : G.Rows) :
    column (ds.length + 1) 0 ((List.finRange (n+1)).flatMap (blocksAt ds r)) =
      r.search.flatMap encodeCycle := by
  rw [column_flatMap _ _ (fun x => by simp [blocksAt]) (by omega), ← cycleWords_all r]
  simp [blocksAt]

theorem patch_column (ds : List Descriptor) (r : G.Rows) (i : Fin ds.length) :
    let d := ds[i]
    column (ds.length + 1) (i.val + 1) ((List.finRange (n+1)).flatMap (blocksAt ds r)) =
      ((Find.candidates r d.g d.a d.l).filter (inducedAt r d.g)).flatMap (record d.g) := by
  dsimp only
  rw [column_flatMap _ _ (fun x => by simp [blocksAt]) (by omega), ← patchWords_all]
  simp [blocksAt]

end DFlat.Ram.Local
