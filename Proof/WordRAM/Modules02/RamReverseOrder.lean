import RamCellOrder

namespace DFlat.Ram.Peel
open GraphMinor.Compute Plane Plane.Rotation Plane.Rotation.Laminar Recurrence.Tree

variable {n e f : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))} {s : State}
    (o : Ordered G ds s)

theorem Ordered.reverse_perm (apart : Apart G ds) : o.cellPostorder.reverse.Perm o.cells :=
  (List.reverse_perm _).trans (o.cell_postorder_perm apart)

theorem Ordered.reverse_nodup (apart : Apart G ds) : o.cellPostorder.reverse.Nodup :=
  List.Nodup.of_map Cell.key (((o.reverse_perm apart).map Cell.key).nodup_iff.mpr (o.decomposition.keys_nodup apart))

theorem Ordered.reverse_parent_before (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (j : Fin o.cellPostorder.reverse.length) (parent : Part n ds) (hp : parent ∈ o.cells)
    (i : Label ds) (kid : i ∈ parent.kids) (key : (o.cellPostorder.reverse.get j).key = some i) :
    ∃ k : Fin o.cellPostorder.reverse.length, k.val < j.val ∧ o.cellPostorder.reverse.get k = parent := by
  let ord := o.cellPostorder.reverse
  have ranked : ord.Pairwise fun a b => ∀ i ∈ b.kids, a.key ≠ some i :=
    List.pairwise_reverse.mpr (o.cell_postorder_pairs tri obs free apart)
  obtain ⟨k,valid,here⟩ := List.mem_iff_getElem.mp ((o.reverse_perm apart).mem_iff.mpr hp)
  refine ⟨⟨k,valid⟩,?_,here⟩
  by_contra! no
  by_cases eq : j.val = k
  · have eq' : j = ⟨k,valid⟩ := Fin.ext eq
    have same : ord.get j = parent := (congrArg ord.get eq').trans here
    change (ord.get j).key = some i at key
    rw [same] at key
    exact o.decomposition.no_self hp ⟨i,kid,key⟩
  · have earlier : j.val < k := lt_of_le_of_ne no eq
    exact (List.pairwise_iff_getElem.mp ranked j.val k j.isLt valid earlier i (here.symm ▸ kid)) key

end DFlat.Ram.Peel
