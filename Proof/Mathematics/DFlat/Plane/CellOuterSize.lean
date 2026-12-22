import DFlat.Plane.CellExactDisk

/-! The outer rim has distinct compact labels. -/
namespace DFlat.Plane.Rotation.Laminar.CellLayout
open Tile Outside
variable {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {L : List (List (Dart e))} {root : Fin (n+1)} {D : Domains n L}
  {c : Part n L} {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}
  {cuts : ∀ i : Label L, Cut G root i.val} {r : G.Restriction H v keep}
  {p : Placement G c} (t : CellLayout p r cuts) (F : t.board.Filling) (q : Requests p)
  (apart : Apart G L) (j : Fin (l+1))

theorem outer_injective (faces : CellFaces D c cuts r) {i : Label L}
    (on : BoundaryFace r i.val (pieceSide c (cuts i)) j) (drop : q.drop i = none) :
    Function.Injective (fun a : Fin (rim (t.board.kind j)) =>
      t.project F q apart (t.old F (H.tail ((t.board.poly j).dart a.val)))) := by
  intro a b eq
  let x := H.tail ((t.board.poly j).dart a.val)
  let y := H.tail ((t.board.poly j).dart b.val)
  rcases (t.collapsed F q apart faces (t.old F x) (t.old F y)).mp eq with same|link
  · have named := congrArg (t.name F) same
    rw [t.name_old F x,t.name_old F y] at named
    have vertexEq := r.vertex_inj x y (Option.some.inj named)
    exact Fin.ext ((t.board.poly j).simple a.val b.val a.isLt b.isLt vertexEq)
  · obtain ⟨z,A,B,ax,_by,pair⟩ := link
    rw [t.name_old F x] at ax
    have Aeq : v x = A := Option.some.inj ax
    have inRing : A ∈ i.val.map G.tail :=
      (t.vertices on A).mpr ⟨a.val,a.isLt,Aeq⟩
    have same : i = z := Classical.byContradiction fun ne =>
      labels_disjoint apart ne A inRing (q.pair_on pair).1
    subst z
    rcases pair with ⟨_,gone⟩|⟨_,gone⟩ <;> rw [drop] at gone <;> contradiction

include apart in
theorem outer_order (faces : CellFaces D c cuts r) {i : Label L}
    (on : BoundaryFace r i.val (pieceSide c (cuts i)) j) (drop : q.drop i = none) :
    rim (t.board.kind j) ≤ t.remaining F q := by
  let phi (a : Fin (rim (t.board.kind j))) :=
    t.project F q apart (t.old F (H.tail ((t.board.poly j).dart a.val)))
  have nodup : ((List.finRange (rim (t.board.kind j))).map phi).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange _).imp (fun ne eq => ne (t.outer_injective F q apart j faces on drop eq))
  have bound := nodup.length_le_of_subset (l₂ := List.finRange (t.remaining F q-1+1))
    (fun x _ => List.mem_finRange x)
  simp only [List.length_map,List.length_finRange] at bound
  have pos := (t.matching F q apart).counts.2.2.1
  change 2 ≤ t.remaining F q at pos
  omega

end DFlat.Plane.Rotation.Laminar.CellLayout
