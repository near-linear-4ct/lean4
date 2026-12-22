import DFlat.Plane.CellPolygon
import DFlat.Plane.BoardAssemble

/-! Simultaneous filling on the actual exposed faces. Choices of fan
root use the original vertex names, independent of the numbering or
the side of the incident ring in the current cell. -/
namespace DFlat.Plane.Rotation.Laminar
open Outside Recurrence.Tree Classical Tile
variable {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {L : List (List (Dart e))} {root : Fin (n+1)} {D : Domains n L}
  {c : Part n L} {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}
  {cuts : ∀ i : Label L, Cut G root i.val} {r : G.Restriction H v keep}

structure Placement (G : Rotation n e f) (c : Part n L) where
  kind : Label L → Kind
  start : Label L → Fin (n+1)
  size : ∀ i, IncidentRing c i → rim (kind i) = i.val.length
  onRing : ∀ i, IncidentRing c i → start i ∈ i.val.map G.tail

def Aligns (p : Placement G c) (r : G.Restriction H v keep)
    (cuts : ∀ i : Label L, Cut G root i.val) (j : Fin (l+1)) (b : Kind) (a : Polygon H j b) :=
  (RetainedTriangle r j ∧ b = 0) ∨
    ∃ i, IncidentRing c i ∧ BoundaryFace r i.val (pieceSide c (cuts i)) j ∧
      b = p.kind i ∧ v (H.tail (a.dart 0)) = p.start i

structure CellLayout (p : Placement G c) (r : G.Restriction H v keep)
    (cuts : ∀ i : Label L, Cut G root i.val) where
  board : Board H
  aligned : ∀ j, Aligns p r cuts j (board.kind j) (board.poly j)

theorem CellFaces.layout (h : CellFaces D c cuts r) (apart : Apart G L)
    (simple : H.Simple) (p : Placement G c) : Nonempty (CellLayout p r cuts) := by
  have pick (j : Fin (l+1)) : ∃ b, ∃ a : Polygon H j b, Aligns p r cuts j b a := by
    rcases h.classify j with old | ⟨i,hi,on⟩
    · obtain ⟨d,hd⟩ := H.hasFace j
      obtain ⟨a,_⟩ := old.polygon simple hd
      exact ⟨0,a,.inl ⟨old,rfl⟩⟩
    · obtain ⟨d,hd,rooted⟩ := (on.vertex_iff (cuts i).cycle _).mpr (p.onRing i hi)
      obtain ⟨a,eq⟩ := on.polygon simple (cuts i).cycle (cuts i).chordless (p.kind i)
        (p.size i hi) hd
      exact ⟨_,a,.inr ⟨i,hi,on,rfl,by rwa [eq]⟩⟩
  let b j := (pick j).choose
  let a j : Polygon H j (b j) := (pick j).choose_spec.choose
  have ok (j) : Aligns p r cuts j (b j) (a j) := (pick j).choose_spec.choose_spec
  refine ⟨⟨⟨b,a,?_⟩,ok⟩⟩
  intro j z hj hz i u hi hu eq
  obtain ⟨x,_,fx,_⟩ := (ok j).resolve_left (fun e => hj e.2)
  obtain ⟨y,_,fy,_⟩ := (ok z).resolve_left (fun e => hz e.2)
  by_cases same : x = y
  · subst y
    exact fx.unique fy
  · exact False.elim (labels_disjoint apart same _
      ((fx.vertex_iff (cuts x).cycle _).mp ⟨_,(a j).onFace i hi,rfl⟩)
      ((fy.vertex_iff (cuts y).cycle _).mp ⟨_,(a z).onFace u hu,congrArg v eq.symm⟩))

namespace CellLayout
variable {p : Placement G c} (t : CellLayout p r cuts)

theorem atRing (h : CellFaces D c cuts r) {i : Label L} {j : Fin (l+1)}
    (on : BoundaryFace r i.val (pieceSide c (cuts i)) j) :
    t.board.kind j = p.kind i ∧ v (H.tail ((t.board.poly j).dart 0)) = p.start i := by
  obtain ⟨x,_,fx,eq,starts⟩ := (t.aligned j).resolve_left (fun old => h.disjoint i j on old.1)
  have same : i = x := by
    apply Classical.byContradiction
    intro ne
    exact h.distinct i x ne _ _ on fx rfl
  subst x
  exact ⟨eq,starts⟩

theorem vertices {i : Label L} {j : Fin (l+1)}
    (on : BoundaryFace r i.val (pieceSide c (cuts i)) j) (x : Fin (n+1)) :
    x ∈ i.val.map G.tail ↔ ∃ a, a < rim (t.board.kind j) ∧
      v (H.tail ((t.board.poly j).dart a)) = x := by
  rw [← on.vertex_iff (cuts i).cycle x]
  constructor
  · rintro ⟨d,hd,eq⟩
    obtain ⟨a,ha,rfl⟩ := (t.board.poly j).onto d hd
    exact ⟨a,ha,eq⟩
  · rintro ⟨a,ha,eq⟩
    exact ⟨_,(t.board.poly j).onFace a ha,eq⟩

end CellLayout
end DFlat.Plane.Rotation.Laminar
