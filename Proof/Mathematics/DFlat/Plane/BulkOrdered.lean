import DFlat.Plane.BulkMinor

/-! The canonical indices used by an ordered physical contraction. -/

namespace DFlat.Plane.Rotation.Bulk
open Cut Outside
variable {n e f : Nat} {G : Rotation n e f} {kill : Fin e → Bool}

noncomputable def Matching.edgeIndex (t : Matching G kill) : Index (kept kill) (kept kill).length :=
  Cut.index (List.filter_sublist.nodup (List.nodup_finRange _)) rfl t.counts.2.2.2

@[simp] theorem Matching.vertex_read (t : Matching G kill) (i : Fin ((vertices G kill).length-1+1)) :
    t.vertexIndex.read i = (vertices G kill).get (Fin.cast (by have := t.counts.2.2.1; omega) i) := by
  have small : i.val < (vertices G kill).length := by
    have := i.isLt
    have := t.counts.2.2.1
    omega
  exact Option.some.inj ((t.vertexIndex_read i).symm.trans (List.getElem?_eq_getElem small))

@[simp] theorem Matching.edge_read (t : Matching G kill) (i : Fin (kept kill).length) :
    t.edgeIndex.read i = (kept kill).get i := rfl

noncomputable def Matching.numbered (t : Matching G kill) :
    Rotation ((vertices G kill).length-1) (kept kill).length f :=
  result t.edgeIndex (labels t t.vertexIndex) t

theorem Matching.numbered_sphere (t : Matching G kill) : t.numbered.Spherical := by
  obtain ⟨v,e,pos,_⟩ := t.counts
  have h := t.tri.sphere
  unfold Spherical at *
  omega

theorem Matching.numbered_adj (t : Matching G kill) (i j) :
    t.numbered.H i j ↔ ∃ x y, G.H x y ∧ i ≠ j ∧
      t.vertexIndex.key (rep G kill x) = i ∧ t.vertexIndex.key (rep G kill y) = j := by
  let label := labels t t.vertexIndex
  constructor
  · rintro ⟨d,rfl,rfl⟩
    let a := Cut.arc t.edgeIndex d
    refine ⟨G.tail a,G.head a,⟨a,rfl,rfl⟩,?_,rfl,rfl⟩
    intro eq
    rcases label.fibers (G.tail a) (G.head a) eq with loop|⟨b,hit,l,r⟩
    · exact t.tri.noLoop a loop
    · have same := t.tri.unique b a l r
      subst b
      exact mem_kept.mp (Cut.arc_valid t.edgeIndex d) hit
  · rintro ⟨x,y,⟨a,rfl,rfl⟩,ne,rfl,rfl⟩
    exact along t.edgeIndex label (d := a) (fun hit => ne (label.identify a hit))

end DFlat.Plane.Rotation.Bulk
