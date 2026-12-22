import DFlat.Plane.BulkLabels
import DFlat.Plane.Augment

/-! Simplify and complete a simultaneous matching contraction, using
the original relative order of the surviving vertices. -/
namespace DFlat.Plane.Rotation.Bulk
open Cut
variable {n e f : Nat} {G : Rotation n e f} {kill : Fin e → Bool}

noncomputable def Matching.vertexIndex (t : Matching G kill) :
    Index (vertices G kill) ((vertices G kill).length-1+1) := by
  have size := t.counts.2.2.1
  exact Cut.index (List.filter_sublist.nodup (List.nodup_finRange _)) (by omega) (by omega)

private theorem index_read {α : Type} {xs : List α} {m : Nat}
    (nd : xs.Nodup) (size : xs.length = m) (pos : 0 < m) (i : Fin m) :
    xs[i.val]? = some ((Cut.index nd size pos).read i) := by
  subst m
  exact List.getElem?_eq_getElem i.isLt

theorem Matching.vertexIndex_read (t : Matching G kill)
    (i : Fin ((vertices G kill).length-1+1)) :
    (vertices G kill)[i.val]? = some (t.vertexIndex.read i) := by
  unfold Matching.vertexIndex
  exact index_read _ _ _ i

noncomputable def Matching.minorMap (t : Matching G kill) (x : Fin (n+1)) :
    Fin ((vertices G kill).length-1+1) :=
  t.vertexIndex.key (rep G kill x)

theorem Matching.minorMap_eq_iff (t : Matching G kill) (x y : Fin (n+1)) :
    t.minorMap x = t.minorMap y ↔
      x = y ∨ ∃ d : Dart e, kill d.1 = true ∧ G.tail d = x ∧ G.head d = y := by
  refine ⟨(labels t t.vertexIndex).fibers x y,?_⟩
  rintro (rfl|⟨a,removed,rfl,rfl⟩)
  · rfl
  · exact (labels t t.vertexIndex).identify a removed

/-- A triangulation on the surviving vertex labels contains every
original adjacency whose endpoints remain distinct after contraction. -/
theorem Matching.triangulated_minor (t : Matching G kill) (ord : 4 ≤ (vertices G kill).length) :
    ∃ m h, ∃ S : Rotation ((vertices G kill).length-1) m h, S.Triangulated ∧
      ∃ φ : Fin (n+1) → Fin ((vertices G kill).length-1+1), φ = t.minorMap ∧
        (∀ x y, φ x = φ y ↔
          x = y ∨ ∃ d : Dart e, kill d.1 = true ∧ G.tail d = x ∧ G.head d = y) ∧
        ∀ x y, G.H x y ∧ φ x ≠ φ y → S.H (φ x) (φ y) := by
  obtain ⟨vl,el,_,epos⟩ := t.counts
  let w : Index (kept kill) (kept kill).length :=
    Cut.index (List.filter_sublist.nodup (List.nodup_finRange _)) rfl epos
  let label := labels t t.vertexIndex
  let H := result w label t
  have sphere : H.Spherical := by
    have hs := t.tri.sphere
    unfold Spherical at hs ⊢
    change (vertices G kill).length-1+1 + (f+1) = (kept kill).length+2
    omega
  have size : 4 ≤ (vertices G kill).length-1+1 := by omega
  obtain ⟨_,_,R,simple,sphereR,adj⟩ := H.simplify sphere (Nat.le_trans (by decide) size)
  obtain ⟨m,h,S,tri,_,aug⟩ := R.triangulate simple sphereR size
  refine ⟨m,h,S,tri,t.minorMap,rfl,t.minorMap_eq_iff,?_⟩
  rintro x y ⟨⟨a,rfl,rfl⟩,ne⟩
  have kept : ¬kill a.1 = true := fun hit => ne (label.identify a hit)
  exact aug.preserves.2.2 _ _ ((adj _ _).mpr ⟨along w label (d:=a) kept,ne⟩)

end DFlat.Plane.Rotation.Bulk
