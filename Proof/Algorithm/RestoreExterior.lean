import RestoreIndex

/-! Every surviving vertex retains an edge. A vertex formerly adjacent
to a deleted interior lies on that patch's boundary. The boundary may
repeat vertices and intersect other boundaries. -/
namespace DFlat.Structure.Restore
open Plane Plane.Rotation Outside Simultaneous

variable {n e f : Nat} {G : Rotation n e f}
    {xs : List (PlacementData n)} {t : G.Triangulated}

noncomputable def ring (p : PlacementData n) := ringAt p.1 p.2

abbrev Separated (G : Rotation n e f) (xs : List (PlacementData n)) :=
  xs.Pairwise (fun a b => ∀ u w, patchSupport a u → patchSupport b w → u ≠ w ∧ ¬ G.H u w)

theorem apart (t : G.Triangulated) (sep : Separated G xs) :
    G.NonTouching patchSupport xs := by
  apply t.nonTouching_of_pairwise
  apply List.Pairwise.imp _ sep
  exact fun {_ _} h => t.apart_iff.mpr h

theorem patch_occurs {p : PlacementData n} (ok : patchOK t p) :
    Nonempty (G.Occurrence (patchSupport p) (ring p).g (ring p).a (ring p).vs) :=
  catalogue_occurrence t ok.1 (fun a b ha hb => (ok.2.2.2 a b ha hb).mp)

theorem support_mem (p : PlacementData n) : ∃ x, patchSupport p x := by
  have m := (catalogue_belt p.1).linked (start p.1) (by simp)
  exact ⟨_,(start p.1).1,m.1.1,m.1.2,rfl⟩

theorem distinct (sep : Separated G xs) : xs.Nodup := by
  apply List.Pairwise.imp _ sep
  intro a b h eq
  subst b
  obtain ⟨x,hx⟩ := support_mem a
  exact (h x x hx hx).1 rfl

theorem exteriors (ok : ∀ p ∈ xs, patchOK t p) (sep : Separated G xs) :
    Simultaneous.Exterior (suspended G) ring xs := by
  let p := fun a h => Classical.choice (patch_occurs (ok a h))
  refine family_exterior (fun a h => (p a h).place) ?_
    (fun a h => (p a h).exterior t.sphere (catalogue_properties a.1).diameter)
  intro a ha v hv b hb inside
  by_cases eq : a = b
  · subst b; exact (p a ha).place.outside v hv inside
  obtain ⟨u,mem,edge⟩ := (p a ha).neighbor hv
  exact (apart t sep a ha b hb eq u v mem inside).2 edge

private theorem on_boundary {p : PlacementData n} (ok : patchOK t p)
    {y z : Fin (n+1)} (edge : G.H y z)
    (outside : ¬ patchSupport p y) (inside : patchSupport p z) :
    y ∈ (ring p).border := by
  obtain ⟨j,lo,hi,rfl⟩ := inside
  obtain ⟨d,dy,dz⟩ := edge
  have revEdge : G.H (p.2 j) y := ⟨rev d,dz,by rw [rev_rev]; exact dy⟩
  obtain ⟨k,lt,_,eq⟩ := (ok.1.neighbor j ⟨lo,hi⟩ y).mp revEdge
  have small : k < (catalogue p.1).ring :=
    Nat.lt_of_not_ge fun l => outside ⟨k,l,lt,eq⟩
  change y ∈ p.2 0 :: (List.range' 1 ((catalogue p.1).ring-1)).map p.2
  by_cases h : k = 0
  · subst k; exact List.mem_cons.mpr (.inl eq.symm)
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,
    List.mem_range'.mpr ⟨k-1,by omega,by omega⟩,eq⟩)

theorem boundary_edge {V : Type} {H : V → V → Prop} {a z x : V} {vs : List V}
    (edges : Edges H (chain a vs z)) (m : x ∈ z::vs) : ∃ y, H x y := by
  induction vs generalizing z with
  | nil =>
    cases List.mem_singleton.mp m
    exact ⟨_,edges (_,a) (by simp [chain])⟩
  | cons b vs ih =>
    rcases List.mem_cons.mp m with rfl|rest
    · exact ⟨b,edges (_,b) (by simp [chain])⟩
    exact ih (z:=b) (fun e h => edges e (List.mem_cons_of_mem _ h)) rest

theorem incident (ok : ∀ p ∈ xs, patchOK t p) (sep : Separated G xs) :
    ∀ i, ∃ j, residual G xs i j := by
  intro i
  let y := embed xs i
  have outside : ¬ ∃ p ∈ xs, patchSupport p y := embed_iff.mp ⟨i,rfl⟩
  have edge : ∃ z, G.H y z := by
    have pos : 3 ≤ (t.graph.nb y).length := t.localTriangles.minDeg y
    obtain ⟨z,mem⟩ := List.exists_mem_of_ne_nil _ (show t.graph.nb y ≠ [] by
      intro eq; rw [eq] at pos; contradiction)
    exact ⟨z,(t.adjacency _ _).mp mem⟩
  obtain ⟨z,edge⟩ := edge
  by_cases lost : ∃ p ∈ xs, patchSupport p z
  · obtain ⟨p,hp,s⟩ := lost
    have mem := on_boundary (ok p hp) edge (fun e => outside ⟨p,hp,e⟩) s
    have disk := (exteriors ok sep).disk xs (List.Sublist.refl _) p hp
    obtain ⟨u,h⟩ := boundary_edge disk.1 mem
    obtain ⟨j,rfl⟩ := (embed_iff (xs:=xs)).mpr h.2.2
    exact ⟨j,h.1⟩
  · obtain ⟨j,rfl⟩ := (embed_iff (xs:=xs)).mpr lost
    exact ⟨j,edge⟩

theorem remains {ys : List (PlacementData n)} (sub : ys.Sublist xs) (i j)
    (adj : residual G xs i j) : suspended G ys (embed xs i) (embed xs j) := by
  have keep (i : Vertex xs) : ¬ ∃ p ∈ ys, patchSupport p (embed xs i) :=
    fun ⟨p,m,h⟩ => (embed_iff (xs:=xs)).mp ⟨i,rfl⟩ ⟨p,sub.subset m,h⟩
  exact ⟨adj,keep i,keep j⟩

end DFlat.Structure.Restore
