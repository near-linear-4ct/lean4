import DFlat.Plane.CellGraph

namespace DFlat.Plane.Rotation.Laminar
open Recurrence.Tree
variable {n e f : Nat} {G : Rotation n e f} {L : List (List (Dart e))}
    {root : Fin (n+1)} {D : Domains n L} {cs : List (Part n L)}

/-- With at least one cut, every piece contains an incident ring and a
vertex off all rings. -/
theorem Decomposition.piece_floor (d : Decomposition G L root D cs) (t : G.Triangulated)
    (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L) (nonempty : L ≠ [])
    {c : Part n L} (hc : c ∈ cs) : 4 ≤ (piece D c).length := by
  have incident : ∃ i : Label L, D.border i ⊆ piece D c := by
    cases key : c.key with
    | some i =>
      exact ⟨i,fun _ h => List.mem_append_right _ (mem_parentRing.mpr ⟨i,key,h⟩)⟩
    | none =>
      obtain ⟨ds,mem⟩ := List.exists_mem_of_ne_nil L nonempty
      let i : Label L := ⟨ds,mem⟩
      obtain ⟨j,maximal,_⟩ := D.cover (List.mem_attach L i)
      have kid : j ∈ c.kids := ((d.direct c hc).1 j).mpr
        ⟨by rw [key]; trivial,fun p _ => (mem_outer.mp maximal).2 p (List.mem_attach L p)⟩
      exact ⟨j,fun _ h => own_subset_piece (d.parent_owns_ring hc kid h)⟩
  obtain ⟨i,ring⟩ := incident
  obtain ⟨z,hz,off⟩ := d.piece_nonboundary t cuts apart hc
  have outside : z ∉ D.border i := fun h => off i.val i.property (d.boundary i ▸ h)
  have nd : (z :: D.border i).Nodup := List.nodup_cons.mpr ⟨outside,D.nd i⟩
  have bound := nd.length_le_of_subset (l₂:=piece D c) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact hz
    · exact ring mem)
  have size := D.border_size i
  rw [List.length_cons] at bound
  omega

end DFlat.Plane.Rotation.Laminar
