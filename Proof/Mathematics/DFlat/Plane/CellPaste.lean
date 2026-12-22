import DFlat.Plane.CellMenu

/-! Paste piece colorings using each vertex's owner. Agreement on the
parent ring makes this palette agree with every piece containing it. -/

namespace DFlat.Plane.Rotation.Laminar
open Outside Recurrence.Tree CellModes

variable {n e f : Nat} {G : Rotation n e f} {L : List (List (Dart e))}
  {root : Fin (n+1)} {D : Domains n L} {cs : List (Part n L)}

def PaletteAgreement (G : Rotation n e f) (paint : ∀ c ∈ cs, Palette n) : Prop :=
  ∀ (child : Part n L) (hc : child ∈ cs) (parent : Part n L) (hp : parent ∈ cs) (i : Label L),
    child.key = some i → i ∈ parent.kids → ∀ x ∈ i.val.map G.tail, paint child hc x = paint parent hp x

namespace Decomposition
open Classical
noncomputable section

variable (d : Decomposition G L root D cs)
include d

theorem exists_owner (x : Fin (n+1)) : ∃ c ∈ cs, x ∈ c.own :=
  List.mem_flatMap.mp (d.vertices.mem_iff.mpr (List.mem_finRange x))

def owner (x : Fin (n+1)) : Part n L := (d.exists_owner x).choose

theorem owner_spec (x : Fin (n+1)) : d.owner x ∈ cs ∧ x ∈ (d.owner x).own :=
  (d.exists_owner x).choose_spec

def paste (paint : ∀ c ∈ cs, Palette n) : Palette n :=
  fun x => paint (d.owner x) (d.owner_spec x).1 x

theorem paste_own (paint : ∀ c ∈ cs, Palette n) {c : Part n L} (hc : c ∈ cs)
    {x : Fin (n+1)} (mem : x ∈ c.own) : d.paste paint x = paint c hc x := by
  have ownerEq := d.unique_own (d.owner_spec x).1 hc (d.owner_spec x).2 mem
  subst c
  rfl

theorem paste_on (cuts : ∀ i : Label L, Cut G root i.val) (apart : Apart G L)
    (paint : ∀ c ∈ cs, Palette n) (agree : PaletteAgreement G paint) {c : Part n L}
    (hc : c ∈ cs) {x : Fin (n+1)} (mem : x ∈ piece D c) : d.paste paint x = paint c hc x := by
  rcases List.mem_append.mp mem with own | boundary
  · exact d.paste_own paint hc own
  · obtain ⟨i,key,ring⟩ := mem_parentRing.mp boundary
    obtain ⟨a,ha⟩ := (cuts i).cycle.nonempty
    obtain ⟨inc⟩ := d.ring_incidence cuts apart i ha
    have owned := d.parent_owns_ring inc.parent_mem inc.parent_kid ring
    have onRing : x ∈ i.val.map G.tail := by rwa [d.boundary] at ring
    exact (d.paste_own paint inc.parent_mem owned).trans
      (agree c hc inc.parent inc.parent_mem i key inc.parent_kid x onRing).symm

theorem paste_coloring (tri : G.Triangulated) (cuts : ∀ i : Label L, Cut G root i.val)
    (apart : Apart G L) (paint : ∀ c ∈ cs, Palette n)
    (proper : ∀ c (hc : c ∈ cs), ProperOn G (piece D c) (paint c hc))
    (agree : PaletteAgreement G paint) : Coloring G.H (d.paste paint) := by
  intro x y edge
  obtain ⟨a,rfl,rfl⟩ := edge
  have covered : ∃ c ∈ cs, Covers G D c a := by
    rcases d.edge_pieces tri cuts apart a with ring | ordinary
    · obtain ⟨_,_,child,hc,_,_,_,_,_,covers⟩ := ring
      exact ⟨child,hc,(covers child hc).mpr (.inl rfl)⟩
    · obtain ⟨_,c,hc,covers,_⟩ := ordinary
      exact ⟨c,hc,covers⟩
  obtain ⟨c,hc,hx,hy⟩ := covered
  rw [d.paste_on cuts apart paint agree hc hx,d.paste_on cuts apart paint agree hc hy]
  exact proper c hc _ hx _ hy ⟨a,rfl,rfl⟩

end
end Decomposition
end DFlat.Plane.Rotation.Laminar
