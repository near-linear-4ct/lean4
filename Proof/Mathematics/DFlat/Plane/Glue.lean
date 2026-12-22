import DFlat.Plane.Delete

namespace DFlat.Plane
open Outside Trace

/-- The image of the free completion. Positions on the ring may repeat.
The interior positions are distinct and map exactly onto I. The incidence
condition concerns just the edges lost when deleting I. -/
structure Attachment {V : Type} (H : V → V → Prop) (I : V → Prop)
    (g : Patch) (border : List V) where
  vertex : Nat → V
  length : border.length = g.ring
  ring : ∀ i v, border[i]? = some v → vertex i = v
  outside : ∀ v ∈ border, ¬ I v
  image : ∀ v, I v ↔ ∃ i, g.ring ≤ i ∧ i < g.ring + g.inner ∧ vertex i = v
  inj : ∀ i j, g.ring ≤ i → i < g.ring + g.inner →
    g.ring ≤ j → j < g.ring + g.inner → vertex i = vertex j → i = j
  incident : ∀ u v, H u v → I u ∨ I v →
    ∃ e ∈ g.edges, e.1 < g.ring + g.inner ∧ e.2 < g.ring + g.inner ∧
      ((vertex e.1 = u ∧ vertex e.2 = v) ∨ (vertex e.1 = v ∧ vertex e.2 = u))

namespace Attachment
variable {V : Type} {H : V → V → Prop} {I : V → Prop} {g : Patch} {border : List V}

/-- A graph may omit edges away from I, for example when other
non-touching patches are still absent. -/
theorem glue (p : Attachment H I g border) {J : V → V → Prop}
    (sub : ∀ u v, J u v → H u v) {c : V → Color}
    (hc : Coloring (delete J I) c) (he : Extends g border c) :
    ∃ d, Coloring J d ∧ ∀ v, ¬ I v → d v = c v := by
  classical
  obtain ⟨paint,ring,proper⟩ := he
  let d := fun v => if h : I v then paint (Classical.choose ((p.image v).mp h)) else c v
  have out (v) (h : ¬ I v) : d v = c v := by simp [d,h]
  have agree (i) (hi : i < g.ring + g.inner) : d (p.vertex i) = paint i := by
    by_cases h : i < g.ring
    · have l : i < border.length := p.length.symm ▸ h
      have eq := List.getElem?_eq_getElem l
      rw [p.ring i _ eq, out _ (p.outside _ (List.getElem_mem l)),ring i _ eq]
    · have m := (p.image (p.vertex i)).mpr ⟨i,Nat.le_of_not_lt h,hi,rfl⟩
      have s := Classical.choose_spec ((p.image _).mp m)
      have eq := p.inj _ i s.1 s.2.1 (Nat.le_of_not_lt h) hi s.2.2
      simp only [d,dite_eq_left m,eq]
  refine ⟨d,?_,out⟩
  intro u v edge
  by_cases h : I u ∨ I v
  · obtain ⟨e,mem,l,r,ends⟩ := p.incident u v (sub _ _ edge) h
    have ne : d (p.vertex e.1) ≠ d (p.vertex e.2) := by
      rw [agree _ l,agree _ r]; exact proper _ mem
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ne
    · exact Ne.symm ne
  · have hu := fun a => h (Or.inl a)
    have hv := fun a => h (Or.inr a)
    rw [out _ hu,out _ hv]
    exact hc u v ⟨edge,hu,hv⟩

end Attachment
end DFlat.Plane
