import DFlat.Plane.Glue

/-! Fix an extension for each patch and boundary color word. An
attachment uses this choice only at the interior positions. -/
namespace DFlat.Simultaneous
open Outside Plane Trace Classical

/-- Full patch indices are used. The interior starts at `g.ring`. -/
noncomputable def fill (g : Patch) (xs : List Color) : Nat → Color :=
  if h : Extendible g 0 xs then (show Extends g xs id from h).choose else fun _ => 0

theorem fill_sound {g : Patch} {xs : List Color} (h : Extendible g 0 xs) :
    (∀ i x, xs[i]? = some x → fill g xs i = x) ∧
      ∀ e ∈ g.edges, fill g xs e.1 ≠ fill g xs e.2 := by
  unfold fill
  rw [dite_eq_left h]
  exact (show Extends g xs id from h).choose_spec

variable {V : Type} {H J : V → V → Prop} {I : V → Prop} {g : Patch} {border : List V}

/-- Verify a pointwise update of the host. Edges away from the patch
interior use the original coloring. -/
theorem fill_host_sound (p : Attachment H I g border) (sub : ∀ u v, J u v → H u v)
    {c d : V → Color} (proper : Coloring (Plane.delete J I) c)
    (level : Extendible g 0 (border.map c))
    (inside : ∀ i, g.ring ≤ i → i < g.ring+g.inner →
      d (p.vertex i) = fill g (border.map c) i)
    (outside : ∀ x, ¬ I x → d x = c x) : Coloring J d := by
  have agree (i : Nat) (hi : i < g.ring+g.inner) : d (p.vertex i) = fill g (border.map c) i := by
    by_cases ring : i < g.ring
    · have pos : i < border.length := p.length.symm ▸ ring
      have read := List.getElem?_eq_getElem pos
      have color : (border.map c)[i]? = some (c border[i]) := by rw [List.getElem?_map,read]; rfl
      rw [p.ring i _ read,outside _ (p.outside _ (List.getElem_mem pos)),(fill_sound level).1 _ _ color]
    · exact inside i (Nat.le_of_not_lt ring) hi
  intro u v edge
  by_cases touches : I u ∨ I v
  · obtain ⟨e,mem,l,r,ends⟩ := p.incident u v (sub _ _ edge) touches
    have paint : d (p.vertex e.1) ≠ d (p.vertex e.2) := by
      rw [agree _ l,agree _ r]
      exact (fill_sound level).2 _ mem
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact paint
    · exact Ne.symm paint
  · have hu : ¬ I u := fun h => touches (.inl h)
    have hv : ¬ I v := fun h => touches (.inr h)
    rw [outside _ hu,outside _ hv]
    exact proper u v ⟨edge,hu,hv⟩

theorem fill_attached (p : Attachment H I g border) (sub : ∀ u v, J u v → H u v)
    {c : V → Color} (proper : Coloring (Plane.delete J I) c)
    (level : Extendible g 0 (border.map c)) :
    ∃ d : V → Color, Coloring J d ∧
      (∀ i, g.ring ≤ i → i < g.ring+g.inner → d (p.vertex i) = fill g (border.map c) i) ∧
      ∀ x, ¬ I x → d x = c x := by
  let paint := fill g (border.map c)
  let d := fun x => if h : I x then paint ((p.image x).mp h).choose else c x
  have outside (x) (hx : ¬ I x) : d x = c x := by simp [d,hx]
  have inside (i) (ring : g.ring ≤ i) (hi : i < g.ring+g.inner) :
      d (p.vertex i) = paint i := by
    have mem := (p.image (p.vertex i)).mpr ⟨i,ring,hi,rfl⟩
    have spec := ((p.image (p.vertex i)).mp mem).choose_spec
    have same := p.inj _ i spec.1 spec.2.1 ring hi spec.2.2
    simp only [d,dite_eq_left mem,same]
  exact ⟨d,fill_host_sound p sub proper level inside outside,inside,outside⟩

end DFlat.Simultaneous
