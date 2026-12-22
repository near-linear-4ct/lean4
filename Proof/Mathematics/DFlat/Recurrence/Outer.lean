import DFlat.Recurrence.Tree

/-! Outermost cycles in a finite containment order. All order hypotheses
are restricted to the input list. Retain its order and multiplicities,
so a duplicate-free input needs no additional duplicate-removal step. -/

namespace DFlat.Recurrence.Tree
open Classical
variable {β : Type} {l : List β} {lt : β → β → Prop} {x y : β}

/-- Maximal elements in their original order. -/
noncomputable def outer (lt : β → β → Prop) (l : List β) : List β :=
  l.filter (fun a => decide (∀ b ∈ l, ¬lt a b))

@[simp] theorem mem_outer :
    x ∈ outer lt l ↔ x ∈ l ∧ ∀ y ∈ l, ¬lt x y := by
  simp [outer]

theorem outer_sublist (lt : β → β → Prop) (l : List β) : (outer lt l).Sublist l :=
  List.filter_sublist

theorem outer_nodup (lt : β → β → Prop) (nd : l.Nodup) : (outer lt l).Nodup :=
  (outer_sublist lt l).nodup nd

theorem outer_incomparable (hx : x ∈ outer lt l) (hy : y ∈ outer lt l) :
    ¬ lt x y ∧ ¬ lt y x :=
  ⟨(mem_outer.mp hx).2 y (mem_outer.mp hy).1,(mem_outer.mp hy).2 x (mem_outer.mp hx).1⟩

/-- A Boolean containment test can compute this list without a
decidability assumption on the mathematical relation. -/
theorem outer_eq_filter (test : β → β → Bool)
    (ok : ∀ x ∈ l, ∀ y ∈ l, test x y = true ↔ lt x y) :
    outer lt l = l.filter (fun a => l.all fun b => !(test a b)) := by
  apply List.filter_congr
  intro a ha
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,List.all_eq_true]
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hb
  simp [← ok a ha b hb]

private theorem above (p : x = y ∨ lt x y) {z : β} (q : y = z ∨ lt y z)
    (chain : lt x y → lt y z → lt x z) : x = z ∨ lt x z := by
  rcases p with rfl|p
  · exact q
  rcases q with rfl|q
  · exact .inr p
  · exact .inr (chain p q)

/-- Add one candidate to the list. A previous maximum either remains
maximal, or the new candidate above it is itself maximal. -/
theorem outer_cover
    (irrefl : ∀ a ∈ l, ¬ lt a a)
    (trans : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, lt a b → lt b c → lt a c)
    (hx : x ∈ l) : ∃ y ∈ outer lt l, x = y ∨ lt x y := by
  induction l generalizing x with
  | nil => contradiction
  | cons a l ih =>
    by_cases has : ∃ z ∈ l, x = z ∨ lt x z
    · obtain ⟨z,hz,xz⟩ := has
      obtain ⟨y,hy,zy⟩ := ih
        (fun b hb => irrefl b (.tail _ hb))
        (fun u hu v hv w hw => trans u (.tail _ hu) v (.tail _ hv) w (.tail _ hw)) hz
      obtain ⟨my,maximal⟩ := mem_outer.mp hy
      have mem : y ∈ a::l := .tail _ my
      have xy := above xz zy (trans x hx z (.tail _ hz) y mem)
      by_cases p : lt y a
      · refine ⟨a,mem_outer.mpr ⟨.head _,?_⟩,above xy (.inr p) (trans x hx y mem a (.head _))⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|h
        · exact irrefl _ (.head _)
        · exact fun q => maximal b h (trans y mem a (.head _) b (.tail _ h) p q)
      · refine ⟨y,mem_outer.mpr ⟨mem,?_⟩,xy⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|h
        · exact p
        · exact maximal b h
    · have eq := (List.mem_cons.mp hx).resolve_right (fun h => has ⟨x,h,.inl rfl⟩)
      subst x
      refine ⟨a,mem_outer.mpr ⟨.head _,?_⟩,.inl rfl⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|h
      · exact irrefl _ (.head _)
      · exact fun p => has ⟨b,h,.inr p⟩

theorem outer_or_below
    (irrefl : ∀ a ∈ l, ¬ lt a a)
    (trans : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, lt a b → lt b c → lt a c)
    (hx : x ∈ l) : x ∈ outer lt l ∨ ∃ y ∈ outer lt l, lt x y := by
  obtain ⟨y,m,rfl|p⟩ := outer_cover irrefl trans hx
  · exact .inl m
  · exact .inr ⟨y,m,p⟩

theorem outer_ne_nil
    (irrefl : ∀ a ∈ l, ¬ lt a a)
    (trans : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, lt a b → lt b c → lt a c)
    (nonempty : l ≠ []) : outer lt l ≠ [] := by
  cases l with
  | nil => contradiction
  | cons a l =>
    obtain ⟨y,m,_⟩ := outer_cover irrefl trans (x := a) (.head _)
    exact List.ne_nil_of_mem m

/-- In a laminar family, two outermost elements containing a given
element must coincide. -/
theorem outer_unique {z : β}
    (laminar : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, lt a b → lt a c → b = c ∨ lt b c ∨ lt c b)
    (hx : x ∈ l) (hy : y ∈ outer lt l) (hz : z ∈ outer lt l)
    (xy : x = y ∨ lt x y) (xz : x = z ∨ lt x z) : y = z := by
  obtain ⟨n₁,n₂⟩ := outer_incomparable hy hz
  rcases xy with rfl|p
  · exact xz.resolve_right n₁
  rcases xz with rfl|q
  · exact False.elim (n₂ p)
  exact (laminar x hx y (mem_outer.mp hy).1 z (mem_outer.mp hz).1 p q).resolve_right
    (fun h => h.elim n₁ n₂)

end DFlat.Recurrence.Tree
