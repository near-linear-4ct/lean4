import DFlat.Simultaneous.Round
import DFlat.Plane.Glue

/-! Supply the hypotheses of the simultaneous reinsertion theorem using the
images of individual configurations. Interiors of uncolored configurations
are isolated. They regain all incident edges when the configuration is
inserted, except for edges to any vertices that are still isolated. -/

namespace DFlat.Simultaneous
open Outside Plane

variable {α : Type} {k : Nat} {xs ys : List α} {r : α → Ring k}
    {G : Graph k} {I : α → Fin k → Prop} {c : Paint k}

def remove (G : Graph k) (I : α → Fin k → Prop) (xs : List α) : Graph k :=
  delete G (fun v => ∃ a ∈ xs, I a v)

theorem remove_nil (G : Graph k) (I : α → Fin k → Prop) : remove G I [] = G := by
  funext u v
  simp [remove,delete]

theorem disk_restrict {J : Graph k} {es : List (Fin k × Fin k)}
    (h : DiskOrder G es) (sub : ∀ u v, J u v → G u v) : DiskOrder J es := by
  have liftPath {A} {u v} (p : Inside J A u v) : Inside G A u v := by
    induction p with
    | stay h => exact .stay h
    | edge he hu hv => exact .edge (sub _ _ he) hu hv
    | rev _ ih => exact ih.rev
    | trans _ _ ih jh => exact ih.trans jh
  intro A B ha hb
  exact h A B (fun u v hu hv => liftPath (ha u v hu hv))
    (fun u v hu hv => liftPath (hb u v hu hv))

/-- The ring of each configuration avoids every interior. The same vertex
may belong to arbitrarily many rings. -/
def Avoid (I : α → Fin k → Prop) (r : α → Ring k) (xs : List α) :=
  ∀ a ∈ xs, ∀ v ∈ (r a).border, ∀ b ∈ xs, ¬ I b v

private theorem exterior_many (avoid : Avoid I r xs)
    (one : ∀ a ∈ xs, (r a).exterior (delete G (I a))) (sub : ys.Sublist xs) :
    ∀ a ∈ ys, (r a).exterior (remove G I ys) := by
  intro a ha
  obtain ⟨edges,order⟩ := one a (sub.subset ha)
  refine ⟨?_,disk_restrict order (fun u v h => ⟨h.1,?_,?_⟩)⟩
  · let avail := fun v => ¬ ∃ b ∈ ys, I b v
    have out (v) (h : v ∈ (r a).border) : avail v :=
      fun ⟨b,hb,hi⟩ => avoid _ (sub.subset ha) _ h b (sub.subset hb) hi
    have root := out (r a).a (by simp [Ring.border])
    suffices ∀ (u : Fin k) (vs : List (Fin k)), avail u → (∀ x ∈ vs, avail x) →
        Edges (delete G (I a)) (chain (r a).a vs u) →
        Edges (remove G I ys) (chain (r a).a vs u) from
      this _ _ root (fun x hx => out x (List.mem_cons_of_mem _ hx)) edges
    intro u vs
    induction vs generalizing u with
    | nil =>
      intro hu _ he f hf
      simp [chain] at hf
      subst f
      exact ⟨(he _ (by simp [chain])).1,hu,root⟩
    | cons v vs ih =>
      intro hu hv he f hf
      have av := hv v (by simp)
      rw [chain,List.mem_cons] at hf
      rcases hf with rfl|hf
      · exact ⟨(he _ (by simp [chain])).1,hu,av⟩
      · exact ih v av (fun x hx => hv _ (List.mem_cons_of_mem _ hx))
          (fun z hz => he _ (List.mem_cons_of_mem _ hz)) _ hf
  · exact fun hi => h.2.1 ⟨a,ha,hi⟩
  · exact fun hi => h.2.2 ⟨a,ha,hi⟩

/-- Insert one patch at a time. All remaining borders keep their colors. -/
private theorem glue_list
    (attach : ∀ a ∈ xs, Attachment G (I a) (r a).g (r a).border)
    (avoid : Avoid I r xs)
    (ready : ∀ a ∈ xs, a ∉ ys → (r a).level 0 c)
    (ws : List α) (wsIn : ws.Sublist xs) :
    ∀ u, Coloring (remove G I (ws ++ ys)) u →
      (∀ v, (∀ a ∈ xs, ¬ I a v) → u v = c v) →
      ∃ d, Coloring (remove G I ys) d ∧ ∀ v, (∀ a ∈ xs, ¬ I a v) → d v = c v := by
  classical
  induction ws with
  | nil => exact fun u h keep => ⟨u,h,keep⟩
  | cons a ws ih =>
    intro u hu keep
    have ha := wsIn.subset List.mem_cons_self
    have sub : ws.Sublist xs := (List.Sublist.cons a (List.Sublist.refl _)).trans wsIn
    by_cases hay : a ∈ ys
    · apply ih sub u _ keep
      intro v w h
      apply hu v w
      refine ⟨h.1,?_,?_⟩
      · rintro ⟨b,hb,hv⟩
        exact h.2.1 ⟨b,by simp at hb ⊢; grind,hv⟩
      · rintro ⟨b,hb,hw⟩
        exact h.2.2 ⟨b,by simp at hb ⊢; grind,hw⟩
    · have hdel : Coloring (delete (remove G I (ws ++ ys)) (I a)) u := by
        intro v w h
        apply hu v w
        refine ⟨h.1.1,?_,?_⟩
        · rintro ⟨b,hb,hv⟩
          rcases List.mem_cons.mp hb with rfl|hm
          · exact h.2.1 hv
          · exact h.1.2.1 ⟨_,hm,hv⟩
        · rintro ⟨b,hb,hw⟩
          rcases List.mem_cons.mp hb with rfl|hm
          · exact h.2.2 hw
          · exact h.1.2.2 ⟨_,hm,hw⟩
      have he : Extends (r a).g (r a).border u := by
        apply extends_map_iff.mp
        rw [List.map_congr_left (l := (r a).border) (f := u) (g := c)
          (fun v hv => keep v (avoid _ ha v hv))]
        exact ready a ha hay
      obtain ⟨d,hd,hk⟩ := (attach a ha).glue (fun _ _ edge => edge.1) hdel he
      exact ih sub d hd (fun v hv => (hk v (hv a ha)).trans (keep v hv))

theorem family_exterior
    (attach : ∀ a ∈ xs, Attachment G (I a) (r a).g (r a).border)
    (avoid : Avoid I r xs)
    (one : ∀ a ∈ xs, (r a).exterior (delete G (I a))) :
    Exterior (remove G I) r xs where
  disk := fun _ sub => exterior_many avoid one sub
  restore := by
    intro ys zs sy _ u hu ready
    have aux : Coloring (remove G I (ys ++ zs)) u := by
      intro v w edge
      exact hu _ _ ⟨edge.1,fun ⟨a,ha,h⟩ => edge.2.1 ⟨a,List.mem_append_left _ ha,h⟩,
        fun ⟨a,ha,h⟩ => edge.2.2 ⟨a,List.mem_append_left _ ha,h⟩⟩
    obtain ⟨d,hd,hk⟩ := glue_list (r:=r) (fun a ha => attach a (sy.subset ha))
      (fun a ha v hv b hb => avoid a (sy.subset ha) v hv b (sy.subset hb))
      ready ys (List.Sublist.refl _) u aux (fun _ _ => rfl)
    refine ⟨d,?_,hd⟩
    intro v w edge
    exact ⟨(hk v (fun a ha h => edge.2.1 ⟨a,ha,h⟩)).symm,
      (hk w (fun a ha h => edge.2.2 ⟨a,ha,h⟩)).symm⟩

/-- §12 for a concrete family. The only disk-order hypotheses concern the
separate deletions. The terminal coloring is proper on the original graph. -/
theorem reinsert_many
    (attach : ∀ a ∈ xs, Attachment G (I a) (r a).g (r a).border)
    (avoid : Avoid I r xs)
    (one : ∀ a ∈ xs, (r a).exterior (delete G (I a)))
    (cert : ∀ a ∈ xs, DReducible (r a).g 25)
    (hc : Coloring (remove G I xs) c) :
    ∃ d, Path (remove G I) r (25*scale*(xs.length.log2+1)) xs c [] d ∧ Coloring G d := by
  obtain ⟨d,p,h⟩ := finish (family_exterior attach avoid one) hc cert
  rw [remove_nil] at h
  exact ⟨d,p,h⟩

end DFlat.Simultaneous
