import Orientation

namespace DFlat.Structure
open Plane Plane.Rotation Charge Rules
variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {p : PC} {m : Copy} {x y : Fin (n+1)} {F : Nat → Fin (n+1)} {i : Fin 8202}

theorem localize_checked {base}
    (c : EmbeddedCopy t p x y F catalogue base i m)
    (check : Star.check (catalogue i) m.orders (start i) (rest i) = true) :
    Nonempty (Graph.Blocker t.graph (support G) (shortCycle G) (configuration G) y) := by
  obtain ⟨w,localMap⟩ := Star.complete c.glued c.occurs check
  obtain ⟨v,hv,al⟩ := Star.align localMap check
  have imm := al.immersion check
  let g := catalogue i
  let idx (b : Fin g.inner) := g.ring + b.val
  have internal (b) : Internal g (idx b) := ⟨Nat.le_add_right _ _,Nat.add_lt_add_left b.isLt _⟩
  have pre (a) (ha : Internal g a) : ∃ b, idx b = a := by
    unfold Internal at ha
    exact ⟨⟨a-g.ring,by omega⟩,by simp [idx,Nat.add_sub_of_le ha.1]⟩
  have covers (z) (hz : interior g v z) : ∃ b, v (idx b) = z := by
    obtain ⟨a,lo,hi,rfl⟩ := hz
    obtain ⟨b,eq⟩ := pre a ⟨lo,hi⟩
    exact ⟨b,by rw [eq]⟩
  refine ⟨⟨g.inner,fun b => v (idx b),fun b => degree g (idx b),?_,?_,?_,?_,?_⟩⟩
  · intro b
    rw [hv _ (internal b)]
    exact c.occurs.degree _ (internal b)
  · exact fun b => ((catalogue_properties i).degreeBound _ (internal b)).2
  · intro b
    rw [hv _ (internal b)]
    exact c.ball _ (internal b)
  · intro inj
    have map : InternalMap g G v := by
      refine ⟨?_,imm.edge⟩
      intro a b ha hb eq
      obtain ⟨j,rfl⟩ := pre a ha
      obtain ⟨k,rfl⟩ := pre b hb
      exact congrArg idx (inj j k eq)
    have app : Appears G i v :=
      ⟨map,imm.toStars,fun _ => al.neighbor check,al.direction check (catalogue_belt i)⟩
    have first := (catalogue_belt i).linked _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    exact ⟨.inr (i,v),app,⟨_,(start i).1,first.1.1,first.1.2,rfl⟩,covers⟩
  · intro a b ne eq
    have bad : ShortIn g G v := by
      apply Classical.byContradiction
      intro no
      have em := imm.embed t no (catalogue_properties i).diameter
      have same := em.inj _ _ (internal a) (internal b) eq
      exact ne (Fin.ext (Nat.add_left_cancel same))
    obtain ⟨ds,obs,short,inside⟩ := bad
    refine ⟨.inl ds,⟨obs,short⟩,?_,fun u m => covers _ (inside u m)⟩
    have le := obs.1.length
    cases ds with
    | nil => simp at le
    | cons d ds => exact ⟨G.tail d,by simp [support]⟩

theorem high_blocker (t : G.Triangulated) (h : 5 < phi t x y) :
    Nonempty (Graph.Blocker t.graph (support G) (shortCycle G) (configuration G) y) := by
  obtain ⟨p,F,i,m,usedAt,c⟩ := high_copy t h
  exact localize_checked c (checked_orders usedAt c)

/-- Numerical inequality of Lemma 7.2, in the original orientation.
The assumption excludes the unexpanded degree-bounded ball only. -/
theorem lemma7_2_bound (t : G.Triangulated) (x y : Fin (n+1))
    (absent : ¬found G (t.graph.Ball y 2)) : phi t x y ≤ 5 := by
  apply Int.le_of_not_gt
  intro high
  obtain ⟨b⟩ := high_blocker t high
  obtain ⟨o,p,ne,m⟩ := b.object
  exact absent ⟨o,p.imp And.left And.left,ne,m⟩

#print axioms high_blocker
#print axioms lemma7_2_bound
end DFlat.Structure
