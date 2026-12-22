import DFlat.Structure.Induced

/-! The local-injectivity step of §9. A noninjective map of a patch
of diameter at most four into a triangulation forces a separating
triangle or quadrilateral within the image. -/
namespace DFlat.Structure
open Plane Plane.Rotation
variable {n e f : Nat} {G : Rotation n e f} {g : Trace.Patch}
    {v : Nat → Fin (n+1)} {u a b c w : Nat}

def ShortIn (g : Trace.Patch) (G : Rotation n e f) (v : Nat → Fin (n+1)) :=
  ∃ ds, G.Obstructing ds ∧ ds.length ≤ 4 ∧ ∀ x ∈ ds.map G.tail, interior g v x

structure Immersion (g : Trace.Patch) (G : Rotation n e f) (v : Nat → Fin (n+1))
    : Prop extends Stars g G v where
  edge : ∀ x y, Internal g x → Internal g y → adjacent g x y → G.H (v x) (v y)

namespace Immersion
variable (m : Immersion g G v) (t : G.Triangulated) (none : ¬ ShortIn g G v)

private theorem different {x y} (h : G.H x y) (t : G.Triangulated) : x ≠ y := by
  obtain ⟨d,rfl,rfl⟩ := h
  exact t.noLoop d

private theorem inside {i} (h : Internal g i) : interior g v (v i) := ⟨i,h.1,h.2,rfl⟩

include m t none

/-- An additional edge closing an internal two-step walk has witnesses
on both sides. Only the middle star needs to be locally injective. -/
theorem triangle (hu : Internal g u) (ha : Internal g a) (hb : Internal g b)
    (ua : adjacent g u a) (ab : adjacent g a b) (ub : G.H (v u) (v b)) :
    adjacent g u b := by
  apply Classical.byContradiction
  intro miss
  have e1 := m.edge _ _ hu ha ua
  have e2 := m.edge _ _ ha hb ab
  have nd : [v u,v a,v b].Nodup := by
    simp [different e1 t,different e2 t,different ub t]
  obtain ⟨i,ti,hi⟩ := e1
  obtain ⟨j,tj,hj⟩ := e2
  obtain ⟨k,tk,hk⟩ := ub
  change G.head i = v a at hi
  change G.head j = v b at hj
  have ts : [i,j,rev k].map G.tail = [v u,v a,v b] := by simp [ti,tj,hk]
  have cy : G.Cycle [i,j,rev k] := by
    refine ⟨by simp,⟨v u,ti,tj.trans hi.symm,hk.trans hj.symm,?_⟩,ts.symm ▸ nd⟩
    simpa [Walk,head] using tk
  obtain ⟨s,ex⟩ := cy.sideExact t.sphere
  apply none
  refine ⟨_,⟨cy,by simp,s,ex,?_⟩,by simp,?_⟩
  · intro q
    have z := m.toStars.missing ha ab miss (m.toStars.side hu ha ua q ti hi)
    have e := at_edge t q ti hi
    have offi : G.off [i,j,rev k] (flank G q i) := by
      rw [off,ts]
      simp [e.1,e.2.1,z]
    exact ⟨_,offi,(onSide_of s q (d:=i) (by simp) offi).2,by simp⟩
  · rw [ts]
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact inside hu
    · exact inside ha
    · exact inside hb

theorem three (p : Within g 3 u w) (eq : v u = v w) : u = w := by
  cases p with
  | stay => rfl
  | @step _ a _ _ hu ua p =>
    cases p with
    | stay ha => exact False.elim (different (m.edge _ _ hu ha ua) t eq)
    | @step _ b _ _ ha ab p =>
      cases p with
      | stay => exact m.localInj _ _ _ ha ua.symm ab eq
      | step hb bw e =>
        cases e with
        | stay hw =>
          have ub := m.triangle t none hu ha hb ua ab
            (by rw [eq]; exact m.edge _ _ hw hb bw.symm)
          exact m.localInj _ _ _ hb ub.symm bw eq

private theorem quadrilateral (hu : Internal g u) (ha : Internal g a)
    (hb : Internal g b) (hc : Internal g c) (hw : Internal g w)
    (ua : adjacent g u a) (ab : adjacent g a b) (bc : adjacent g b c) (cw : adjacent g c w)
    (eq : v u = v w) : u = w := by
  apply Classical.byContradiction
  intro distinct
  have ub : ¬G.H (v u) (v b) := fun ed => distinct (m.three t none
    (.step hu (m.triangle t none hu ha hb ua ab ed) (.step hb bc (.step hc cw (.stay hw)))) eq)
  have ac : ¬G.H (v a) (v c) := fun ed => distinct (m.three t none
    (.step hu ua (.step ha (m.triangle t none ha hb hc ab bc ed) (.step hc cw (.stay hw)))) eq)
  have nub : v u ≠ v b := by
    intro same
    have h := m.localInj _ _ _ ha ua.symm ab same
    subst b
    exact distinct (m.localInj _ _ _ hc bc.symm cw eq)
  have nac : v a ≠ v c := by
    intro same
    have h := m.localInj _ _ _ hb ab.symm bc same
    subst c
    exact distinct (m.localInj _ _ _ ha ua.symm cw eq)
  have e1 := m.edge _ _ hu ha ua
  have e2 := m.edge _ _ ha hb ab
  have e3 := m.edge _ _ hb hc bc
  have e4 : G.H (v c) (v u) := by rw [eq]; exact m.edge _ _ hc hw cw
  have nd : [v u,v a,v b,v c].Nodup := by
    simp [different e1 t,different e2 t,different e3 t,(different e4 t).symm,nub,nac]
  obtain ⟨i,ti,hi⟩ := e1
  obtain ⟨j,tj,hj⟩ := e2
  obtain ⟨k,tk,hk⟩ := e3
  obtain ⟨l,tl,hl⟩ := e4
  change G.head i = v a at hi
  have ts : [i,j,k,l].map G.tail = [v u,v a,v b,v c] := by simp [ti,tj,tk,tl]
  have cy : G.Cycle [i,j,k,l] :=
    ⟨by simp,⟨v u,ti,tj.trans hi.symm,tk.trans hj.symm,tl.trans hk.symm,hl⟩,ts.symm ▸ nd⟩
  obtain ⟨s,ex⟩ := cy.sideExact t.sphere
  apply none
  refine ⟨_,⟨cy,by simp,s,ex,?_⟩,by simp,?_⟩
  · intro q
    have e := at_edge t q ti hi
    have offi : G.off [i,j,k,l] (flank G q i) := by
      rw [off,ts]
      have nb : flank G q i ≠ v b := fun et => ub (et ▸ e.2.2.1)
      have nc : flank G q i ≠ v c := fun et => ac (et ▸ e.2.2.2.1)
      simp [e.1,e.2.1,nb,nc]
    exact ⟨_,offi,(onSide_of s q (d:=i) (by simp) offi).2,by simp⟩
  · rw [ts]
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact inside hu
    · exact inside ha
    · exact inside hb
    · exact inside hc

theorem four (p : Within g 4 u w) (eq : v u = v w) : u = w := by
  by_cases near : Within g 3 u w
  · exact m.three t none near eq
  cases p with
  | stay h => exact False.elim (near (.stay h))
  | @step _ a _ _ hu ua p =>
    cases p with
    | stay ha => exact False.elim (near (.step hu ua (.stay ha)))
    | @step _ b _ _ ha ab p =>
      cases p with
      | stay hb => exact False.elim (near (.step hu ua (.step ha ab (.stay hb))))
      | @step _ c _ _ hb bc p =>
        cases p with
        | stay hc => exact False.elim (near (.step hu ua (.step ha ab (.step hb bc (.stay hc)))))
        | step hc cw p =>
          cases p with
          | stay hw => exact m.quadrilateral t none hu ha hb hc hw ua ab bc cw eq

theorem embed (diam : BoundedDiameter g 4) : InternalMap g G v :=
  ⟨fun _ _ hu hw => m.four t none (diam _ _ hu hw),m.edge⟩

end Immersion
end DFlat.Structure
