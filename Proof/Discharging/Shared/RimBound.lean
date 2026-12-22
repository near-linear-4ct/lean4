import Fifth
import DFlat.Rules.RimBoundSearch
import DFlat.Rules.RimBoundGlue

namespace DFlat.Rules
open Structure Plane Trace
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def Cover.rimOrdered (entries : Fin 8202 → Patch) (p : PC) : Cover → Bool
  | .leaf i m =>
    Rim.indices.contains i.val && ((m.orders == Rim.rows i || m.orders == (Rim.rows i).map List.reverse) &&
    (vertices (entries i)).all (fun x => m.atV x == p.target || degree (entries i) x ≤ 8))
  | .split _ a b => a.rimOrdered entries p && b.rimOrdered entries p

def RimReady (entries : Fin 8202 → Patch) (p : PC) : Prop :=
  ∀ (n e f : Nat) (M : Plane.Rotation n e f) (h : M.Triangulated) (u v : Fin (n+1))
    (F : Nat → Fin (n+1)), Glued h p u v F →
    ∃ (i : Fin 8202) (m : Copy), i.val ∈ Rim.indices ∧ EmbeddedCopy h p u v F entries Rim.rows i m

theorem Cover.rimReady {entries : Fin 8202 → Patch} {c : Cover} {p : PC}
    (ok : c.check entries p p.rule.row = true)
    (mark : c.rimOrdered entries p = true) : RimReady entries p := by
  intro n e f M h u v F glued
  suffices ∀ (r : Nat → Row), c.check entries p r = true →
      (∀ i, (r i).allows (h.graph.degree (F i))) →
      ∃ (i : Fin 8202) (m : Copy), i.val ∈ Rim.indices ∧ EmbeddedCopy h p u v F entries Rim.rows i m by
    exact this _ ok glued.degree
  clear ok
  induction c with
  | leaf i m =>
    intro r t w
    simp only [rimOrdered,Bool.and_eq_true,List.contains_iff_mem,Bool.or_eq_true,
      beq_iff_eq,List.all_eq_true,mem_vertices,decide_eq_true_eq] at mark
    have occ : Occurs (entries i) p (h.graph.degree ∘ F) m := copy_sound (r := r) t w
    refine ⟨i,m,mark.1,glued,occ,mark.2.1,?_⟩
    intro x hx
    refine ⟨glued.near _ (occ.labels _ hx),?_⟩
    rcases mark.2.2 x hx with e|l
    · exact Or.inl ((congrArg F e).trans glued.target)
    · exact Or.inr (Nat.le_trans (Nat.le_of_eq (occ.degree x hx)) l)
  | split v a b ia ib =>
    simp only [rimOrdered,Bool.and_eq_true] at mark
    intro r t f
    simp only [check,Bool.and_eq_true,beq_iff_eq] at t
    have k : h.graph.degree (F v) = 5 ∨ h.graph.degree (F v) = 6 := by
      have z := f v
      unfold Row.allows at z
      omega
    have w : ∀ j, (narrow r v (h.graph.degree (F v)) j).allows (h.graph.degree (F j)) := by
      intro j
      by_cases e : j = v
      · simp [narrow,e,Row.allows]
      · simp [narrow,e,f]
    rcases k with e|e
    · rw [e] at w
      exact ia mark.1 _ t.2.1 w
    · rw [e] at w
      exact ib mark.2 _ t.2.2 w



namespace Rim
open Propagation



noncomputable def proof46 : Cover := (.split 3 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 3, 5, 4],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 1, 3, 5, 4],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem solved46 : RimReady catalogue pc46 :=
  Cover.rimReady (c := proof46) (by decide +kernel) (by decide +kernel)


noncomputable def proof98 : Cover := (.split 3 (.leaf 0 ⟨[0, 0, 0, 0, 0, 0, 1, 4, 5, 3],[[3, 4, 9, 7, 2], [2, 6, 9, 8, 1], [1, 7, 9, 5, 0], [5, 8, 7, 6, 4]]⟩) (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 5, 3, 1, 4],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩))

theorem solved98 : RimReady catalogue pc98 :=
  Cover.rimReady (c := proof98) (by decide +kernel) (by decide +kernel)


noncomputable def proof185 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 6, 3, 4, 5],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem solved185 : RimReady catalogue pc185 :=
  Cover.rimReady (c := proof185) (by decide +kernel) (by decide +kernel)


noncomputable def proof207 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 4, 3, 6, 5],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem solved207 : RimReady catalogue pc207 :=
  Cover.rimReady (c := proof207) (by decide +kernel) (by decide +kernel)


noncomputable def proof385 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 5, 3, 7, 6],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem solved385 : RimReady catalogue pc385 :=
  Cover.rimReady (c := proof385) (by decide +kernel) (by decide +kernel)


noncomputable def proof445 : Cover := (.leaf 1 ⟨[0, 0, 0, 0, 0, 0, 0, 7, 3, 5, 6],[[1, 10, 8, 6, 0], [5, 6, 7, 10, 9, 4], [3, 4, 8, 10, 2], [2, 9, 8, 7, 1]]⟩)

theorem solved445 : RimReady catalogue pc445 :=
  Cover.rimReady (c := proof445) (by decide +kernel) (by decide +kernel)


noncomputable def proof1828 : Cover := (.leaf 1565 ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 7, 3, 9, 8, 2],[[4, 5, 10, 11, 3], [6, 13, 11, 9, 5], [2, 3, 9, 10, 13, 12, 14, 1], [8, 14, 11, 13, 7], [7, 12, 11, 10, 6], [1, 11, 12, 8, 0]]⟩)

theorem solved1828 : RimReady catalogue pc1828 :=
  Cover.rimReady (c := proof1828) (by decide +kernel) (by decide +kernel)

variable {n e f : Nat} {M : Plane.Rotation n e f} {h : M.Triangulated}
  {a b x y : Fin (n+1)}

private theorem ordered_stars {i : Fin 8202} {m : Copy} (which : i.val ∈ indices)
    (ok : Ordered rows i m) :
    Star.check (catalogue i) m.orders (Structure.start i) (rest i) = true := by
  have cases : i = 0 ∨ i = 1 ∨ i = 1565 := by
    simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at which
    simp only [Fin.ext_iff]
    exact which
  rcases ok with eq|eq <;> rw [eq] <;> rcases cases with rfl|rfl|rfl <;> decide +kernel

theorem obstruction (absent : ¬found M (h.graph.Ball y 2)) {p : PC}
    (solved : RimReady catalogue p) (glue : ∃ F, Glued h p x y F) : False := by
  obtain ⟨F,q⟩ := glue
  obtain ⟨i,m,idx,c⟩ := solved _ _ _ _ _ _ _ _ q
  obtain ⟨b⟩ := localize_checked c (ordered_stars idx c.order)
  obtain ⟨o,prop,ne,sub⟩ := b.object
  exact absent ⟨o,prop.imp And.left And.left,ne,sub⟩

theorem low_impossible (absent : ¬found M (h.graph.Ball y 2)) {p : PC}
    (mem : p ∈ actual ++ clashes) (active : Live h x y p) : False := by
  rcases List.mem_append.mp mem with ok|bad
  · simp only [actual,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact obstruction absent solved46 (glue46 h active)
    · exact obstruction absent solved98 (glue98 h active)
    · exact obstruction absent solved185 (glue185 h active)
    · exact obstruction absent solved207 (glue207 h active)
    · exact obstruction absent solved385 (glue385 h active)
    · exact obstruction absent solved445 (glue445 h active)
    · exact obstruction absent solved1828 (glue1828 h active)
  · exact clash_excluded bad active

def fiveTest (p : PC) :=
  let s := p.source
  let t := p.target
  let r := p.rule.row t
  let j := p.rule.spin false t s
  (r.hi != 0 && r.hi < 9) ||
  ((0 < (p.rule.row s).hi && (p.rule.row s).hi ≤ 7) &&
   ((s != 0 && j != 0) && forcesFive (p.rule.row j) &&
    r.ns.any fun k => k != 0 && p.rule.spin false t k == s && forcesFive (p.rule.row k)))

theorem fiveTest_ok : survivors.all fiveTest = true := by decide +kernel

theorem at_five (high : 9 ≤ h.graph.degree y)
    (L : Rotation.Turn M y a x) (R : Rotation.Turn M y x b)
    (absent : ¬ found M (h.graph.Ball y 2)) (eq : phi h x y = 5) :
    h.graph.degree a = 5 ∧ h.graph.degree x ≤ 7 ∧ h.graph.degree b = 5 := by
  obtain ⟨p,m,F,g⟩ := equal_five h absent eq
  have tab := List.all_eq_true.mp fiveTest_ok _ m
  simp only [fiveTest,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,
    List.any_eq_true,beq_iff_eq] at tab
  have five (i) (e : forcesFive (p.rule.row i) = true) : h.graph.degree (F i) = 5 := by
    have d := g.degree i
    simp only [forcesFive,Bool.and_eq_true,beq_iff_eq] at e
    simp only [Row.allows,Function.comp_apply,e.1,e.2] at d
    omega
  rcases tab with bad|⟨bound,⟨⟨hi,hj⟩,fj⟩,k,_,⟨hk,sk⟩,fk⟩
  · have d := g.degree p.target
    simp only [Row.allows,Function.comp_apply,g.target] at d
    omega
  · have d := g.degree p.source
    simp only [Row.allows,Function.comp_apply,g.source] at d
    have prev := g.turn _ _ _ hk hi sk
    have next := g.turn _ _ _ hi hj rfl
    rw [g.target,g.source] at prev next
    rw [← prev.prev h L,← next.next h R]
    exact ⟨five k fk,by omega,five _ fj⟩

end Rim
end DFlat.Rules

namespace DFlat.Structure
open Plane Rules
variable {n e f : Nat} {G : Plane.Rotation n e f}
  {a x b y : Fin (n+1)}

theorem rim_bound (t : G.Triangulated)
    (high : 9 ≤ t.graph.degree y)
    (L : Rules.Rotation.Turn G y a x) (R : Rules.Rotation.Turn G y x b)
    (la : 5 ≤ t.graph.degree a) (lx : 5 ≤ t.graph.degree x) (lb : 5 ≤ t.graph.degree b)
    (absent : ¬found G (t.graph.Ball y 2)) :
    phi t x y ≤ (rimBound (min (t.graph.degree a) 9) (min (t.graph.degree x) 9)
      (min (t.graph.degree b) 9) : Int) := by
  apply Int.le_of_not_gt
  intro excess
  by_cases lo : rimBound (min (t.graph.degree a) 9) (min (t.graph.degree x) 9)
      (min (t.graph.degree b) 9) < 4
  · obtain ⟨p,m,l⟩ := Rim.low_force high L R la lx lb lo excess
    exact Rim.low_impossible absent m l
  have up := lemma7_2_bound t x y absent
  obtain ⟨d1,d2,d3⟩ := Rim.at_five high L R absent (show phi t x y = 5 by omega)
  have k : t.graph.degree x = 5 ∨ t.graph.degree x = 6 ∨ t.graph.degree x = 7 := by omega
  rw [d1,d3] at excess
  rcases k with k|k|k <;> rw [k] at excess <;> exact (Int.not_lt.mpr up) excess

#print axioms rim_bound
end DFlat.Structure
