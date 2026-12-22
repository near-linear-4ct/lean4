import DFlat.Rules.Standard

namespace DFlat.Rules
open Structure Plane Trace

def Cover.oriented (entries : Fin 8202 → Patch) (p : PC) : Cover → Bool
  | .leaf i m =>
    used.contains i.val && ((m.orders == standard i || m.orders == (standard i).map List.reverse) &&
    (vertices (entries i)).all (fun x => m.atV x == p.target || degree (entries i) x ≤ 8))
  | .split _ a b => a.oriented entries p && b.oriented entries p

def Ready (entries : Fin 8202 → Patch) (p : PC) : Prop :=
  ∀ (n e f : Nat) (M : Plane.Rotation n e f) (h : M.Triangulated) (u v : Fin (n+1))
    (F : Nat → Fin (n+1)), Glued h p u v F →
    ∃ (i : Fin 8202) (m : Copy), i.val ∈ used ∧ EmbeddedCopy h p u v F entries standard i m

theorem Cover.ready {entries : Fin 8202 → Patch} {c : Cover} {p : PC}
    (ok : c.check entries p p.rule.row = true)
    (mark : c.oriented entries p = true) : Ready entries p := by
  intro n e f M h u v F glued
  suffices ∀ (r : Nat → Row), c.check entries p r = true →
      (∀ i, (r i).allows (h.graph.degree (F i))) →
      ∃ (i : Fin 8202) (m : Copy), i.val ∈ used ∧ EmbeddedCopy h p u v F entries standard i m by
    exact this _ ok glued.degree
  clear ok
  induction c with
  | leaf i m =>
    intro r t w
    simp only [oriented,Bool.and_eq_true,List.contains_iff_mem,Bool.or_eq_true,
      beq_iff_eq,List.all_eq_true,mem_vertices,decide_eq_true_eq] at mark
    have occ : Occurs (entries i) p (h.graph.degree ∘ F) m := copy_sound (r := r) t w
    refine ⟨i,m,mark.1,glued,occ,mark.2.1,?_⟩
    intro x hx
    refine ⟨glued.near _ (occ.labels _ hx),?_⟩
    rcases mark.2.2 x hx with e|l
    · exact Or.inl ((congrArg F e).trans glued.target)
    · exact Or.inr (Nat.le_trans (Nat.le_of_eq (occ.degree x hx)) l)
  | split v a b ia ib =>
    simp only [oriented,Bool.and_eq_true] at mark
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

end DFlat.Rules
