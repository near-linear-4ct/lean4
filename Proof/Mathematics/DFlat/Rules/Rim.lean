import DFlat.Rules.FiveData

namespace DFlat.Rules

/-- When the receiving vertex has degree 12, the arrow in every
surviving case is flanked on both sides by degree-five neighbors. -/
def forcesFive (r : Row) := r.lo == 5 && r.hi == 5

def checkedRim (p : PC) :=
  let t := p.target
  let i := p.source
  let r := p.rule.row t
  let j := p.rule.spin false t i
  ((r.hi != 0 && r.hi < 12) ||
   ((i != 0 && j != 0) && forcesFive (p.rule.row j) &&
     r.ns.any fun k => k != 0 && p.rule.spin false t k == i && forcesFive (p.rule.row k)))

theorem rim_table : survivors.all checkedRim = true := by decide +kernel

variable {n e f : Nat} {G : Plane.Rotation n e f} {h : G.Triangulated}
  {u v : Fin (n+1)} {p : PC} {F : Nat → Fin (n+1)}

theorem rim_five (mem : p ∈ survivors) (glue : Glued h p u v F)
    (degree : h.graph.degree v = 12) :
    (∃ b, Rotation.Turn G v u b ∧ h.graph.degree b = 5) ∧
    (∃ a, Rotation.Turn G v a u ∧ h.graph.degree a = 5) := by
  have tab := List.all_eq_true.mp rim_table _ mem
  simp only [checkedRim,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,
    List.any_eq_true,beq_iff_eq] at tab
  have five (i) (e : forcesFive (p.rule.row i) = true) : h.graph.degree (F i) = 5 := by
    have d := glue.degree i
    simp only [forcesFive,Bool.and_eq_true,beq_iff_eq] at e
    simp only [Row.allows,Function.comp_apply,e.1,e.2] at d
    omega
  rcases tab with bad|⟨⟨⟨hi,hj⟩,fj⟩,k,_,⟨hk,sk⟩,fk⟩
  · have d := glue.degree p.target
    simp only [Row.allows,Function.comp_apply,glue.target,degree] at d
    omega
  · rw [← glue.target,← glue.source]
    exact ⟨⟨_,glue.turn _ _ _ hi hj rfl,five _ fj⟩,
      ⟨_,glue.turn _ _ _ hk hi sk,five _ fk⟩⟩

end DFlat.Rules
