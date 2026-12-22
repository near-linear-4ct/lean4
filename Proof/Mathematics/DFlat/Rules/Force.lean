import DFlat.Rules.Cases
import DFlat.Rules.Codes

/-!
Coverage of the active rule sets. This selects a candidate with a given
set of rule names. Realizability and coverage of its geometric gluing
are separate statements.
-/
namespace DFlat.Rules
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem tags : candidates.map Candidate.id = List.range candidates.length := by decide +kernel

theorem searched : search codes combined 84 6 [] candidates = true := by decide +kernel

theorem force {V : Type} {G : Frame V} {u v : V} {P : Rule → Prop}
    (cyc : Periodic G) (sound : ∀ r, P r → Applies G u v r)
    (high : 5 < transfer rules P) :
    ∃ p ∈ combined, ∀ i ∈ p.members, Active rules P i := by
  rw [← projection] at high ⊢
  exact exhaustive cyc sound searched (by simp) (aligned tags) high

theorem six {n e f : Nat} {M : Plane.Rotation n e f} (h : M.Triangulated)
    {u v : Fin (n+1)} (high : 5 < phi h u v) :
    ∃ p ∈ combined, ∀ i ∈ p.members, Active rules (Applies (Rotation.frame h) u v) i := by
  apply force (Rotation.periodic h) (u := u) (v := v) (fun _ p => p)
  unfold phi at high
  omega

#print axioms six
end DFlat.Rules
