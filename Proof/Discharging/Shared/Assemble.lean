import ElevenSeven
import ElevenSix
import SmallChargeCases

/-! Assemble what has been proved without adding any axiom for the
outstanding cartwheel checks. The levels here are measured on the
sphere, before the short-cycle or configuration branch is chosen. -/
namespace DFlat.Structure
open Plane Charge Graph Rules Cartwheel
variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}

theorem eleven (t : G.Triangulated) {x}
    (deg : t.graph.degree x = 11) (pos : 0 ≤ t.graph.finalCharge (phi t) x) :
    found G (t.graph.Ball x 2) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨v,h,mem,⟨word,l,r⟩|⟨_,w⟩⟩ := eleven_deep t deg pos no
  · exact no (eleven_six t deg h.1 h.2.1 h.2.2 word l r)
  · exact no (eleven_seven t deg pos h mem w)

/-- The degree classes of 6.5(i),(ii) outside the remaining four. -/
theorem outside_middle (t : G.Triangulated) {v}
    (outside : t.graph.degree v ≤ 6 ∨ 11 ≤ t.graph.degree v)
    (active : t.graph.U (t.graph.finalCharge (phi t)) v) :
    found G (t.graph.Ball v 2) := by
  unfold Graph.U at active
  by_cases low : t.graph.degree v ≤ 4
  · exact low_single t v low
  by_cases minor : t.graph.degree v ≤ 6
  · exact small_positive t v (by omega) minor (by omega)
  by_cases d : t.graph.degree v = 11
  · exact eleven t d (by omega)
  exact twelve t (by omega) (by omega)

def Middle (t : G.Triangulated) :=
  ∀ v, 7 ≤ t.graph.degree v → t.graph.degree v ≤ 10 →
    t.graph.U (t.graph.finalCharge (phi t)) v → found G (t.graph.Ball v 2)

theorem Middle.close (h : Middle t) : Medium t where
  small := small_positive t
  medium := by
    intro v lo hi m
    by_cases b : t.graph.degree v ≤ 10
    · exact h v lo b m
    exact outside_middle t (Or.inr (by omega)) m

/-- Remaining local requirements of 8.1, 8.3, 8.5 and 8.6. -/
structure MoreWheels {m : Nat} (G : Graph m) (T : Fin m → Int) (H : (Fin m → Prop) → Prop)
    (gap : Fin m → Fin m → Fin m → Nat) (X : Fin m → Prop)
    (Tri : Fin m → Fin m → Fin m → Prop) : Prop where
  isolated : ∀ v, 7 ≤ G.degree v → G.degree v ≤ 8 → T v = 0 →
    (∀ y ∈ G.nb v, G.degree y ≤ 6) → H (G.Near v 2)
  eightEight : ∀ v u, G.degree v = 8 → G.capped v 3 8 → u ∈ G.nb v → G.degree u = 8 →
    T v = 0 → T u = 0 → H (G.wheels [v,u])
  eightSeven : ∀ v u, G.degree v = 8 → G.capped v 3 8 → G.seven v u →
    (∀ w ∈ G.nb v, w ≠ u → G.degree w ≤ 6) → T v = 0 → T u = 0 → H (G.wheels [v,u])
  eightPair : ∀ v u w, G.degree v = 8 → G.capped v 3 8 → (∀ r ∈ G.nb v, G.degree r ≤ 7) →
    G.closest gap v u w → T v = 0 → T u = 0 → T w = 0 → H (G.wheels [v,u,w]) ∨ X v
  exception : ∀ v, X v → ∃ u, G.Near v 2 u ∧ G.degree u = 8 ∧ (X u → H (G.Near v 5))
  triWheel : ∀ a b c, Tri a b c → T a = 0 → T b = 0 → T c = 0 →
    (∀ u, G.wheels [a,b,c] u → G.degree u ≤ 7) → H (G.wheels [a,b,c])
  sevenOne : ∀ v u, G.degree v = 7 → G.capped v 3 7 → G.seven v u →
    (∀ w ∈ G.nb v, w ≠ u → G.degree w ≤ 6) → T v = 0 → T u = 0 →
    H (G.wheels [v,u]) ∨ ∃ a b c, Tri a b c ∧ ∀ r ∈ [a,b,c], G.wheels [v,u] r
  sevenPair : ∀ v u w, G.degree v = 7 → G.capped v 3 7 → G.pair v u w →
    T v = 0 → T u = 0 → T w = 0 →
    H (G.wheels [v,u,w]) ∨ ∃ a b c, Tri a b c ∧ ∀ r ∈ [a,b,c], G.wheels [v,u,w] r

variable {gap : Fin (n+1) → Fin (n+1) → Fin (n+1) → Nat}
  {X : Fin (n+1) → Prop} {Tri : Fin (n+1) → Fin (n+1) → Fin (n+1) → Prop}

theorem MoreWheels.close (c : MoreWheels t.graph (t.graph.finalCharge (phi t))
    (found G) gap X Tri) :
    t.graph.FlatChecks (t.graph.finalCharge (phi t)) (found G) gap X Tri :=
  ⟨fun h p => hit.mono h p,c.isolated,lemma8_2 t,c.eightEight,c.eightSeven,c.eightPair,
    c.exception,c.triWheel,c.sevenOne,c.sevenPair⟩

theorem packing_of_wheels (b : Middle t)
    (c : MoreWheels t.graph (t.graph.finalCharge (phi t)) (found G) gap X Tri) :
    linearFamily (support G) t.graph (t.graph.bounded (support G) (shortCycle G)) ∨
    linearFamily (support G) t.graph (t.graph.bounded (support G) (configuration G)) :=
  three_three b.close c.close

theorem extraction_of_wheels (b : Middle t)
    (c : MoreWheels t.graph (t.graph.finalCharge (phi t)) (found G) gap X Tri) :
    linearFamily (support G) t.graph (t.graph.bounded (support G) (chordless G)) ∨
    linearFamily (support G) t.graph (t.graph.bounded (support G) (induced G)) :=
  three_four b.close c.close

#print axioms eleven
#print axioms outside_middle
#print axioms packing_of_wheels
#print axioms extraction_of_wheels
end DFlat.Structure
