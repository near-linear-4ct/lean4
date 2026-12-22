import TenDone9
import TenDone10
import DFlat.Simultaneous.Amplify

/-! Theorem 6.5(ii), including the degree 9 and 10 computer checks.
The definition found uses the non-extended ball of the original graph. -/
namespace DFlat.Structure
open Plane Charge Rules
variable {n e f : Nat} {G : Plane.Rotation n e f} {x : Fin (n+1)}

theorem high_centers (t : G.Triangulated)
    (d : 9 ≤ t.graph.degree x) (h : 0 ≤ t.graph.finalCharge (phi t) x) :
    found G (t.graph.Ball x 2) := by
  have cases : t.graph.degree x = 9 ∨ t.graph.degree x = 10 ∨ t.graph.degree x = 11 ∨
      12 ≤ t.graph.degree x := by omega
  rcases cases with a|b|c|l
  · exact nine t a h
  · exact ten t b h
  · exact eleven t c h
  · exact twelve t l h

theorem theorem6_5_ii (t : G.Triangulated)
    (d : 9 ≤ t.graph.degree x) (h : t.graph.finalCharge (phi t) x = 0) :
    found G (t.graph.Ball x 2) :=
  high_centers t d (Int.le_of_eq h.symm)

theorem positive_except_seven_eight (t : G.Triangulated)
    (other : t.graph.degree x ≠ 7 ∧ t.graph.degree x ≠ 8)
    (h : 0 < t.graph.finalCharge (phi t) x) : found G (t.graph.Ball x 2) := by
  by_cases lt : t.graph.degree x ≤ 6
  · exact outside_middle t (.inl lt) (.inl h)
  · exact high_centers t (by omega) (Int.le_of_lt h)

#print axioms theorem6_5_ii
#print axioms positive_except_seven_eight
#print axioms Simultaneous.Chance.State.high_probability
end DFlat.Structure
