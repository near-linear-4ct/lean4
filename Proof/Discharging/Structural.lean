import TenDone7
import TenDone8
import SingleTotal
import FlatRoute
import FlatPass
import Discovery

/-! Structural existence theorems on simple spherical triangulations
with at least four vertices. All discharging tables are discharged by
their kernel-verified proofs. The linear count does not by itself bound
the running time of a RAM program. -/
namespace DFlat.Structure
open Plane Charge Graph Rules Flat Cartwheel
variable {n e f : Nat} {G : Plane.Rotation n e f}

theorem minor_cases (t : G.Triangulated) : MinorCases t := by
  intro v deg h
  exact deg.elim (fun d => seven t d h) (fun d => eight t d h)

theorem theorem6_5_i (t : G.Triangulated) {v} (pos : 0 < t.graph.finalCharge (phi t) v) :
    found G (t.graph.Ball v 2) := by
  by_cases low : t.graph.degree v = 7 ∨ t.graph.degree v = 8
  · exact minor_cases t _ low (.inl pos)
  · exact positive_except_seven_eight t (by omega) pos

/-- The new bound is radius 9 for the degree cap, 7 for zero charge
and 9 for the conclusion. -/
theorem radius_nine (t : G.Triangulated) {v}
    (cap : t.graph.capped v 9 8) (zero : t.graph.zeroAt (t.graph.finalCharge (phi t)) v 7) :
    found G (t.graph.Near v 9) :=
  flat_nine (minor_cases t) grouped7 grouped8
    (fun {_ _ _ _ _ _} => third (k:=2)) valid3 cap zero

theorem theorem6_5_iii (t : G.Triangulated) {v}
    (h : ∀ u, t.graph.Near v 12 u → t.graph.degree u ≤ 8 ∧ t.graph.finalCharge (phi t) u = 0) :
    found G (t.graph.Near v 12) :=
  hit.mono (fun _ p => p.mono (by decide : 9 ≤ 12))
    (radius_nine t (v:=v) (fun y p => (h y (p.mono (by decide))).1)
      (fun y p => (h y (p.mono (by decide))).2))

theorem local_objects (t : G.Triangulated) :
    LocalObjects (support G) t.graph (t.graph.finalCharge (phi t))
      (t.graph.bounded (support G) (shortCycle G))
      (t.graph.bounded (support G) (configuration G)) :=
  local_family (minor_cases t) grouped7 grouped8
    (fun {_ _ _ _ _ _} => third (k:=2)) valid3

/-- Theorem 3.3, the linear number assertion. -/
theorem theorem3_3_count (t : G.Triangulated) :
    linearFamily (support G) t.graph (t.graph.bounded (support G) (shortCycle G)) ∨
    linearFamily (support G) t.graph (t.graph.bounded (support G) (configuration G)) :=
  linear_of_local t.localTriangles t.euler (Rules.upper t) (local_objects t)

/-- Corollary 3.4, linear number assertion strengthened to chordless obstructions. -/
theorem corollary3_4_count (t : G.Triangulated) :
    linearFamily (support G) t.graph (t.graph.bounded (support G) (chordless G)) ∨
    linearFamily (support G) t.graph (t.graph.bounded (support G) (induced G)) :=
  (linear_of_local t.localTriangles t.euler (Rules.upper t)
    (refine_family t (local_objects t))).imp_left (family_shorten t)

/-- One common selector, with at most a factor 247 loss. Its
representation of an occurrence need not be unique. -/
theorem discover (t : G.Triangulated) (rows : G.Rows) :
    Discovery.Output G t (chordless G) (Discovery.choose rows t) ∨
    Discovery.Output G t (induced G) (Discovery.choose rows t) :=
  Discovery.selection rows t (corollary3_4_count t)

#print axioms theorem6_5_i
#print axioms theorem6_5_ii
#print axioms theorem6_5_iii
#print axioms radius_nine
#print axioms theorem3_3_count
#print axioms corollary3_4_count
#print axioms discover

end DFlat.Structure
