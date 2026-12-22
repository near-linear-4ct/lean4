import DFlat.Rules.Threshold

/-! Definition 4.2(a), Lemma 7.1's numerical bound and the first
four rule families in its equality case. -/
namespace DFlat.Rules
open Plane
variable {n e f : Nat} {M : Plane.Rotation n e f}

theorem Rotation.actual (h : M.Triangulated) : ExactDegree (Rotation.frame h) :=
  fun x => ⟨h.graph.nb x,rfl,fun y hy => (h.adjacency x y).mpr hy⟩

noncomputable def phi (h : M.Triangulated) (u v : Fin (n+1)) : Int :=
  transfer rules (Applies (Rotation.frame h) u v)

theorem nonnegative (h : M.Triangulated) : h.graph.nonnegative (phi h) :=
  fun _ _ _ => Int.natCast_nonneg _

theorem atMostEight (h : M.Triangulated) (u v : Fin (n+1)) : phi h u v ≤ 8 :=
  Int.ofNat_le.mpr (bound (G := Rotation.frame h) (u := u) (v := v) (fun _ p => p))

theorem eight (h : M.Triangulated) {u v : Fin (n+1)} (eq : phi h u v = 8) :
    FirstSeven (Applies (Rotation.frame h) u v) := by
  apply equality (P := Applies (Rotation.frame h) u v) (Rotation.actual h)
    (u := u) (v := v) (fun _ p => p)
  unfold phi at eq
  omega

theorem upper (h : M.Triangulated) :
    h.graph.upperBound (h.graph.finalCharge (phi h)) :=
  Charge.Graph.upper_of_eight (nonnegative h) (fun u v _ => atMostEight h u v)

#print axioms atMostEight
#print axioms eight
#print axioms upper

end DFlat.Rules
