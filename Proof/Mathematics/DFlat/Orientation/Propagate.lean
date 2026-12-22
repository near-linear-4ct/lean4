import DFlat.Orientation.Model

namespace DFlat.Orientation
open Plane Plane.Rotation Structure Trace

/-- The two common neighbors are computed in the free completion.
They may include ring positions. -/
def Regular (g : Patch) : Prop :=
  ∀ i j, Internal g i → Internal g j → adjacent g i j →
    ∃ a b, a ≠ b ∧ ∀ z, (adjacent g i z ∧ adjacent g j z) ↔ z = a ∨ z = b

variable {n e f : Nat} {G : Rotation n e f} {g : Patch} {v : Nat → Fin (n+1)}
    {i j k l : Nat}

structure Geometry (g : Patch) (G : Rotation n e f) (v : Nat → Fin (n+1)) : Prop where
  tri : ∀ d, G.step (G.step (G.step d)) = d
  two : ∀ d, G.opposite d ≠ G.opposite (rev d)
  lift : ∀ i j, Internal g i → Internal g j → adjacent g i j →
    ∀ d, G.tail d = v i → G.head d = v j → Common g v i j (G.opposite d)

theorem direct (t : G.Triangulated) (m : Stars g G v) : Geometry g G v :=
  ⟨t.tri,t.third_distinct,m.lift⟩

theorem reversed (t : G.Triangulated) (m : Stars g G v) : Geometry g G.mirror v := by
  have flip (d : Dart e) : G.mirror.opposite d = G.opposite (rev d) := by
    have inv (a) : G.prev a = G.step (G.step a) :=
      G.injective _ _ ((G.step_prev a).trans (t.tri a).symm)
    simp only [opposite,mirror_step,mirror_tail,head,rev_rev,inv,G.follows]
  have p : G.Triangles := ⟨t.unique,t.tri⟩
  refine ⟨p.mirror.tri,?_,?_⟩
  · intro d
    rw [flip,flip,rev_rev]
    exact Ne.symm (t.third_distinct d)
  · intro i j hi hj edge d ti hj'
    rw [flip]
    obtain ⟨u,lt,a,b,eq⟩ := m.lift j i hj hi edge.symm (rev d) hj'
      (by simpa only [head,mirror_tail,rev_rev] using ti)
    exact ⟨u,lt,b,a,eq⟩

theorem rotate (m : Geometry g G v) (p : G.Triangle (v i) (v j) (v k)) :
    G.Triangle (v j) (v k) (v i) := by
  obtain ⟨d,hx,hy,hz⟩ := p
  exact ⟨G.step d,(G.follows d).trans hy,hz,
    (G.follows _).symm.trans ((congrArg G.tail (m.tri d)).trans hx)⟩

/-- Once a face is oriented, the other face at an internal edge is
forced. In particular an internal triangle cannot be sent to a
separating triangle, even though the host need not be 4-connected. -/
theorem across (m : Geometry g G v) (reg : Regular g)
    (hi : Internal g i) (hj : Internal g j) (edge : adjacent g i j)
    (ik : adjacent g i k) (jk : adjacent g j k)
    (il : adjacent g i l) (jl : adjacent g j l) (ne : k ≠ l)
    (p : G.Triangle (v i) (v j) (v k)) :
    G.Triangle (v j) (v i) (v l) := by
  obtain ⟨d,x,y,known⟩ := p
  obtain ⟨a,b,diff,pair⟩ := reg i j hi hj edge
  have opp : G.head (rev d) = v i := by simpa only [head,rev_rev] using x
  obtain ⟨z,_,jz,iz,eq⟩ := m.lift j i hj hi edge.symm (rev d) y opp
  have nz : z ≠ k := by
    intro e
    subst z
    exact m.two d (known.trans eq)
  have same : z = l := by
    have u := (pair k).mp ⟨ik,jk⟩
    have w := (pair l).mp ⟨il,jl⟩
    have t := (pair z).mp ⟨iz,jz⟩
    omega
  exact ⟨rev d,y,opp,eq.symm.trans (congrArg v same)⟩

end DFlat.Orientation
