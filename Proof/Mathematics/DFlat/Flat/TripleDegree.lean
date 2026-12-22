import DFlat.Flat.PairMap

/-! A three-cartwheel compatibility test for slots forced to represent
one host vertex by two checked overlaps. -/
namespace DFlat.Flat.Pair
open Plane
variable {n e f : Nat} {G : Rotation n e f} {t : G.Triangulated}
  {a b c : State} {x y z : Fin (n+1)}
  {F H K : Nat → Fin (n+1)} {left right : List Link}

def commonDegree (a b c : State) (i j k : Nat) : Bool :=
  decide (i ≤ 5*a.word.length ∧ j ≤ 5*b.word.length ∧ k ≤ 5*c.word.length ∧
    max (max (a.lo i) (b.lo j)) (c.lo k) ≤ min (min (a.hi i) (b.hi j)) (c.hi k))

theorem commonDegree_sound (p : a.Realizes t x F) (q : b.Realizes t y H) (r : c.Realizes t z K)
    (ab : Agree F H left) (ac : Agree F K right) {i j k : Nat}
    (ij : (i,j) ∈ left) (ik : (i,k) ∈ right)
    (aFit : i ≤ 5*a.word.length) (bFit : j ≤ 5*b.word.length) (cFit : k ≤ 5*c.word.length) :
    commonDegree a b c i j k = true := by
  have first := p.bounds i aFit
  have second := q.bounds j bFit
  have third := r.bounds k cFit
  have eqB : F i = H j := ab _ ij
  have eqC : F i = K k := ac _ ik
  simp only [Function.comp_apply] at first second third
  rw [← eqB] at second
  rw [← eqC] at third
  apply decide_eq_true
  exact ⟨aFit,bFit,cFit,by omega⟩

end DFlat.Flat.Pair
