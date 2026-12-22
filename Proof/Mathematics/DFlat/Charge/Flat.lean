import DFlat.Charge.Transfers

/-! The radius argument of §8. The finite cartwheel checks, Figure 14
and the low-degree configurations remain explicit parameters.
In Lemmas 8.4 and 8.7 the case with no neighbor of degree at least seven
uses Lemma 8.1(3) rather than the multiple-cartwheel checks. -/

namespace DFlat.Charge.Graph

variable {n : Nat} {G : Graph n} {x y z : Fin n} {k m : Nat}

theorem Near.join (p : G.Near x k y) (q : G.Near y m z) : G.Near x (k+m) z := by
  induction q with
  | self => exact p.mono (by omega)
  | step _ e ih => exact .step ih e

theorem Near.one (e : y ∈ G.nb x) : G.Near x 1 y := .step (.self 0) e

def capped (G : Graph n) (x : Fin n) (k d : Nat) : Prop :=
  ∀ y, G.Near x k y → G.degree y ≤ d

def zeroAt (G : Graph n) (T : Fin n → Int) (x : Fin n) (k : Nat) : Prop :=
  ∀ y, G.Near x k y → T y = 0

def seven (G : Graph n) (x y : Fin n) : Prop := y ∈ G.nb x ∧ G.degree y = 7

def pair (G : Graph n) (x y z : Fin n) : Prop := G.seven x y ∧ G.seven x z ∧ y ≠ z

def closest (G : Graph n) (gap : Fin n → Fin n → Fin n → Nat) (x y z : Fin n) : Prop :=
  G.pair x y z ∧ ∀ a b, G.pair x a b → gap x y z ≤ gap x a b

private theorem minPair (gap : Fin n → Fin n → Fin n → Nat) (p : G.pair x y z) :
    ∃ a b, G.closest gap x a b := by
  suffices ∀ j, (∃ a b, G.pair x a b ∧ gap x a b = j) → ∃ a b, G.closest gap x a b from
    this _ ⟨_,_,p,rfl⟩
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rintro ⟨a,b,q,rfl⟩
    by_cases h : ∃ u v, G.pair x u v ∧ gap x u v < gap x a b
    · obtain ⟨u,v,r,lt⟩ := h
      exact ih _ lt ⟨_,_,r,rfl⟩
    · exact ⟨a,b,q,fun u v r => Nat.le_of_not_gt (fun lt => h ⟨u,v,r,lt⟩)⟩

/-- The union of the radius-two wheels. -/
def wheels (G : Graph n) (roots : List (Fin n)) (u : Fin n) : Prop :=
  ∃ r ∈ roots, G.Near r 2 u

private theorem wheels_subset {roots : List (Fin n)} (e : ∀ r ∈ roots, G.Near x k r)
    {u : Fin n} (h : G.wheels roots u) : G.Near x (k+2) u := by
  obtain ⟨r,mem,q⟩ := h
  exact Near.join (e r mem) q

/-- H means a set contains a desired object. The signatures allow
any cyclic gap, exception X, and predicate Tri for the facial triangle
of sevens. Using fewer properties of these only strengthens the implication. -/
structure FlatChecks (G : Graph n) (T : Fin n → Int) (H : (Fin n → Prop) → Prop)
    (gap : Fin n → Fin n → Fin n → Nat) (X : Fin n → Prop)
    (Tri : Fin n → Fin n → Fin n → Prop) : Prop where
  mono : ∀ {A B : Fin n → Prop}, (∀ y, A y → B y) → H A → H B
  isolated : ∀ v, 7 ≤ G.degree v → G.degree v ≤ 8 → T v = 0 →
    (∀ y ∈ G.nb v, G.degree y ≤ 6) → H (G.Near v 2)
  low : ∀ v, G.capped v 2 6 → H (G.Near v 2)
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

private theorem splitSeven (cap : ∀ y ∈ G.nb x, G.degree y ≤ 7) :
    (∀ y ∈ G.nb x, G.degree y ≤ 6) ∨
    (∃ y, G.seven x y ∧ ∀ z ∈ G.nb x, z ≠ y → G.degree z ≤ 6) ∨ ∃ y z, G.pair x y z := by
  by_cases h : ∃ y, G.seven x y
  · obtain ⟨y,s⟩ := h
    by_cases q : ∃ z, G.seven x z ∧ z ≠ y
    · obtain ⟨z,t,d⟩ := q
      exact .inr (.inr ⟨z,y,t,s,d⟩)
    · refine .inr (.inl ⟨y,s,?_⟩)
      intro z hz ne
      have p : G.degree z ≠ 7 := fun e => q ⟨z,⟨hz,e⟩,ne⟩
      have := cap z hz
      omega
  · left
    intro y hy
    have p : G.degree y ≠ 7 := fun e => h ⟨y,hy,e⟩
    have := cap y hy
    omega

private theorem rootsTwo (e : y ∈ G.nb x) : ∀ u ∈ [x,y], G.Near x 1 u := by
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact .self _
  · exact .one e

private theorem rootsThree (p : G.pair x y z) : ∀ u ∈ [x,y,z], G.Near x 1 u := by
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact .self _
  · exact .one p.1.1
  · exact .one p.2.1.1

namespace FlatChecks
variable {H : (Fin n → Prop) → Prop} {T : Fin n → Int}
  {gap : Fin n → Fin n → Fin n → Nat} {X : Fin n → Prop} {Tri : Fin n → Fin n → Fin n → Prop}
  (f : FlatChecks G T H gap X Tri)
include f

private theorem eightStep (d : G.degree x = 8) (cap : G.capped x 3 8) (zero : G.zeroAt T x 1) :
    H (G.Near x 3) ∨ X x := by
  have tx := zero x (.self _)
  by_cases h : ∃ y ∈ G.nb x, G.degree y = 8
  · obtain ⟨y,e,dy⟩ := h
    exact .inl (f.mono (fun _ => wheels_subset (rootsTwo e))
      (f.eightEight x y d cap e dy tx (zero y (.one e))))
  have lower : ∀ y ∈ G.nb x, G.degree y ≤ 7 := by
    intro y e
    have ne : G.degree y ≠ 8 := fun q => h ⟨y,e,q⟩
    have := cap y ((Near.one e).mono (by decide))
    omega
  rcases splitSeven lower with a|⟨y,s,l⟩|⟨y,z,p⟩
  · exact .inl (f.mono (fun _ q => q.mono (by decide)) (f.isolated x (by omega) (by omega) tx a))
  · exact .inl (f.mono (fun _ => wheels_subset (rootsTwo s.1))
      (f.eightSeven x y d cap s l tx (zero y (.one s.1))))
  · obtain ⟨a,b,c⟩ := minPair gap p
    exact (f.eightPair x a b d cap lower c tx (zero a (.one c.1.1.1))
      (zero b (.one c.1.2.1.1))).imp_left (f.mono (fun _ => wheels_subset (rootsThree c.1)))

/-- Lemma 8.4. -/
theorem eight (d : G.degree x = 8) (cap : G.capped x 5 8) (zero : G.zeroAt T x 3) :
    H (G.Near x 5) := by
  rcases f.eightStep d (fun u q => cap u (q.mono (by decide)))
    (fun u q => zero u (q.mono (by decide))) with hit|ex
  · exact f.mono (fun _ p => p.mono (by decide)) hit
  obtain ⟨u,p,du,overlap⟩ := f.exception x ex
  rcases f.eightStep du (fun v q => cap v (p.join q)) (fun v q => zero v (p.join q)) with hit|ex'
  · exact f.mono (fun _ => p.join) hit
  · exact overlap ex'

/-- Lemma 8.7. -/
theorem sevenResult (d : G.degree x = 7) (cap : G.capped x 5 7) (zero : G.zeroAt T x 3) :
    H (G.Near x 5) := by
  have cap3 : G.capped x 3 7 := fun u p => cap u (p.mono (by decide))
  have tx := zero x (.self _)
  have tn : ∀ u ∈ G.nb x, T u = 0 := fun u e => zero u ((Near.one e).mono (by decide))
  have lift : ∀ {rs : List (Fin n)}, (∀ r ∈ rs, G.Near x 1 r) →
      (H (G.wheels rs) ∨ ∃ a b c, Tri a b c ∧ ∀ r ∈ [a,b,c], G.wheels rs r) →
      H (G.Near x 5) := by
    intro rs near hit
    rcases hit with o|⟨a,b,c,t,sub⟩
    · exact f.mono (fun _ p => (wheels_subset near p).mono (by decide)) o
    have h : ∀ r ∈ [a,b,c], G.Near x 3 r := fun r hr => wheels_subset near (sub r hr)
    exact f.mono (fun _ => wheels_subset h)
      (f.triWheel _ _ _ t (zero a (h _ (by simp))) (zero b (h _ (by simp)))
        (zero c (h _ (by simp))) (fun u hu => cap u (wheels_subset h hu)))
  rcases splitSeven (G := G) (x := x) (fun y e => cap3 y ((Near.one e).mono (by decide)))
    with a|⟨y,s,l⟩|⟨y,z,p⟩
  · exact f.mono (fun _ q => q.mono (by decide)) (f.isolated x (by omega) (by omega) tx a)
  · exact lift (rootsTwo s.1) (f.sevenOne _ _ d cap3 s l tx (tn y s.1))
  · exact lift (rootsThree p) (f.sevenPair _ _ _ d cap3 p tx (tn y p.1.1) (tn z p.2.1.1))

/-- Theorem 6.5(iii). Only the inner radius ten needs zero charge. -/
theorem flat (cap : G.capped x 12 8) (zero : G.zeroAt T x 10) : H (G.Near x 12) := by
  by_cases high : ∃ y, G.Near x 7 y ∧ G.degree y = 8
  · obtain ⟨y,p,d⟩ := high
    exact f.mono (fun _ => p.join) (f.eight d (fun u q => cap u (p.join q))
      (fun u q => zero u (p.join q)))
  have cap7 : G.capped x 7 7 := by
    intro y p
    have := cap y (p.mono (by decide))
    have ne : G.degree y ≠ 8 := fun d => high ⟨y,p,d⟩
    omega
  by_cases mid : ∃ y, G.Near x 2 y ∧ G.degree y = 7
  · obtain ⟨y,p,d⟩ := mid
    have h := f.sevenResult d (fun u q => cap7 u (p.join q))
      (fun u q => zero u ((p.join q).mono (by decide)))
    exact f.mono (fun _ q => (p.join q).mono (by decide)) h
  have cap6 : G.capped x 2 6 := by
    intro y p
    have := cap7 y (p.mono (by decide))
    have ne : G.degree y ≠ 7 := fun d => mid ⟨y,p,d⟩
    omega
  exact f.mono (fun _ q => q.mono (by decide)) (f.low _ cap6)

end FlatChecks
end DFlat.Charge.Graph
