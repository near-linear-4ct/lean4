import DFlat.Flat.PairMap

namespace DFlat.Flat.Pair
open Plane Cartwheel Rules Rules.Rotation

def fixed (a : State) (i d : Nat) :=
  i ≤ 5*a.word.length && a.lo i == d && a.hi i == d

def intersection (a b : State) (i j d : Nat) :=
  i ≤ 5*a.word.length && j ≤ 5*b.word.length &&
  max (a.lo i) (b.lo j) == d && min (a.hi i) (b.hi j) == d

def exactSlot (a b : State) (ps : List Link) (m : Nat × Nat) :=
  let i := m.1
  let d := m.2
  if i < 64 then close a i &&
    (fixed a i d || ps.any (fun p => p.1 == i && intersection a b i p.2 d))
  else close b (i-64) && fixed b (i-64) d

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x y : Fin (n+1)} {F H : Nat → Fin (n+1)} {a b : State}
    {ps : List Link}

private theorem exactDegree (p : a.Realizes t x F) {i d} (h : fixed a i d = true) :
    t.graph.degree (F i) = d := by
  simp only [fixed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have q := p.bounds i h.1.1
  simp only [Function.comp_apply] at q
  omega

theorem slot (p : a.Realizes t x F) (q : b.Realizes t y H) (same : Agree F H ps)
    {m : Nat × Nat} (ok : exactSlot a b ps m = true) :
    t.graph.degree (vertex F H m.1) = m.2 ∧
      (t.graph.Ball x 2 (vertex F H m.1) ∨ t.graph.Ball y 2 (vertex F H m.1)) := by
  obtain ⟨i,d⟩ := m
  by_cases h : i < 64
  · simp only [vertex,exactSlot,ite_eq_left h,Bool.and_eq_true,Bool.or_eq_true,
      List.any_eq_true,beq_iff_eq] at ok ⊢
    refine ⟨?_,.inl (ball p ok.1)⟩
    rcases ok.2 with a|⟨⟨u,j⟩,m,e,c⟩
    · exact exactDegree p a
    change u = i at e
    subst u
    have eq : F i = H j := same _ m
    change intersection _ _ _ j _ = true at c
    simp only [intersection,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at c
    have pi := p.bounds i c.1.1.1
    have qj := q.bounds j c.1.1.2
    simp only [Function.comp_apply] at pi qj
    rw [← eq] at qj
    omega
  · simp only [vertex,exactSlot,ite_eq_right h,Bool.and_eq_true] at ok ⊢
    exact ⟨exactDegree q ok.2,.inr (ball q ok.1)⟩

structure Certificate where
  steps : List Move
  copy : Probe.Evidence

def check (entries : Fin 8202 → Trace.Patch) (start : Fin 8202 → Structure.Spoke)
    (rest : Fin 8202 → List Structure.Spoke) (p : Input) (c : Certificate) :=
  let (a,i,b,j) := p
  let m := c.copy
  let g := entries m.id
  match run (Fan.triangles a.word) (Fan.triangles b.word) c.steps [(0,j),(i,0)] with
  | none => false
  | some h => short a && ((Probe.needs g m).all (exactSlot a b h) &&
      Probe.check g (start m.id) (rest m.id) m (spun h a b))

end DFlat.Flat.Pair
