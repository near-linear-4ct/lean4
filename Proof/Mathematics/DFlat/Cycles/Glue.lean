import DFlat.Plane.SideOrder
import DFlat.Cycles.Four
import DFlat.Cycles.Five

namespace DFlat.Cycles
open Plane Rotation Outside

variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
    {x y z w : Fin (n+1)} {s : G.Sides ds}

theorem boundary_arcs (cy : G.Cycle ds) {xs}
    (h : ds.map G.tail = x::xs) : ds.map G.arc = chain x xs x := by
  obtain ⟨u,t⟩ := cy.closed
  suffices ∀ v l vs, G.Walk v l u → l.map G.tail = v::vs →
      l.map G.arc = chain u vs v by
    cases ds with
    | nil => simp at h
    | cons a ds =>
      have eq := (List.cons.inj h).1
      have hu : x = u := eq.symm.trans t.1
      rw [hu] at h ⊢
      exact this _ _ _ t h
  intro v l
  induction l generalizing v with
  | nil => simp
  | cons a l ih =>
    intro vs p m
    rw [Walk] at p
    obtain ⟨rfl,rfl⟩ := List.cons.inj m
    cases l with
    | nil =>
      have eq : G.head a = u := p.2
      simp [arc,chain,eq]
    | cons b l =>
      have eq : G.tail b = G.head a := p.2.1
      have e := ih (G.head a) (l.map G.tail) p.2 (by rw [List.map_cons,eq])
      rw [List.map_cons,e,List.map_cons,chain,eq]

theorem triangle_glue (cy : G.Cycle ds) (boundary : ds.map G.tail = [x,y,z])
    {c d} (hc : Coloring (s.restrict true) c) (hd : Coloring (s.restrict false) d) :
    ∃ full, Coloring G.H full ∧ (∀ i, s.region false i → full i = d i) ∧
      ∃ f, Permutes f ∧ ∀ i, s.region true i → full i = f (c i) := by
  have distinct (q : Bool) (a) (ha : Coloring (s.restrict q) a) :
      a x ≠ a y ∧ a y ≠ a z ∧ a z ≠ a x := by
    have he := Sides.edges cy s q
    rw [boundary_arcs cy boundary] at he
    exact ⟨ha _ _ (he (x,y) (by simp [chain])),ha _ _ (he (y,z) (by simp [chain])),
      ha _ _ (he (z,x) (by simp [chain]))⟩
  have e1 := distinct _ _ hc
  have e2 := distinct _ _ hd
  apply s.glue hc hd
  rw [boundary]
  simp only [List.mem_cons,List.not_mem_nil]
  grind

/-- For a chordless four-cycle no embedding of a new exterior graph is
needed. The original spherical map gives both side graphs. -/
theorem square_glue (cy : G.Cycle ds) (ex : s.Exact) (sphere : G.Spherical)
    (free : G.Chordless ds) (boundary : ds.map G.tail = [x,y,z,w])
    {c} (hc : Coloring (s.restrict true) c) :
    ∃ d j m, Coloring (s.restrict true) d ∧ Kempe (s.restrict true) c d ∧
      ∀ right, Coloring (s.restrict false) right →
        Four.accepts j m (right x) (right y) (right z) (right w) →
        ∃ u, (u = c ∨ u = d) ∧ ∃ full, Coloring G.H full ∧
          (∀ i, s.region false i → full i = right i) ∧
          ∃ f, Permutes f ∧ ∀ i, s.region true i → full i = f (u i) := by
  have he := Sides.edges cy s true
  have hr := Sides.edges cy s false
  have ho := Sides.disk cy ex sphere free true
  rw [boundary_arcs cy boundary] at he hr ho
  obtain ⟨i,r,j,m,_,hd,mv,cov⟩ := Four.reduce_disk (x:=x) (y:=y) (z:=z) (w:=w) ho he hc
  let d := Four.exchange (s.restrict true) c i r
  refine ⟨d,j,m,hd,mv,?_⟩
  intro right good ok
  have proper : Four.Proper (right x) (right y) (right z) (right w) :=
    ⟨good _ _ (hr (x,y) (by simp [chain])),good _ _ (hr (y,z) (by simp [chain])),
      good _ _ (hr (z,w) (by simp [chain])),good _ _ (hr (w,x) (by simp [chain]))⟩
  obtain ⟨u,f,sel,pf,_,hx,hy,hz,hw⟩ := cov.extend hc hd proper ok
  have hu : Coloring (s.restrict true) u := by rcases sel with rfl|rfl <;> assumption
  have matchAt (v) (hv : v ∈ ds.map G.tail) : right v = f (u v) := by
    rw [boundary] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> symm <;> assumption
  refine ⟨u,sel,s.glue hu good ?_⟩
  intro a ha b hb
  rw [matchAt a ha,matchAt b hb]
  exact ⟨pf.inj,congrArg f⟩

theorem pentagon_glue (cy : G.Cycle ds) (ex : s.Exact) (sphere : G.Spherical)
    (free : G.Chordless ds) {r : Five.Ring (Fin (n+1))}
    (boundary : ds.map G.tail = r.vertices)
    {c} (hc : Coloring (s.restrict true) c) (three : Five.Three (c ∘ r.atPos)) :
    ∃ xs, Five.Saved (s.restrict true) c xs ∧ xs.length ≤ 7 ∧ ∃ p, Five.Shift r p ∧ ∃ m,
      ∀ right, Coloring (s.restrict false) right → Five.Matches m (right ∘ p.atPos) →
        ∃ d ∈ xs, ∃ full, Coloring G.H full ∧
          (∀ v, s.region false v → full v = right v) ∧
          ∃ f, Permutes f ∧ ∀ v, s.region true v → full v = f (d v) := by
  have he := Sides.edges cy s true
  have ho := Sides.disk cy ex sphere free true
  unfold Five.Ring.vertices at boundary
  rw [boundary_arcs cy boundary] at he ho
  exact Five.reduce_sides s boundary hc ⟨he,ho⟩ three

end DFlat.Cycles
