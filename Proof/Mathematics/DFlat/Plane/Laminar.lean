import DFlat.Plane.CutSideBoundary

/-! Rooting the disjoint separating cycles in §13.2. The open interior
is the part of the graph away from the root. A vertex on a cycle is
in its closed interior but is in neither of its open sides. -/
namespace DFlat.Plane.Rotation.Laminar
open Outside

variable {n e f : Nat} {G : Rotation n e f} {x u v : Fin (n+1)}
    {ds es : List (Dart e)}

structure Cut (G : Rotation n e f) (x : Fin (n+1)) (ds : List (Dart e)) where
  tri : G.Triangulated
  cycle : G.Cycle ds
  chordless : G.Chordless ds
  size : ds.length ≤ 5
  root : x ∉ ds.map G.tail
  sides : G.Sides ds
  exactCut : sides.Exact
  occupied : ∀ q, sides.occupied q

noncomputable def make (t : G.Triangulated) (obs : G.Obstructing ds)
    (free : G.Chordless ds) (off : x ∉ ds.map G.tail) : Cut G x ds :=
  ⟨t,obs.1,free,obs.2.1,off,obs.2.2.choose,obs.2.2.choose_spec.1,obs.2.2.choose_spec.2⟩

private theorem lift {A B : Fin (n+1) → Prop} {H : Fin (n+1) → Fin (n+1) → Prop}
    (sub : ∀ z, A z → B z) (edge : ∀ a b, H a b → G.H a b) (p : Inside H A u v) :
    Inside G.H B u v := by
  induction p with
  | stay h => exact .stay (sub _ h)
  | edge e h k => exact .edge (edge _ _ e) (sub _ h) (sub _ k)
  | rev _ ih => exact ih.rev
  | trans _ _ a b => exact a.trans b

namespace Cut

def B (_a : Cut G x ds) (u : Fin (n+1)) : Prop := u ∈ ds.map G.tail

def away (a : Cut G x ds) : Bool := !a.sides.side x

def V (a : Cut G x ds) (u : Fin (n+1)) : Prop :=
  ¬ a.B u ∧ a.sides.side u = a.away

def closed (a : Cut G x ds) (u : Fin (n+1)) : Prop := a.V u ∨ a.B u

variable (a : Cut G x ds)

theorem disjoint (u) (h : a.V u) : ¬ a.B u := h.1

theorem closed_iff (u) : a.closed u ↔ a.sides.region a.away u := by
  unfold closed V B Sides.region
  grind

theorem open_iff (u) : a.V u ↔ u ∈ a.sides.inside a.away :=
  a.sides.mem_inside.symm

theorem outer_iff (u) : ¬ a.V u ↔ a.sides.region (a.sides.side x) u := by
  unfold V B Sides.region away
  generalize (u ∈ ds.map G.tail) = P
  cases a.sides.side x <;> cases a.sides.side u <;> simp

theorem exterior (u) :
    ¬ a.closed u ↔ ¬a.B u ∧ a.sides.side u = a.sides.side x := by
  rw [a.closed_iff]
  unfold Sides.region B away
  generalize (u ∈ ds.map G.tail) = P
  cases a.sides.side x <;> cases a.sides.side u <;> simp

theorem excludes_root : ¬ a.closed x := (a.exterior _).mpr ⟨a.root,rfl⟩

theorem root_path (u) : ¬ a.closed u ↔ Inside G.H (G.off ds) x u := by
  rw [a.exterior]
  constructor
  · rintro ⟨h,e⟩
    exact (Sides.two_components a.tri a.cycle a.chordless a.exactCut a.root h).mpr e.symm
  · intro h
    have ends {w z} (p : Inside G.H (G.off ds) w z) : G.off ds w ∧ G.off ds z := by
      induction p with
      | stay h => exact ⟨h,h⟩
      | edge _ h k => exact ⟨h,k⟩
      | rev _ ih => exact ih.symm
      | trans _ _ b c => exact ⟨b.1,c.2⟩
    exact ⟨(ends h).2,(a.sides.path h).symm⟩

theorem nonempty : ∃ u, a.V u := by
  obtain ⟨u,off,side,_⟩ := a.occupied a.away
  exact ⟨u,off,side⟩

theorem two (len : ds.length = 5) : ∃ u v, a.V u ∧ a.V v ∧ u ≠ v := by
  obtain ⟨u,off,side,extra⟩ := a.occupied a.away
  obtain ⟨v,hv,dv,ne⟩ := extra len
  exact ⟨u,v,⟨off,side⟩,⟨hv,dv⟩,ne.symm⟩

theorem boundary : ∃ u, a.B u := by
  obtain ⟨d,m⟩ := a.cycle.nonempty
  exact ⟨_,List.mem_map_of_mem m⟩

theorem boundary_connected : Connected G.H a.B := by
  obtain ⟨r⟩ := a.cycle.rim true
  intro u v hu hv
  suffices ∀ w, Orbit r.move u w → a.B w ∧ Inside G.H a.B u w from
    (this _ (r.walk a.cycle hu hv)).2
  intro w p
  induction p with
  | refl => exact ⟨hu,.stay hu⟩
  | @next w _ ih =>
    have m : a.B (r.move w) := ((r.outer w ih.1).nodes a.cycle).2
    exact ⟨m,ih.2.trans (.edge ⟨r.out w,r.start w ih.1,rfl⟩ ih.1 m)⟩

theorem open_connected : Connected G.H a.V := by
  intro u v hu hv
  exact lift (fun _ h => (a.open_iff _).mpr h) (fun _ _ e => e)
    (Sides.open_connected a.tri a.cycle a.chordless a.exactCut a.away u v
      ((a.open_iff u).mp hu) ((a.open_iff v).mp hv))

theorem connected : Connected G.H a.closed := by
  intro u v hu hv
  exact lift (fun _ h => (a.closed_iff _).mpr h) (fun _ _ e => e.1)
    (a.sides.closed_connected a.cycle a.away u v
      ((a.closed_iff u).mp hu) ((a.closed_iff v).mp hv))

theorem outside_connected : Connected G.H (fun u => ¬a.V u) := by
  intro u v hu hv
  exact lift (fun _ h => (a.outer_iff _).mpr h) (fun _ _ e => e.1)
    (a.sides.closed_connected a.cycle _ u v
      ((a.outer_iff u).mp hu) ((a.outer_iff v).mp hv))

theorem stays_outside {A : Fin (n+1) → Prop} (conn : Connected G.H A)
    (off : ∀ z, A z → ¬a.B z) (hu : A u) (out : ¬a.closed u) (hv : A v) :
    ¬a.closed v := by
  have eq := a.sides.path (lift off (fun _ _ h => h) (conn _ _ hu hv))
  exact (a.exterior v).mpr ⟨off _ hv,eq.symm.trans ((a.exterior u).mp out).2⟩

/-- If another boundary lies inside, its entire closed side lies strictly
inside. The complement of the open interior is connected to the root. -/
theorem nested (b : Cut G x es) (incl : ∀ z, b.B z → a.V z) :
    ∀ z, b.closed z → a.V z := by
  intro z hz
  apply Classical.byContradiction
  intro h
  exact b.stays_outside a.outside_connected (fun v h' m => h' (incl v m))
    (fun t => a.excludes_root (.inl t)) b.excludes_root h hz

end Cut

theorem laminar (a : Cut G x ds) (b : Cut G x es)
    (dis : ∀ z, a.B z → b.B z → False) :
    (∀ z, a.closed z → b.closed z → False) ∨
    (∀ z, a.closed z → b.V z) ∨ (∀ z, b.closed z → a.V z) := by
  by_cases ab : ∀ z, a.B z → b.V z
  · exact .inr (.inl (b.nested a ab))
  by_cases ba : ∀ z, b.B z → a.V z
  · exact .inr (.inr (a.nested b ba))
  obtain ⟨i,hi⟩ := Classical.not_forall.mp ab
  obtain ⟨j,hj⟩ := Classical.not_forall.mp ba
  obtain ⟨mi,ni⟩ := Classical.not_imp.mp hi
  obtain ⟨mj,nj⟩ := Classical.not_imp.mp hj
  have outer : ∀ z, b.B z → ¬a.closed z := fun z hz =>
    a.stays_outside b.boundary_connected (fun w hw atA => dis w atA hw) mj
      (fun h => h.elim nj (fun m => dis j m mj)) hz
  left
  intro z hz
  exact b.stays_outside a.connected (fun w hw m => outer w m hw) (.inr mi)
    (fun h => h.elim ni (dis i mi)) hz

/-- A connected graph with a nonempty proper vertex subset has an edge
leaving it. The direction works also when a path is given backwards. -/
private theorem leaving (A : Fin (n+1) → Prop) (a : A u) (b : ¬ A v) :
    ∃ i j, A i ∧ ¬ A j ∧ G.H i j := by
  apply Classical.byContradiction
  intro miss
  have move (i j) (e : G.H i j) (hi : A i) : A j := by
    apply Classical.byContradiction
    intro hj
    exact miss ⟨i,j,hi,hj,e⟩
  have path {i j} (p : Inside G.H (fun _ => True) i j) : A i ↔ A j := by
    induction p with
    | stay => rfl
    | edge e => exact ⟨move _ _ e,move _ _ (reverse_adj e)⟩
    | rev _ ih => exact ih.symm
    | trans _ _ s t => exact s.trans t
  exact b ((path (G.connected _ _ trivial trivial)).mp a)

/-- A separating cycle has a point outside; the first edge leaving its
boundary cannot end on any other member of a non-touching family. -/
theorem root_exists (_t : G.Triangulated) (L : List (List (Dart e)))
    (obs : ∀ ds ∈ L, G.Obstructing ds)
    (pair : L.Pairwise (fun ds es => ∀ u v, u ∈ ds.map G.tail → v ∈ es.map G.tail →
      u ≠ v ∧ ¬ G.H u v)) :
    ∃ x, ∀ ds ∈ L, x ∉ ds.map G.tail := by
  cases L with
  | nil => exact ⟨0,by simp⟩
  | cons ds l =>
    obtain ⟨c,_,s,_,occ⟩ := obs ds List.mem_cons_self
    obtain ⟨a,ha⟩ := c.nonempty
    obtain ⟨v,hv,_⟩ := occ true
    obtain ⟨i,x,m,away,h⟩ := leaving (G:=G) (fun u => u ∈ ds.map G.tail)
      (List.mem_map_of_mem ha) hv
    refine ⟨x,?_⟩
    intro es he hx
    rcases List.mem_cons.mp he with rfl|t
    · exact away hx
    · exact ((List.pairwise_cons.mp pair).1 es t i x m hx).2 h

#print axioms laminar
#print axioms root_exists
end DFlat.Plane.Rotation.Laminar
