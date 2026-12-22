import DFlat.Plane.CutSideComponents

namespace DFlat.Plane.Rotation
open Cut Outside
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
  {s : G.Sides ds} {q : Bool} {u v : Fin (n+1)} {a b : Dart e}

namespace Rim

def move (r : Rim G ds q) (u : Fin (n+1)) := G.head (r.out u)

theorem walk (r : Rim G ds q) (c : G.Cycle ds) (hu : u ∈ ds.map G.tail)
    (hv : v ∈ ds.map G.tail) : Orbit r.move u v := by
  have edge (a) (h : Rotation.outer ds q a) : Orbit r.move (G.tail a) (G.head a) := by
    have e : r.move (G.tail a) = G.head a := by rw [move,r.first a h]
    rw [← e]
    exact .next .refl
  apply c.orbit (fun x => x) (back:=q) _ hu hv
  intro d h
  cases q
  · exact edge d h
  · have p := edge (rev d) (by simpa [Rotation.outer] using h)
    simpa [head] using p

end Rim

theorem Sides.boundary_connected (s : G.Sides ds) (c : G.Cycle ds) (q : Bool)
    (hu : u ∈ ds.map G.tail) (hv : v ∈ ds.map G.tail) :
    Inside (s.restrict q) (s.region q) u v := by
  obtain ⟨r⟩ := c.rim q
  suffices ∀ w, Orbit r.move u w → w ∈ ds.map G.tail ∧
      Inside (s.restrict q) (s.region q) u w from (this _ (r.walk c hu hv)).2
  intro w p
  induction p with
  | refl => exact ⟨hu,.stay (.inl hu)⟩
  | @next w _ ih =>
    have m : r.move w ∈ ds.map G.tail := ((r.outer w ih.1).nodes c).2
    have h : G.H w (r.move w) := ⟨r.out w,r.start w ih.1,rfl⟩
    exact ⟨m,ih.2.trans (.edge ⟨h,.inl ih.1,.inl m⟩ (.inl ih.1) (.inl m))⟩

theorem Sides.closed_connected (s : G.Sides ds) (c : G.Cycle ds) (q : Bool) :
    Connected (s.restrict q) (s.region q) := by
  intro x y hx hy
  obtain ⟨a,ma,pa⟩ := s.reaches q c x hx
  obtain ⟨b,mb,pb⟩ := s.reaches q c y hy
  exact (pa.trans (s.boundary_connected c q ma mb)).trans pb.rev

theorem Sides.edge_formula (s : G.Sides ds) (t : G.Triangulated) (c : G.Cycle ds)
    (free : G.Chordless ds) (ex : s.Exact) (q : Bool) :
    (s.vertices q).length + (s.faces q).length = (s.edgeIds q).length + 1 ∧
    (s.edgeIds q).length + ds.length + 3 = 3 * (s.vertices q).length := by
  obtain ⟨p⟩ := s.pieces t c free ex q
  have sphere := p.tri.sphere
  have bound := p.tri.size_exact
  have h := c.length
  simp only [Spherical,Cap.face_length,Cap.edge_length] at sphere bound
  have sz : ds.length ≤ (s.vertices q).length := by simp [vertices]
  omega

namespace Sides.Piece

/-- If both sides use a cap, a matching equality pattern on the ring
suffices to color the original graph. The apex labels are discarded. -/
theorem glue (a : s.Piece true) (b : s.Piece false)
    {ca cb} (left : Coloring a.graph.H ca) (right : Coloring b.graph.H cb)
    (pattern : ∀ i ∈ ds.map G.tail, ∀ j ∈ ds.map G.tail,
      cb (b.old i) = cb (b.old j) ↔ ca (a.old i) = ca (a.old j)) :
    ∃ full, Coloring G.H full ∧ (∀ v, s.region false v → full v = cb (b.old v)) ∧
      ∃ f, Permutes f ∧ ∀ v, s.region true v → full v = f (ca (a.old v)) :=
  s.glue (a.coloring left).1 (b.coloring right).1 pattern

end Sides.Piece

namespace Border
variable (s : G.Sides ds) (r : Rim G ds q)
def step (s : G.Sides ds) (r : Rim G ds q) (a : Dart e) :=
  if s.faceColor (G.face a) = q then G.step a else r.out (G.head a)
def face (s : G.Sides ds) (q : Bool) (a : Dart e) :=
  if s.faceColor (G.face a) = q then some (G.face a) else none

theorem step_in (p : s.on q a) : step s r a = G.step a := ite_eq_left p
theorem step_out (p : ¬s.on q a) : step s r a = r.out (G.head a) := ite_eq_right p
theorem face_in (p : s.on q a) : face s q a = some (G.face a) := ite_eq_left p
theorem face_out (p : ¬s.on q a) : face s q a = none := ite_eq_right p

variable {s}
theorem exposed (ex : s.Exact) (ha : outer ds q a) (hb : outer ds q b)
    (join : G.head a = G.tail b) : step s r a = b := by
  rw [step_out s r ((s.outer_iff ex).mp ha).2,join,r.first _ hb]

private theorem tri_aux (ex : s.Exact) (len : ds.length = 3) (cy : G.Cycle ds)
    (out : outer ds q a) : step s r (step s r (step s r a)) = a := by
  have go {b c d} (hb : outer ds q b) (hc : outer ds q c) (hd : outer ds q d)
      (bc : G.head b = G.tail c) (cd : G.head c = G.tail d) (db : G.head d = G.tail b)
      (m : a=b ∨ a=c ∨ a=d) : step s r (step s r (step s r a)) = a := by
    have p := exposed r ex hb hc bc
    have t := exposed r ex hc hd cd
    have u := exposed r ex hd hb db
    rcases m with rfl|rfl|rfl
    · rw [p,t,u]
    · rw [t,u,p]
    · rw [u,p,t]
  obtain _|⟨b,_|⟨c,_|⟨d,_|⟨_,_⟩⟩⟩⟩ := ds <;> simp at len
  obtain ⟨x,w⟩ := cy.closed
  simp only [Walk] at w
  have bc : G.head b = G.tail c := w.2.1.symm
  have cd : G.head c = G.tail d := w.2.2.1.symm
  have db : G.head d = G.tail b := w.2.2.2.trans w.1.symm
  cases q with
  | false =>
    exact go (b:=b) (c:=c) (d:=d) (by simp [outer]) (by simp [outer])
      (by simp [outer]) bc cd db (by simpa [outer] using out)
  | true =>
    refine go (b:=rev b) (c:=rev d) (d:=rev c) (by simp [outer]) (by simp [outer])
      (by simp [outer]) ?_ ?_ ?_ ?_
    · simpa [head] using db.symm
    · simpa [head] using cd.symm
    · simpa [head] using bc.symm
    · simp [outer] at out
      rcases out with rfl|rfl|rfl <;> simp

theorem triangle (ex : s.Exact) (len : ds.length = 3) (cy : G.Cycle ds) (t : G.Triangulated)
    (a : Dart e) (m : a.1 ∈ s.edgeIds q) : step s r (step s r (step s r a)) = a := by
  by_cases h : s.on q a
  · rw [step_in s r h,step_in s r (Cap.next_in s h),
        step_in s r (Cap.next_in s (Cap.next_in s h)),t.tri]
  exact tri_aux r ex len cy ((s.outer_iff ex).mpr ⟨m,h⟩)

end Border
end DFlat.Plane.Rotation
