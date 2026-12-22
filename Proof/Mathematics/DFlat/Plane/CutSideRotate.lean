import DFlat.Plane.CutSideFaces

namespace DFlat.Plane.Rotation.Cap
open Cut
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
    {q : Bool} {x y : Fin (n+1)} {a b : Dart e}
    {s : G.Sides ds} (r : Rim G ds q)
    (c : G.Cycle ds) (ex : s.Exact)

abbrev turn (s : G.Sides ds) (r : Rim G ds q) (d : D G) := step s r (flip d)

/-- An omitted dart at a boundary vertex becomes the new spoke. -/
def project (s : G.Sides ds) (q : Bool) (d : Dart e) :=
  if d.1 ∈ s.edgeIds q then old G d else up G (G.tail d)

include ex in
private theorem project_step (d : Dart e) :
    Orbit (turn s r) (project s q d) (project s q (G.step (rev d))) := by
  let a := G.step (rev d)
  have eq : G.tail a = G.tail d := by simp [a,G.follows]
  by_cases h : s.on q (rev d)
  · have m : d.1 ∈ s.edgeIds q := s.mem_id.mpr (.inr h)
    have b := next_in s h
    rw [project,ite_eq_left m,project,ite_eq_left (s.mem_id.mpr (.inl b))]
    have p : turn s r (old G d) = old G a := step_in s r h
    exact p ▸ (show Orbit (turn s r) (old G d) (turn s r (old G d)) from .next .refl)
  have path : Orbit (turn s r) (project s q d) (up G (G.tail d)) := by
    by_cases m : d.1 ∈ s.edgeIds q
    · rw [project,ite_eq_left m]
      have e : turn s r (old G d) = up G (G.tail d) := by
        change step s r (old G (rev d)) = _
        rw [step_out s r h,head,rev_rev]
      rw [← e]
      exact .next .refl
    rw [project,ite_eq_right m]
    exact .refl
  change Orbit _ _ (project s q a)
  by_cases m : a.1 ∈ s.edgeIds q
  · have p : outer ds q a := (s.outer_iff ex).mpr
      ⟨m,by simpa only [a,Sides.on,G.stays] using h⟩
    have e : turn s r (up G (G.tail d)) = old G a := by
      rw [← eq,turn,flip_up,step_down,r.first _ p]
    rw [show project s q a = old G a from ite_eq_left m,← e]
    exact .next path
  · rw [show project s q a = up G (G.tail a) from ite_eq_right m,eq]
    exact path

include ex in
theorem old_turns (ha : a.1 ∈ s.edgeIds q) (hb : b.1 ∈ s.edgeIds q)
    (eq : G.tail a = G.tail b) : Orbit (turn s r) (old G a) (old G b) := by
  suffices Orbit (turn s r) (project s q a) (project s q b) by
    simpa only [project,ite_eq_left ha,ite_eq_left hb] using this
  have trans : ∀ d, Orbit (fun u => G.step (rev u)) a d →
      Orbit (turn s r) (project s q a) (project s q d) := by
    intro d path
    induction path with
    | refl => exact .refl
    | @next d _ ih => exact ih.follow (project_step r ex d)
  exact trans _ (G.rotation a b eq)

theorem down_turns (s : G.Sides ds) (c : G.Cycle ds) (a : x ∈ ds.map G.tail) (b : y ∈ ds.map G.tail) :
    Orbit (turn s r) (down G x) (down G y) := by
  have p (d) (m : outer ds q d) : Orbit (turn s r) (down G (G.head d)) (down G (G.tail d)) := by
    have eq : turn s r (down G (G.head d)) = down G (G.tail d) := by
      rw [turn,flip_down,step_up,r.back _ m]
    rw [← eq]
    exact .next .refl
  apply c.orbit (down G) (back:= !q) _ a b
  intro d m
  cases q
  · exact p d m
  · have h := p (rev d) (by simpa [outer] using m)
    simpa [head] using h

include c ex in
theorem around (i j : D G) (hi : i.1 ∈ edges s q) (hj : j.1 ∈ edges s q)
    (eq : tail G i = tail G j) : Orbit (turn s r) i j := by
  have e1 (j) : Sum.inl j ∈ edges s q ↔ j ∈ s.edgeIds q := by simp [edges]
  have e2 (j) : Sum.inr j ∈ edges s q ↔ j ∈ ds.map G.tail := by simp [edges]
  rcases casesD G i with ⟨a,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩ <;>
    rcases casesD G j with ⟨b,rfl⟩|⟨y,rfl⟩|⟨y,rfl⟩ <;>
      simp only [tail_old,tail_up,tail_down,Option.some.injEq] at eq <;> simp only [e1,e2] at hi hj
  · exact old_turns r ex hi hj eq
  · have ⟨k,h⟩ := r.reverse y hj
    have o := r.outer _ k
    have l : (rev (r.out (r.prev y))).1 ∈ s.edgeIds q := ((s.outer_iff ex).mp o).1
    have p := old_turns r ex hi l (eq.trans h.symm)
    have z := Orbit.next p
    unfold turn at z
    rwa [flip_old,rev_rev,step_out s r ((s.outer_iff ex).mp o).2,h] at z
  · contradiction
  · have o := r.outer x hi
    have p := old_turns r ex ((s.outer_iff ex).mp o).1 hj ((r.start _ hi).trans eq)
    exact Orbit.follow (show Orbit (turn s r) (up G x) (old G (r.out x)) from .next .refl) p
  · rw [eq]
    exact .refl
  · contradiction
  · contradiction
  · contradiction
  · exact down_turns r s c hi hj

def chart (t : G.Triangulated) (cy : G.Cycle ds) (free : G.Chordless ds)
    (ex : s.Exact) (r : Rim G ds q) :
    Chart (s.capVertices q) (edges s q) (faces s q) (s.cap q) where
  tail := tail G
  face := face s r
  step := step s r
  node := fun d h => (s.cap_adj q ((adjacency s free q _ _).mpr ⟨d,h,rfl,rfl⟩)).1
  label := label r cy ex
  valid := valid r cy ex
  follows := follows r s
  stays := stays r ex
  triangle := triangle r ex t
  around := around r cy ex
  along := along r ex
  covers := covers r s
  adj := adjacency s free q
  conn := s.cap_connected q cy
  loopless := fun d _ => loopless t d
  unique := fun a b _ _ => unique t a b

end DFlat.Plane.Rotation.Cap
