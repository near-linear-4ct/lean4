import DFlat.Plane.CutSideCap

/-! The closed pieces really are the two components after deletion
of a chordless obstruction. Connectedness of each open side follows
from connectedness of the corresponding family of faces. -/
namespace DFlat.Plane.Rotation
open Outside
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
    {s : G.Sides ds} {u v : Fin (n+1)} {q : Bool}

private theorem has_dart (t : G.Triangulated) (u : Fin (n+1)) :
    ∃ d, G.tail d = u := by
  have h : 3 ≤ (t.graph.nb u).length := t.localTriangles.minDeg u
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil (l:=t.graph.nb u) (by intro p; simp [p] at h)
  obtain ⟨d,du,_⟩ := (t.adjacency u v).mp hv
  exact ⟨_,du⟩

theorem side_triangle (t : G.Triangulated) {a b : Dart e} (same : G.face a = G.face b) :
    G.tail a = G.tail b ∨ G.H (G.tail a) (G.tail b) := by
  have orbit : ∀ p, Orbit G.step a p → p = a ∨ p = G.step a ∨ p = G.step (G.step a) := by
    intro p h
    induction h with
    | refl => exact .inl rfl
    | next _ ih =>
      rcases ih with rfl|rfl|rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · exact .inl (t.tri _)
  rcases orbit _ (G.faceCycle a b same) with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr ⟨a,rfl,(G.follows a).symm⟩
  · exact .inr (reverse_adj ⟨_,rfl,(G.follows _).symm.trans (congrArg G.tail (t.tri _))⟩)

/-- With a chord, the open region can have several components. Here a
shared edge between two faces on one side has at least one endpoint
off the ring. Thus a component touching one face touches the other. -/
theorem Sides.open_connected (t : G.Triangulated) (cy : G.Cycle ds)
    (free : G.Chordless ds) (ex : s.Exact) (q : Bool) :
    Connected G.H (· ∈ s.inside q) := by
  classical
  intro u v hu hv
  let P := fun z => z ∈ s.inside q
  let touches (i : Fin (f+1)) := ∃ d, G.face d = i ∧ P (G.tail d) ∧ Inside G.H P u (G.tail d)
  have carry {i} {d : Dart e} (hit : touches i) (face : G.face d = i) (a : P (G.tail d)) :
      Inside G.H P u (G.tail d) := by
    obtain ⟨b,hb,bb,path⟩ := hit
    rcases side_triangle t (hb.trans face.symm) with e|e
    · rwa [← e]
    exact path.trans (.edge e bb a)
  have move (d) (lo : s.faceColor (G.face d) ≠ !q) (hi : s.faceColor (G.face (rev d)) ≠ !q)
      (h : touches (G.face d)) : touches (G.face (rev d)) := by
    have main : s.on q d := (show ∀ a b : Bool, a ≠ !b → a = b by decide) _ _ lo
    have other : s.on q (rev d) := (show ∀ a b : Bool, a ≠ !b → a = b by decide) _ _ hi
    by_cases off : G.off ds (G.tail d)
    · have inside : P (G.tail d) := s.mem_inside.mpr ⟨off,(s.at_tail d off).trans main⟩
      have e : G.tail (G.step (rev d)) = G.tail d := by simp [G.follows]
      exact ⟨G.step (rev d),G.stays _,e.symm ▸ inside,by rw [e];exact carry h rfl inside⟩
    have pass : G.off ds (G.head d) := by
      intro m
      have cross := (ex d).mpr (free d (Classical.byContradiction off) m)
      exact cross (Eq.trans main (Eq.symm other))
    have inside : P (G.head d) := s.mem_inside.mpr ⟨pass,(s.at_tail _ pass).trans other⟩
    have ht : G.tail (G.step d) = G.head d := G.follows _
    refine ⟨rev d,rfl,inside,?_⟩
    change Inside G.H P u (G.head d)
    exact ht ▸ carry h (G.stays d) (ht.symm ▸ inside)
  have eligible (d) (mem : P (G.tail d)) : s.faceColor (G.face d) ≠ !q := by
    have ⟨off,side⟩ := s.mem_inside.mp mem
    rw [← s.at_tail d off,side]
    cases q <;> decide
  obtain ⟨a,rfl⟩ := has_dart t u
  obtain ⟨b,rfl⟩ := has_dart t v
  have eq := Sides.constant ex cy (!q) (fun i => decide (touches i))
    (fun d l r => decide_eq_decide.mpr ⟨move d l r,
      by simpa only [rev_rev] using move (rev d) r (by simpa only [rev_rev] using l)⟩)
    (eligible a hu) (eligible b hv)
  have hit : touches (G.face a) := ⟨a,rfl,hu,.stay hu⟩
  exact carry (i:=G.face b) (of_decide_eq_true (eq.symm.trans (decide_eq_true hit))) rfl hv

theorem Sides.two_components (t : G.Triangulated) (cy : G.Cycle ds)
    (free : G.Chordless ds) (ex : s.Exact) (hu : G.off ds u) (hv : G.off ds v) :
    Inside G.H (G.off ds) u v ↔ s.side u = s.side v := by
  refine ⟨s.path,?_⟩
  intro eq
  have p := Sides.open_connected t cy free ex (s.side u) u v
    (s.mem_inside.mpr ⟨hu,rfl⟩) (s.mem_inside.mpr ⟨hv,eq.symm⟩)
  clear eq hu hv
  generalize s.side u = q at p
  induction p with
  | stay h => exact .stay (s.mem_inside.mp h).1
  | edge e a b => exact .edge e (s.mem_inside.mp a).1 (s.mem_inside.mp b).1
  | rev _ ih => exact ih.rev
  | trans _ _ a b => exact a.trans b

end DFlat.Plane.Rotation
