import DFlat.Plane.BoardMap

/-! Rotating at an old vertex replaces every original corner by a
short sequence of corners of a single tile. Every new dart belongs
to one of these sequences or to a new center's own rotation. -/
namespace DFlat.Plane.Tile.Board
variable {n e f : Nat} {G : Rotation n e f} (B : Board G)
  {j : J f} {i l : Nat} {x y : A e f} {v : Fin (n+1)}
noncomputable section

def spin (x : A e f) := B.next (Cut.flip x)

theorem step_turn (hi : i < span (B.kind j)) :
    Orbit B.spin (B.atD j i) (B.atD j (turn (B.kind j) i)) ∧
    turn (B.kind j) i < span (B.kind j) := by
  unfold turn
  split
  · exact ⟨.refl,hi⟩
  next non =>
    have h := Nat.le_of_not_gt non
    have valid := ((edge _ _ hi).2.2.2.2.2.2.2 h).1
    refine ⟨?_,(edge _ _ valid).1⟩
    have eq : B.spin (B.atD j i) = B.atD j (step (B.kind j) (flip (B.kind j) i)) :=
      by rw [spin,B.flip_at h,B.next_at valid]
    rw [← eq]
    exact .next .refl

theorem spins (hi : i < span (B.kind j)) (hit : reachable (B.kind j) i l) :
    Orbit B.spin (B.atD j i) (B.atD j l) := by
  obtain ⟨p,h⟩ := B.step_turn hi
  obtain ⟨q,k⟩ := B.step_turn h
  obtain ⟨r,g⟩ := B.step_turn k
  rcases hit with rfl|rfl|rfl|rfl|rfl
  · exact .refl
  · exact p
  · exact p.follow q
  · exact (p.follow q).follow r
  · exact ((p.follow q).follow r).follow (B.step_turn g).1

theorem transit (a : Dart e) :
    Orbit B.spin (old (rev a)) (old (G.step a)) := by
  have h := (B.position a).1
  have first : B.pos a < span (B.kind (G.face a)) := by unfold span;omega
  have ok := around _ _ h
  have same : B.atD (G.face a) (successor (B.kind (G.face a)) (B.pos a)) = old (G.step a) := by
    rw [atD,ite_eq_left ok.2.2.2,← (B.poly _).next _ h,(B.position a).2]
  have p : Orbit B.spin (old (rev a)) (B.next (old a)) := by
    have eq : B.spin (old (rev a)) = B.next (old a) := by rw [spin,old_flip,rev_rev]
    rw [← eq];exact .next .refl
  apply p.follow
  rw [←same,←B.old_at a,B.next_at first]
  exact B.spins (edge _ _ first).1 ok.1

theorem original {a b : Dart e} (eq : G.tail a = G.tail b) :
    Orbit B.spin (old a) (old b) := by
  have travel (u) (p : Orbit (fun d => G.step (rev d)) a u) :
      Orbit B.spin (old a) (old u) := by
    induction p with
    | refl => exact .refl
    | @next d _ ih =>
      have hop := B.transit (rev d)
      rw [rev_rev] at hop
      exact ih.follow hop
  exact travel b (G.rotation _ _ eq)

theorem at_original (h : B.valid x.1) (eq : B.tail x = .inl v) :
    ∃ a b : Dart e, G.tail a = v ∧ G.tail b = v ∧
      Orbit B.spin (old a) x ∧ Orbit B.spin x (old b) := by
  obtain ⟨hi,hx⟩ := B.slot x h
  generalize B.locate x = p at hi hx
  obtain ⟨j,i⟩ := p
  change i < span (B.kind j) at hi
  change B.atD j i = x at hx
  subst x
  by_cases rimEdge : i < rim (B.kind j)
  · rw [atD,ite_eq_left rimEdge] at eq ⊢
    rw [tail_old] at eq
    exact ⟨_,_,Sum.inl.inj eq,Sum.inl.inj eq,.refl,.refl⟩
  rw [B.tail_at hi] at eq
  let z := fromV (B.kind j) i
  have index : z < rim (B.kind j) := by
    rcases (edge _ _ hi).2.2.2.2.2.1 with h|⟨k,_⟩
    · exact h
    rw [k,vertex,ite_eq_left rfl] at eq
    contradiction
  change B.vertex j z = Sum.inl v at eq
  rw [B.rim_vertex index] at eq
  have pos := Sum.inl.inj eq
  have priorOk := (around _ _ index).2.1
  have priorValid : prior (B.kind j) z < span (B.kind j) := by unfold span;omega
  obtain ⟨before,after⟩ := ((edge _ _ hi).2.2.2.2.2.2.2 (Nat.le_of_not_gt rimEdge)).2 index
  let p := (B.poly j).dart (prior (B.kind j) z)
  have prev : G.step p = (B.poly j).dart z := by
    unfold p;rw [(B.poly j).next _ priorOk,(around _ _ index).2.2.1]
  refine ⟨rev p,(B.poly j).dart z,by rw [←G.follows,prev];exact pos,pos,?_,?_⟩
  · have one : Orbit B.spin (old (rev p)) (B.next (old p)) := by
      have ne : B.spin (old (rev p)) = B.next (old p) := by rw [spin,old_flip,rev_rev]
      rw [←ne];exact .next .refl
    have src : old p = B.atD j (prior (B.kind j) z) := by rw [atD,ite_eq_left priorOk]
    apply one.follow
    rw [src,B.next_at priorValid]
    exact B.spins (edge _ _ priorValid).1 before
  · have dst : old ((B.poly j).dart z) = B.atD j z := by rw [atD,ite_eq_left index]
    rw [dst];exact B.spins hi after

theorem at_center (h : B.valid x.1) (eq : B.tail x = .inr j) :
    ∃ i, i < span (B.kind j) ∧ B.atD j i = x ∧ fromV (B.kind j) i = 5 := by
  obtain ⟨hi,hx⟩ := B.slot x h
  unfold tail at eq
  dsimp only at eq
  unfold vertex at eq
  split at eq
  next k =>
    have p := Sum.inr.inj eq
    subst j
    exact ⟨_,hi,hx,k⟩
  contradiction

theorem rotation (h : B.valid x.1) (g : B.valid y.1) (same : B.tail x = B.tail y) :
    Orbit B.spin x y := by
  cases eq : B.tail y with
  | inl v =>
    obtain ⟨_,b,_,be,_,left⟩ := B.at_original h (same.trans eq)
    obtain ⟨a,_,ae,_,right,_⟩ := B.at_original g eq
    exact (left.follow (B.original (be.trans ae.symm))).follow right
  | inr j =>
    obtain ⟨i,hi,rfl,u⟩ := B.at_center h (same.trans eq)
    obtain ⟨l,hl,rfl,v⟩ := B.at_center g eq
    exact B.spins hi ((pair _ _ _ hi hl).2.2 u v)

#print axioms rotation
end
end DFlat.Plane.Tile.Board
