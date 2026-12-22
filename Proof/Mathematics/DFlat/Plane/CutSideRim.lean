import DFlat.Plane.CutSideAtlas

namespace DFlat.Plane.Rotation
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
  {u v : Fin (n+1)} {a b : Dart e}

private theorem around_walk {α : Type} {F : α → α} {P : Fin (n+1) → α}
    {back : Bool} {xs : List (Dart e)} (walk : G.Walk u xs v)
    (each : ∀ d ∈ xs, if back then Orbit F (P (G.head d)) (P (G.tail d))
      else Orbit F (P (G.tail d)) (P (G.head d))) :
    if back then Orbit F (P v) (P u) else Orbit F (P u) (P v) := by
  induction xs generalizing u with
  | nil =>
    change u = v at walk
    subst u
    split <;> exact .refl
  | cons x xs ih =>
    rw [Walk] at walk
    have h := ih walk.2 (fun d m => each d (.tail _ m))
    have t := each x (.head _)
    rw [walk.1] at t
    cases back
    · exact Orbit.follow t h
    · exact Orbit.follow h t

/-- A cyclic walk visits all its vertices from any base point, in
either direction. -/
theorem Cycle.orbit {α : Type} {F : α → α} (c : G.Cycle ds) (P : Fin (n+1) → α)
    {back : Bool}
    (each : ∀ d ∈ ds, if back then Orbit F (P (G.head d)) (P (G.tail d))
      else Orbit F (P (G.tail d)) (P (G.head d)))
    (hu : u ∈ ds.map G.tail) (hv : v ∈ ds.map G.tail) : Orbit F (P u) (P v) := by
  obtain ⟨x,w⟩ := c.closed
  have reach (y) (m : y ∈ ds.map G.tail) : Orbit F (P x) (P y) ∧ Orbit F (P y) (P x) := by
    obtain ⟨d,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,r,rfl⟩ := List.append_of_mem h
    obtain ⟨z,wl,wr⟩ := walk_concat.mp w
    have i := around_walk wl (back:=back) (P:=P) (F:=F)
      (fun t mt => each t (List.mem_append_left _ mt))
    have j := around_walk wr (back:=back) (P:=P) (F:=F)
      (fun t mt => each t (List.mem_append_right _ mt))
    have eq : G.tail d = z := wr.1
    rw [eq]
    cases back
    · exact ⟨i,j⟩
    · exact ⟨j,i⟩
  exact (reach u hu).2.follow (reach v hv).1

/-- The dart along the cut whose original face is being removed. -/
def outer (ds : List (Dart e)) (q : Bool) (d : Dart e) := if q then rev d ∈ ds else d ∈ ds

variable {q : Bool}

theorem outer.nodes (h : outer ds q a) (c : G.Cycle ds) :
    G.tail a ∈ ds.map G.tail ∧ G.head a ∈ ds.map G.tail := by
  cases q with
  | false => exact ⟨List.mem_map_of_mem h,c.head_on h⟩
  | true =>
    have m : rev a ∈ ds := h
    exact ⟨by simpa [head] using c.head_on m,List.mem_map_of_mem m⟩

theorem Sides.outer_iff (s : G.Sides ds) (ex : s.Exact) :
    outer ds q a ↔ a.1 ∈ s.edgeIds q ∧ ¬s.on q a := by
  rw [s.mem_id]
  constructor
  · intro h
    cases q with
    | false =>
      have m : a ∈ ds := h
      exact ⟨.inr (s.against a m),by simp [on,s.along a m]⟩
    | true =>
      have m : rev a ∈ ds := h
      have p := s.against _ m
      rw [rev_rev] at p
      exact ⟨.inr (s.along _ m),by simp [on,p]⟩
  · rintro ⟨u,v⟩
    have p := u.resolve_left v
    rcases (ex a).mp (fun e => v (e.trans p)) with h|h
    · cases q
      · exact h
      · exact False.elim (v (s.along _ h))
    · cases q
      · exact False.elim (by simp [on,s.along _ h] at p)
      · exact h

structure Rim (G : Rotation n e f) (ds : List (Dart e)) (q : Bool) where
  out : Fin (n+1) → Dart e
  prev : Fin (n+1) → Fin (n+1)
  start : ∀ x ∈ ds.map G.tail, G.tail (out x) = x
  outer : ∀ x ∈ ds.map G.tail, Rotation.outer ds q (out x)
  first : ∀ a, Rotation.outer ds q a → out (G.tail a) = a
  back : ∀ a, Rotation.outer ds q a → prev (G.head a) = G.tail a
  reverse : ∀ x ∈ ds.map G.tail, prev x ∈ ds.map G.tail ∧ G.head (out (prev x)) = x

theorem Cycle.rim (c : G.Cycle ds) (q : Bool) : Nonempty (Rim G ds q) := by
  classical
  have tails (x) (m : x ∈ ds.map G.tail) : ∃ d, outer ds q d ∧ G.tail d = x := by
    cases q with
    | false =>
      obtain ⟨d,p,rfl⟩ := List.mem_map.mp m
      exact ⟨d,p,rfl⟩
    | true =>
      obtain ⟨d,p,rfl⟩ := List.mem_map.mp (c.head_perm.mem_iff.mpr m)
      exact ⟨rev d,by simpa [outer],rfl⟩
  have heads (x) (m : x ∈ ds.map G.tail) : ∃ d, outer ds q d ∧ G.head d = x := by
    cases q with
    | false =>
      obtain ⟨d,p,rfl⟩ := List.mem_map.mp (c.head_perm.mem_iff.mpr m)
      exact ⟨d,p,rfl⟩
    | true =>
      obtain ⟨d,p,rfl⟩ := List.mem_map.mp m
      exact ⟨rev d,by simpa [outer],by simp [head]⟩
  let make (x) := if h : x ∈ ds.map G.tail then (tails x h).choose else (G.hasFace 0).choose
  let incoming (x) := if h : x ∈ ds.map G.tail then (heads x h).choose else (G.hasFace 0).choose
  have p (x) (m : x ∈ ds.map G.tail) : outer ds q (make x) ∧ G.tail (make x) = x := by
    simpa only [make,dite_eq_left m] using (tails x m).choose_spec
  have h (x) (m : x ∈ ds.map G.tail) : outer ds q (incoming x) ∧ G.head (incoming x) = x := by
    simpa only [incoming,dite_eq_left m] using (heads x m).choose_spec
  have uniq (a b) (ha : outer ds q a) (hb : outer ds q b) (e : G.tail a = G.tail b) : a=b := by
    cases q
    · exact inj_map c.simple ha hb e
    · have t : rev a = rev b := inj_map (c.head_perm.nodup_iff.mpr c.simple) ha hb
        (by simpa [head] using e)
      simpa using congrArg rev t
  have last (a b) (ha : outer ds q a) (hb : outer ds q b) (e : G.head a = G.head b) : a=b := by
    cases q
    · exact inj_map (c.head_perm.nodup_iff.mpr c.simple) ha hb e
    · have t : rev a = rev b := inj_map c.simple ha hb e
      simpa using congrArg rev t
  have first (a) (ha : outer ds q a) : make (G.tail a) = a :=
    uniq _ _ (p _ (ha.nodes c).1).1 ha (p _ (ha.nodes c).1).2
  refine ⟨make,G.tail ∘ incoming,fun x m => (p x m).2,fun x m => (p x m).1,first,?_,?_⟩
  · intro a ha
    have b := h _ (ha.nodes c).2
    exact congrArg G.tail (last _ a b.1 ha b.2)
  · intro x m
    obtain ⟨a,b⟩ := h x m
    exact ⟨(a.nodes c).1,(congrArg G.head (first _ a)).trans b⟩

end DFlat.Plane.Rotation
