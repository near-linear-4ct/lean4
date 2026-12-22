import DFlat.Plane.CutSideDarts

namespace DFlat.Plane.Rotation.Cap
open Cut
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
    {q : Bool} {x y : Fin (n+1)} {a b : Dart e}
    {s : G.Sides ds} (r : Rim G ds q)
    (c : G.Cycle ds) (ex : s.Exact)

include c ex

theorem valid (d : D G) (m : d.1 ∈ edges s q) : (step s r d).1 ∈ edges s q := by
  rcases casesD G d with ⟨i,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩
  · by_cases b : s.on q i
    · rw [step_in s r b,old_mem,s.mem_id]
      exact .inl (next_in s b)
    · rw [step_out s r b,up_mem]
      exact (((s.outer_iff ex).mpr ⟨(old_mem s).mp m,b⟩).nodes c).2
  · rw [step_up,down_mem]
    exact (r.reverse v ((up_mem s).mp m)).1
  · rw [step_down,old_mem]
    exact ((s.outer_iff ex).mp (r.outer v ((down_mem s).mp m))).1

omit c ex in
theorem follows (s : G.Sides ds) (d : D G) (m : d.1 ∈ edges s q) :
    tail G (step s r d) = tail G (flip d) := by
  rcases casesD G d with ⟨i,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩
  · by_cases b : s.on q i
    · rw [step_in s r b,tail_old,G.follows];rfl
    · rw [step_out s r b];rfl
  · rfl
  · rw [step_down,tail_old,r.start v ((down_mem s).mp m)];rfl

theorem label (d : D G) (m : d.1 ∈ edges s q) : face s r d ∈ faces s q := by
  rcases casesD G d with ⟨i,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩
  · by_cases b : s.on q i
    · rw [face_in s r b]
      exact List.mem_append_left _ (List.mem_map_of_mem ((s.mem_faces).mpr b))
    · rw [face_out s r b]
      have a := (s.outer_iff ex).mpr ⟨(old_mem s).mp m,b⟩
      exact List.mem_append_right _ (List.mem_map_of_mem (a.nodes c).1)
  · exact List.mem_append_right _ (List.mem_map_of_mem (r.reverse v ((up_mem s).mp m)).1)
  · exact List.mem_append_right _ (List.mem_map_of_mem ((down_mem s).mp m))

omit c ex in
theorem covers (s : G.Sides ds) (f : Label G) (m : f ∈ faces s q) :
    ∃ d, d.1 ∈ edges s q ∧ face s r d = f := by
  rcases List.mem_append.mp m with h|h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    obtain ⟨d,rfl⟩ := G.hasFace j
    have b : s.on q d := s.mem_faces.mp hj
    exact ⟨old G d,(old_mem s).mpr (s.mem_id.mpr (.inl b)),face_in s r b⟩
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact ⟨down G j,(down_mem s).mpr hj,rfl⟩

omit c in
theorem stays (d : D G) (m : d.1 ∈ edges s q) :
    face s r (step s r d) = face s r d := by
  rcases casesD G d with ⟨i,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩
  · by_cases b : s.on q i
    · rw [step_in s r b,face_in s r (next_in s b),face_in s r b,G.stays]
    · have a := (s.outer_iff ex).mpr ⟨(old_mem s).mp m,b⟩
      rw [step_out s r b,face_out s r b,face_up,r.back i a]
  · rfl
  · have l := (down_mem s).mp m
    rw [step_down,face_out s r ((s.outer_iff ex).mp (r.outer v l)).2,r.start v l]
    rfl

omit c in
theorem triangle (t : G.Triangulated) (d : D G) (m : d.1 ∈ edges s q) :
    step s r (step s r (step s r d)) = d := by
  rcases casesD G d with ⟨i,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩
  · by_cases b : s.on q i
    · rw [step_in s r b,step_in s r (next_in s b),step_in s r (next_in s (next_in s b)),t.tri]
    · have a := (s.outer_iff ex).mpr ⟨(old_mem s).mp m,b⟩
      rw [step_out s r b,step_up,r.back i a,step_down,r.first i a]
  · have ⟨l,p⟩ := r.reverse v ((up_mem s).mp m)
    rw [step_up,step_down,step_out s r ((s.outer_iff ex).mp (r.outer _ l)).2,p]
  · have l := (down_mem s).mp m
    have o := r.outer v l
    rw [step_down,step_out s r ((s.outer_iff ex).mp o).2,step_up,r.back _ o,r.start v l]

omit c in
private theorem spoke_orbit (d : D G) (m : d.1 ∈ edges s q) (z : Fin (n+1))
    (h : face s r d = .inr z) :
    Orbit (step s r) d (down G z) ∧ Orbit (step s r) (down G z) d := by
  rcases casesD G d with ⟨i,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩
  · by_cases b : s.on q i
    · rw [face_in s r b] at h
      contradiction
    · have a := (s.outer_iff ex).mpr ⟨(old_mem s).mp m,b⟩
      rw [face_out s r b] at h
      rw [← Sum.inr.inj h]
      constructor
      · have path := Orbit.next (Orbit.next (Orbit.refl (p:=step s r) (a:=old G i)))
        rwa [step_out s r b,step_up,r.back _ a] at path
      · have path := Orbit.next (Orbit.refl (p:=step s r) (a:=down G (G.tail i)))
        rwa [step_down,r.first _ a] at path
  · have ⟨l,p⟩ := r.reverse v ((up_mem s).mp m)
    rw [face_up] at h
    rw [← Sum.inr.inj h]
    refine ⟨.next .refl,?_⟩
    have path := Orbit.next (Orbit.next (Orbit.refl (p:=step s r) (a:=down G (r.prev v))))
    rwa [step_down,step_out s r ((s.outer_iff ex).mp (r.outer _ l)).2,p] at path
  · rw [face_down] at h
    rw [← Sum.inr.inj h]
    exact ⟨.refl,.refl⟩

omit c in
theorem along (u v : D G) (a : u.1 ∈ edges s q) (b : v.1 ∈ edges s q)
    (same : face s r u = face s r v) : Orbit (step s r) u v := by
  cases eq : face s r u with
  | inr z =>
    exact (spoke_orbit r ex u a z eq).1.follow (spoke_orbit r ex v b z (same.symm.trans eq)).2
  | inl z =>
    have lift (x : D G) (p : face s r x = .inl z) : ∃ d, x = old G d ∧ s.on q d ∧ G.face d = z := by
      rcases casesD G x with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
      · by_cases h : s.on q i
        · rw [face_in s r h] at p
          exact ⟨i,rfl,h,Sum.inl.inj p⟩
        · rw [face_out s r h] at p
          contradiction
      · rw [face_up] at p
        contradiction
      · rw [face_down] at p
        contradiction
    obtain ⟨i,rfl,hi,ei⟩ := lift u eq
    obtain ⟨j,rfl,_,ej⟩ := lift v (same.symm.trans eq)
    suffices ∀ d, Orbit G.step i d → s.on q d ∧ Orbit (step s r) (old G i) (old G d) from
      (this j (G.faceCycle _ _ (ei.trans ej.symm))).2
    intro d p
    induction p with
    | refl => exact ⟨hi,.refl⟩
    | next _ ih =>
      exact ⟨next_in s ih.1,by rw [← step_in s r ih.1];exact .next ih.2⟩

end DFlat.Plane.Rotation.Cap
