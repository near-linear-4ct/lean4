import DFlat.Plane.CutSideFanRim

namespace DFlat.Plane.Rotation.Border
open Cut Outside
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
    {s : G.Sides ds} {q : Bool} {a b : Dart e}

abbrev V (s : G.Sides ds) (q : Bool) := (s.vertices q).length - 1
abbrev E (s : G.Sides ds) (q : Bool) := (s.edgeIds q).length
abbrev L (s : G.Sides ds) (q : Bool) := (s.faces q).length

structure Names (s : G.Sides ds) (q : Bool) where
  v : Index (s.vertices q) (V s q + 1)
  w : Index (s.edgeIds q) (E s q)
  l : Index (faces s q) (L s q + 1)

theorem names (s : G.Sides ds) (c : G.Cycle ds) (q : Bool) : Nonempty (Names s q) := by
  have k := c.length
  have bound : 3 ≤ (s.vertices q).length := by
    simp only [Sides.vertices,List.length_append,List.length_map]
    omega
  have nd : (faces s q).Nodup := by
    rw [faces,List.nodup_cons]
    exact ⟨by simp,mapped _ (fun _ _ h => Option.some.inj h) (s.face_nodup _)⟩
  have pos : 0 < (s.edgeIds q).length := by
    obtain ⟨d,m⟩ := c.nonempty
    have ok : d.1 ∈ s.edgeIds q := by
      rw [s.mem_id]
      cases q
      · exact .inr (s.against _ m)
      · exact .inl (s.along _ m)
    exact List.length_pos_of_mem ok
  exact ⟨index (s.vertex_nodup c q) (by unfold V;omega) (Nat.zero_lt_succ _),
    index (s.edge_nodup q) rfl pos, index nd (by simp [faces,L]) (Nat.zero_lt_succ _)⟩

namespace Names
variable (z : Names s q) (r : Rim G ds q) (c : G.Cycle ds)
    (free : G.Chordless ds) (ex : s.Exact)

abbrev node (d : Dart (E s q)) := z.v.key (G.tail (Cut.arc z.w d))
abbrev tag (d : Dart (E s q)) := z.l.key (face s q (Cut.arc z.w d))
abbrev advance (r : Rim G ds q) (d : Dart (E s q)) :=
  code z.w (Border.step s r (Cut.arc z.w d))

theorem mark (d : Dart (E s q)) : z.l.read (z.tag d) = face s q (Cut.arc z.w d) := by
  apply z.l.read_key
  by_cases h : s.on q (Cut.arc z.w d)
  · rw [face_in s h]
    exact .tail _ (List.mem_map_of_mem (s.mem_faces.mpr h))
  rw [face_out s h]
  exact .head _

include free in
theorem read_node (d : Dart (E s q)) : z.v.read (z.node d) = G.tail (Cut.arc z.w d) :=
  z.v.read_key _ (s.mem_vertices.mpr
    ((s.edge_iff (d:=Cut.arc z.w d) free).mp (arc_valid _ _)).2.1)

include c ex in
theorem read_advance (d : Dart (E s q)) :
    Cut.arc z.w (z.advance r d) = Border.step s r (Cut.arc z.w d) :=
  arc_code _ _ (valid r c ex (arc_valid _ _))

include free in
theorem adjacent (x y) : Plane.adj z.node x y ↔ s.restrict q (z.v.read x) (z.v.read y) := by
  constructor
  · rintro ⟨d,rfl,rfl⟩
    rw [z.read_node free,z.read_node free,arc_rev]
    exact (s.edge_iff (d:=Cut.arc z.w d) free).mp (arc_valid _ _)
  · rintro ⟨⟨d,h1,h2⟩,u,v⟩
    have ok : d.1 ∈ s.edgeIds q := (s.edge_iff (d:=d) free).mpr
      ⟨⟨d,rfl,rfl⟩,by rw [h1];exact u,by rw [head,h2];exact v⟩
    refine ⟨code z.w d,?_,?_⟩ <;> apply z.v.inj
    · rw [z.read_node free,arc_code z.w d ok,h1]
    · rw [z.read_node free,arc_rev,arc_code z.w d ok]
      exact h2

private theorem transport {p : Dart e → Dart e} {h : Dart (E s q) → Dart (E s q)}
    (eq : ∀ a, Cut.arc z.w (h a) = p (Cut.arc z.w a)) {a b}
    (h₀ : Orbit p (Cut.arc z.w a) (Cut.arc z.w b)) : Orbit h a b := by
  suffices ∀ x, Orbit p (Cut.arc z.w a) x → ∃ y, Orbit h a y ∧ x = Cut.arc z.w y by
    obtain ⟨y,o,hy⟩ := this _ h₀
    exact arc_inj z.w hy ▸ o
  intro x t
  induction t with
  | refl => exact ⟨a,.refl,rfl⟩
  | next _ ih =>
    obtain ⟨y,o,rfl⟩ := ih
    exact ⟨_,.next o,(eq _).symm⟩

def bare (z : Names s q) (r : Rim G ds q) (c : G.Cycle ds)
    (free : G.Chordless ds) (ex : s.Exact) : Rotation (V s q) (E s q) (L s q) where
  tail := z.node
  face := z.tag
  step := z.advance r
  injective := by
    intro a b h
    have k := congrArg (Cut.arc z.w) h
    rw [z.read_advance r c ex,z.read_advance r c ex] at k
    exact arc_inj z.w (one_to_one r c ex (arc_valid _ _) (arc_valid _ _) k)
  surjective := by
    intro d
    obtain ⟨i,m,e⟩ := onto r c ex (arc_valid z.w d)
    refine ⟨code z.w i,arc_inj z.w ?_⟩
    rw [z.read_advance r c ex,arc_code z.w i m,e]
  follows := by
    intro d
    apply z.v.inj
    rw [z.read_node free,z.read_node free,z.read_advance r c ex,arc_rev]
    exact next_tail r c ex (arc_valid _ _)
  stays := by
    intro d
    apply z.l.inj
    rw [z.mark,z.mark,z.read_advance r c ex]
    by_cases m : s.on q (Cut.arc z.w d)
    · rw [step_in s r m,face_in s (Cap.next_in s m),face_in s m,G.stays]
    · have k := mt (on_next r c ex (arc_valid z.w d)).mp m
      rw [face_out s k,face_out s m]
  rotation := by
    intro a b h
    have k := congrArg z.v.read h
    rw [z.read_node free,z.read_node free] at k
    exact z.transport (p:=fun d => Border.step s r (rev d)) (h:=fun d => z.advance r (rev d))
      (fun d => z.read_advance r c ex (rev d))
      (around r ex _ _ (arc_valid _ _) (arc_valid _ _) k)
  faceCycle := by
    intro a b h
    have k := congrArg z.l.read h
    rw [z.mark,z.mark] at k
    exact z.transport (z.read_advance r c ex) (along r c ex _ _ (arc_valid _ _) (arc_valid _ _) k)
  hasFace := by
    intro i
    suffices ∃ d, d.1 ∈ s.edgeIds q ∧ face s q d = z.l.read i by
      obtain ⟨d,m,h⟩ := this
      refine ⟨code z.w d,?_⟩
      apply z.l.inj
      rw [z.mark,arc_code z.w _ m,h]
    rcases List.mem_cons.mp (z.l.valid i) with h|h
    · obtain ⟨a,m⟩ := c.nonempty
      have o := (s.outer_iff ex).mp (r.outer _ (List.mem_map_of_mem m : G.tail a ∈ ds.map G.tail))
      exact ⟨_,o.1,(face_out _ o.2).trans h.symm⟩
    · obtain ⟨f,m,e⟩ := List.mem_map.mp h
      obtain ⟨d,rfl⟩ := G.hasFace f
      have a : s.on q d := s.mem_faces.mp m
      exact ⟨d,s.mem_id.mpr (.inl a),(face_in _ a).trans e⟩
  connected := by
    have lift {x y} (p : Inside (s.restrict q) (s.region q) x y) :
        Inside (Plane.adj z.node) (fun _ => True) (z.v.key x) (z.v.key y) := by
      induction p with
      | stay => exact .stay trivial
      | edge h a b => exact .edge ((z.adjacent free _ _).mpr (by
          rwa [z.v.read_key _ (s.mem_vertices.mpr a),z.v.read_key _ (s.mem_vertices.mpr b)])) trivial trivial
      | rev _ ih => exact ih.rev
      | trans _ _ a b => exact a.trans b
    intro x y _ _
    simpa only [z.v.key_read] using lift (s.closed_connected c q _ _
      (s.mem_vertices.mp (z.v.valid x)) (s.mem_vertices.mp (z.v.valid y)))

theorem simple (t : G.Triangulated) : (z.bare r c free ex).Simple := by
  constructor
  · intro d h
    change z.node d = z.node (rev d) at h
    have k := congrArg z.v.read h
    rw [z.read_node free,z.read_node free,arc_rev] at k
    exact t.noLoop _ k
  · intro a b h k
    change z.node a = z.node b at h
    change z.node (rev a) = z.node (rev b) at k
    have m := congrArg z.v.read h
    have p := congrArg z.v.read k
    rw [z.read_node free,z.read_node free] at m
    rw [z.read_node free,z.read_node free,arc_rev,arc_rev] at p
    exact arc_inj z.w (t.unique _ _ m p)

theorem sphere (t : G.Triangulated) : (z.bare r c free ex).Spherical := by
  have h := (s.edge_formula t c free ex q).1
  have k := c.length
  have pos : 3 ≤ (s.vertices q).length := by simp only [Sides.vertices,List.length_append,List.length_map];omega
  unfold Spherical V E L
  omega

end Names
end DFlat.Plane.Rotation.Border
