import DFlat.Plane.CutSideFanInsert

namespace DFlat.Plane.Rotation.Border.Names
open Cut
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
    {s : G.Sides ds} {q : Bool} {u v : Fin (n+1)}
    {a : Dart (E s q)} (z : Names s q) (r : Rim G ds q) (cy : G.Cycle ds)
    (free : G.Chordless ds) (ex : s.Exact)

theorem read_old (hu : s.region q u) : z.v.read (z.v.key u) = u :=
  z.v.read_key _ (s.mem_vertices.mpr hu)

theorem key_inj (hu : s.region q u) (hv : s.region q v)
    (h : z.v.key u = z.v.key v) : u = v :=
  (z.read_old hu).symm.trans ((congrArg z.v.read h).trans (z.read_old hv))

theorem key_nodup {l : List (Fin (n+1))} (p : l.Nodup) (sub : l ⊆ ds.map G.tail) :
    (l.map z.v.key).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun {_ _} ha hb ne eq => ne (z.key_inj (.inl (sub ha)) (.inl (sub hb)) eq)) p)

theorem old_adj (hu : s.region q u) (hv : s.region q v) :
    (z.bare r cy free ex).H (z.v.key u) (z.v.key v) ↔ G.H u v := by
  change Plane.adj z.node _ _ ↔ _
  rw [z.adjacent free,z.read_old hu,z.read_old hv]
  exact ⟨fun h => h.1,fun h => ⟨h,hu,hv⟩⟩

def Corner (z : Names s q) (a : Dart (E s q)) (u : Fin (n+1)) : Prop :=
  ∃ d, outer ds q d ∧ a = code z.w d ∧ G.head d = u

include r in
theorem corner_start (hu : u ∈ ds.map G.tail) :
    ∃ a, z.Corner a u := by
  obtain ⟨m,h⟩ := r.reverse u hu
  exact ⟨_,_,r.outer _ m,rfl,h⟩

theorem corner_head (h : z.Corner a u) :
    (z.bare r cy free ex).head a = z.v.key u := by
  obtain ⟨d,o,rfl,rfl⟩ := h
  change z.v.key (G.tail (Cut.arc z.w (rev (code z.w d)))) = _
  rw [arc_rev,arc_code z.w d ((s.outer_iff ex).mp o).1]
  rfl

theorem corner_next (h : z.Corner a u) :
    z.Corner ((z.bare r cy free ex).step a) (r.move u) := by
  obtain ⟨d,o,rfl,rfl⟩ := h
  have ⟨m,p⟩ := (s.outer_iff ex).mp o
  refine ⟨_,r.outer _ (o.nodes cy).2,?_,rfl⟩
  change code z.w (Border.step s r (Cut.arc z.w (code z.w d))) = _
  rw [arc_code z.w d m,step_out s r p]

theorem retained {j k} {M : Rotation (V s q) j k}
    (ha : z.Corner a u) (h : Fan.Preserves M (z.bare r cy free ex) a)
    (d : Dart e) (on : s.on q d) :
    M.Triangle (z.v.key (G.tail d)) (z.v.key (G.head d)) (z.v.key (G.opposite d)) := by
  obtain ⟨b,o,rfl,rfl⟩ := ha
  have m : d.1 ∈ s.edgeIds q := s.mem_id.mpr (.inl on)
  have p := (s.outer_iff ex).mp o
  have diff : z.tag (code z.w d) ≠ z.tag (code z.w b) := by
    intro eq
    have t := congrArg z.l.read eq
    rw [z.mark,z.mark,arc_code z.w d m,arc_code z.w b p.1,face_in s on,face_out s p.2] at t
    contradiction
  have tri := h (code z.w d) diff
  have next : z.advance r (code z.w d) = code z.w (G.step d) := by
    unfold advance
    rw [arc_code z.w d m,step_in s r on]
  have same (d : Dart e) (m : d.1 ∈ s.edgeIds q) : z.node (code z.w d) = z.v.key (G.tail d) ∧
      z.node (rev (code z.w d)) = z.v.key (G.head d) := by
    unfold node
    rw [arc_rev,arc_code z.w d m]
    exact ⟨rfl,rfl⟩
  change M.Triangle (z.node (code z.w d)) (z.node (rev (code z.w d)))
    (z.node (rev (z.advance r (code z.w d)))) at tri
  rw [(same d m).1,(same d m).2,next,(same _ (s.mem_id.mpr (.inl (Cap.next_in s on)))).2] at tri
  exact tri

end DFlat.Plane.Rotation.Border.Names
