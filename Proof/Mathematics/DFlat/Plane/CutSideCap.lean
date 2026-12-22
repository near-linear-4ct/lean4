import DFlat.Plane.CutSideRotate

/-! Each piece is a sphere triangulation after a fresh vertex is
joined to its copy of the ring. Old labels are retained by a bijection
and both the old and the new oriented faces are tracked. -/
namespace DFlat.Plane.Rotation
open Outside Cut
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}

namespace Sides

abbrev Capped (s : G.Sides ds) (q : Bool) :=
  Rotation (s.vertices q).length (Cap.edges s q).length ((Cap.faces s q).length-1)

structure Piece (s : G.Sides ds) (q : Bool) where
  graph : s.Capped q
  labels : Index (s.capVertices q) ((s.vertices q).length+1)
  tri : graph.Triangulated
  adj : ∀ a b, graph.H a b ↔ s.cap q (labels.read a) (labels.read b)
  retained : ∀ d, s.on q d →
    graph.Triangle (labels.key (some (G.tail d))) (labels.key (some (G.head d)))
      (labels.key (some (G.opposite d)))
  added : ∀ d, outer ds q d →
    graph.Triangle (labels.key (some (G.tail d))) (labels.key (some (G.head d)))
      (labels.key none)

variable {s : G.Sides ds} {q : Bool}

namespace Piece
variable (p : s.Piece q)

def apex := p.labels.key none
def old (v : Fin (n+1)) := p.labels.key (some v)

theorem apex_ne {v} (hv : s.region q v) : p.apex ≠ p.old v := by
  intro eq
  have h := congrArg p.labels.read eq
  rw [apex,old,p.labels.read_key _ (s.new_member q),p.labels.read_key _ ((s.old_member q).mpr hv)] at h
  contradiction

theorem old_inj {u v} (hu : s.region q u) (hv : s.region q v) (eq : p.old u = p.old v) : u = v := by
  have h := congrArg p.labels.read eq
  rw [old,old,p.labels.read_key _ ((s.old_member q).mpr hu),
      p.labels.read_key _ ((s.old_member q).mpr hv)] at h
  exact Option.some.inj h

theorem old_adj {u v} (hu : s.region q u) (hv : s.region q v) :
    p.graph.H (p.old u) (p.old v) ↔ G.H u v := by
  rw [p.adj,old,old,p.labels.read_key _ ((s.old_member q).mpr hu),
    p.labels.read_key _ ((s.old_member q).mpr hv)]
  exact ⟨fun r => r.1,fun e => ⟨e,hu,hv⟩⟩

theorem spokes {u} (hu : s.region q u) :
    p.graph.H p.apex (p.old u) ↔ u ∈ ds.map G.tail := by
  rw [p.adj,apex,old,p.labels.read_key _ (s.new_member q),
    p.labels.read_key _ ((s.old_member q).mpr hu)]
  rfl

theorem coloring {c} (h : Coloring p.graph.H c) :
    Coloring (s.restrict q) (c ∘ p.old) ∧ ∀ u ∈ ds.map G.tail, c (p.old u) ≠ c p.apex := by
  refine ⟨fun u v e => h _ _ ((p.old_adj e.2.1 e.2.2).mpr e.1),?_⟩
  exact fun u m => Ne.symm (h _ _ ((p.spokes (.inl m)).mpr m))

end Piece

private theorem chart_size (s : G.Sides ds) (t : G.Triangulated) (c : G.Cycle ds)
    (free : G.Chordless ds) (ex : s.Exact) (q : Bool) :
    ∃ (r : Rim G ds q)
      (v : Index (s.capVertices q) ((s.vertices q).length+1))
      (w : Index (Cap.edges s q) (Cap.edges s q).length)
      (l : Index (Cap.faces s q) ((Cap.faces s q).length-1+1)),
      (s.vertices q).length + ((Cap.faces s q).length - 1) ≤ (Cap.edges s q).length ∧
      ((number (Cap.chart t c free ex r) v w l).Spherical → Nonempty (s.Piece q)) := by
  obtain ⟨r⟩ := c.rim q
  let v := index (s.cap_nodup q c) (s.cap_length q) (by omega)
  have k := c.length
  let w := index (Cap.nodup_edges s q c) rfl (by rw [Cap.edge_length];omega)
  let l := index (Cap.nodup_faces s q c)
    (show (Cap.faces s q).length = (Cap.faces s q).length-1+1 by rw [Cap.face_length];omega)
    (by omega)
  let chart := Cap.chart t c free ex r
  let M := number chart v w l
  refine ⟨r,v,w,l,M.euler_le,?_⟩
  intro sphere
  have sz : 4 ≤ (s.vertices q).length+1 := by simp only [vertices,List.length_append,List.length_map];omega
  have walk (a : Dart e) (m : a.1 ∈ s.edgeIds q) :
      M.Triangle (v.key (some (G.tail a))) (v.key (some (G.head a)))
        (v.key (Cap.tail G (flip (Cap.step s r (Cap.old G a))))) := by
    let d := Cap.old G a
    have good : d.1 ∈ Cap.edges s q := (Cap.old_mem s).mpr m
    refine ⟨code w d,?_,?_,?_⟩
    · change v.key (chart.tail (Cut.arc w (code w d))) = _
      rw [arc_code w d good]
      rfl
    · change v.key (chart.tail (Cut.arc w (rev (code w d)))) = _
      rw [arc_rev,arc_code w d good]
      rfl
    · change v.key (chart.tail (Cut.arc w (rev (Cut.step chart w (code w d))))) = _
      rw [arc_rev,read_step,arc_code w d good]
      rfl
  refine ⟨M,v,number_tri chart v w l sz sphere,adjacent chart v w,?_,?_⟩
  · intro d hd
    have z := walk d (s.mem_id.mpr (.inl hd))
    rw [Cap.step_in s r hd,Cap.flip_old,Cap.tail_old] at z
    exact z
  · intro d hd
    have hm := (s.outer_iff ex).mp hd
    have z := walk d hm.1
    rw [Cap.step_out s r hm.2,Cap.flip_up,Cap.tail_down] at z
    exact z

/-- Both Euler inequalities are equalities, because gluing removes
two vertices above the disks and two copies of every new triangle. -/
theorem pieces (s : G.Sides ds) (t : G.Triangulated) (c : G.Cycle ds)
    (free : G.Chordless ds) (ex : s.Exact) (q : Bool) : Nonempty (s.Piece q) := by
  obtain ⟨rl,vl,wl,fl,le₁,mk₁⟩ := s.chart_size t c free ex true
  obtain ⟨rr,vr,wr,fr,le₂,mk₂⟩ := s.chart_size t c free ex false
  have vs := s.vertex_count c
  have es := s.edge_count c ex
  have fs := s.face_count
  have base := t.sphere
  have k := c.length
  cases q
  · apply mk₂
    simp only [Spherical,Cap.face_length,Cap.edge_length] at base le₁ le₂ ⊢
    omega
  · apply mk₁
    simp only [Spherical,Cap.face_length,Cap.edge_length] at base le₁ le₂ ⊢
    omega

/-- The two caps together duplicate exactly the boundary, add two
vertices and introduce precisely two spokes per boundary position. -/
theorem accounting (s : G.Sides ds) (c : G.Cycle ds) (ex : s.Exact) :
    (s.capVertices true).length + (s.capVertices false).length = n+1+ds.length+2 ∧
    (Cap.edges s true).length + (Cap.edges s false).length = e+3*ds.length ∧
    (Cap.faces s true).length + (Cap.faces s false).length = f+1+2*ds.length := by
  have := s.edge_count c ex
  have := s.face_count
  refine ⟨s.sum_sizes c,?_⟩
  simp only [Cap.edge_length,Cap.face_length]
  omega

end Sides

theorem Obstructing.cut (t : G.Triangulated) (obs : G.Obstructing ds)
    (free : G.Chordless ds) :
    ∃ s : G.Sides ds, s.Exact ∧ (∀ q, s.occupied q) ∧
      ∀ q, Nonempty (s.Piece q) ∧
        ds.length+1 ≤ (s.vertices q).length ∧ (s.vertices q).length < n+1 ∧
        (ds.length = 5 → (s.vertices q).length+1 < n+1) := by
  obtain ⟨c,_,s,h,occ⟩ := obs
  exact ⟨s,h,occ,fun q => ⟨s.pieces t c free h q,s.shorter c occ q⟩⟩

#print axioms Obstructing.cut
end DFlat.Plane.Rotation
