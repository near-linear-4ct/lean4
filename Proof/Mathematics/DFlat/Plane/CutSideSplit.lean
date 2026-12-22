import DFlat.Plane.CutSideDisk

namespace DFlat.Plane.Rotation
open Cut Outside
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
    {s : G.Sides ds} {q : Bool}

namespace Sides

/-- The smaller triangulation with an unmodified triangular boundary.
Its original vertex labels correspond bijectively to the closed region. -/
structure Disk (s : G.Sides ds) (q : Bool) where
  graph : Rotation ((s.vertices q).length-1) (s.edgeIds q).length (s.faces q).length
  labels : Index (s.vertices q) ((s.vertices q).length-1+1)
  tri : graph.Triangulated
  adj : ∀ i j, graph.H i j ↔ s.restrict q (labels.read i) (labels.read j)
  boundary : Fin ((s.faces q).length+1)
  outside : ∀ d, outer ds q d → ∃ b, graph.face b = boundary ∧
    graph.tail b = labels.key (G.tail d) ∧ graph.head b = labels.key (G.head d)
  retained : ∀ d, s.on q d →
    graph.Triangle (labels.key (G.tail d)) (labels.key (G.head d)) (labels.key (G.opposite d))

theorem disks (s : G.Sides ds) (t : G.Triangulated) (cy : G.Cycle ds)
    (free : G.Chordless ds) (ex : s.Exact) (occ : ∀ b, s.occupied b) (len : ds.length = 3)
    (q : Bool) : Nonempty (s.Disk q) := by
  have size := (s.shorter cy occ q).1
  have nd : (Border.faces s q).Nodup := by
    rw [Border.faces,List.nodup_cons]
    exact ⟨by simp,mapped _ (fun _ _ h => Option.some.inj h) (s.face_nodup _)⟩
  have pos : 0 < (s.edgeIds q).length := by
    obtain ⟨a,m⟩ := cy.nonempty
    have h : a.1 ∈ s.edgeIds q := by
      rw [s.mem_id]
      cases q
      · exact .inr (s.against _ m)
      · exact .inl (s.along _ m)
    exact List.length_pos_of_mem h
  let v := index (s.vertex_nodup cy q)
    (show (s.vertices q).length = (s.vertices q).length-1+1 by omega) (by omega)
  let w := index (s.edge_nodup q) rfl pos
  let l := index nd (show (Border.faces s q).length = (s.faces q).length+1 by simp [Border.faces]) (by omega)
  obtain ⟨r⟩ := cy.rim q
  let c := Border.chart t cy free ex r len
  let M := number c v w l
  have sphere : M.Spherical := by
    unfold Spherical
    have := (s.edge_formula t cy free ex q).1
    omega
  have keep (a : Dart e) (ha : a.1 ∈ s.edgeIds q) :
      M.tail (code w a) = v.key (G.tail a) ∧
      M.head (code w a) = v.key (G.head a) := by
    change v.key (c.tail (Cut.arc w (code w a))) = _ ∧
      v.key (c.tail (Cut.arc w (rev (code w a)))) = _
    rw [arc_rev,arc_code w a ha]
    exact ⟨rfl,rfl⟩
  refine ⟨M,v,number_tri c v w l (by omega) sphere,adjacent c v w,l.key none,?_,?_⟩
  · intro a out
    have h := (s.outer_iff ex).mp out
    refine ⟨code w a,?_,keep a h.1⟩
    change l.key (c.face (Cut.arc w (code w a))) = _
    rw [arc_code w a h.1]
    exact congrArg l.key (Border.face_out s h.2)
  · intro a side
    have mem := s.mem_id.mpr (.inl side)
    refine ⟨code w a,(keep a mem).1,(keep a mem).2,?_⟩
    have step : M.step (code w a) = code w (G.step a) := by
      change code w (c.step (Cut.arc w (code w a))) = _
      rw [arc_code w a mem]
      exact congrArg (code w) (Border.step_in s r side)
    rw [step]
    exact (keep _ (s.mem_id.mpr (.inl (Cap.next_in s side)))).2

theorem Disk.coloring (a : s.Disk q) {c} (h : Coloring a.graph.H c) :
    Coloring (s.restrict q) (c ∘ a.labels.key) := by
  intro x y e
  apply h
  rw [a.adj,a.labels.read_key _ (s.mem_vertices.mpr e.2.1),
    a.labels.read_key _ (s.mem_vertices.mpr e.2.2)]
  exact e

/-- Every two different boundary vertices of a triangle are adjacent.
Use this to align arbitrary child colorings on a separating triangle. -/
private theorem triangle_adj (cy : G.Cycle ds) (len : ds.length = 3) {i j}
    (hi : i ∈ ds.map G.tail) (hj : j ∈ ds.map G.tail) (ne : i ≠ j) : G.H i j := by
  obtain _|⟨a,_|⟨b,_|⟨c,_|⟨_,_⟩⟩⟩⟩ := ds <;> simp at len
  obtain ⟨x,p⟩ := cy.closed
  simp only [Walk] at p
  have ab : G.H (G.tail a) (G.tail b) := ⟨a,rfl,p.2.1.symm⟩
  have bc : G.H (G.tail b) (G.tail c) := ⟨b,rfl,p.2.2.1.symm⟩
  have ca : G.H (G.tail c) (G.tail a) := ⟨c,rfl,p.2.2.2.trans p.1.symm⟩
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | exact False.elim (ne rfl) | assumption | exact reverse_adj ab |
      exact reverse_adj bc | exact reverse_adj ca

theorem Disk.glue (a : s.Disk true) (b : s.Disk false) (cy : G.Cycle ds) (len : ds.length = 3)
    {ca cb} (left : Coloring a.graph.H ca) (right : Coloring b.graph.H cb) :
    ∃ full, Coloring G.H full ∧ (∀ v, s.region false v → full v = cb (b.labels.key v)) ∧
      ∃ f, Permutes f ∧ ∀ v, s.region true v → full v = f (ca (a.labels.key v)) := by
  apply s.glue (left:=ca ∘ a.labels.key) (right:=cb ∘ b.labels.key)
    (a.coloring left) (b.coloring right)
  intro i hi j hj
  by_cases same : i = j
  · simp [same]
  have e := triangle_adj cy len hi hj same
  exact ⟨fun p => False.elim ((b.coloring right) _ _ ⟨e,.inl hi,.inl hj⟩ p),
    fun p => False.elim ((a.coloring left) _ _ ⟨e,.inl hi,.inl hj⟩ p)⟩

end Sides

/-- Package the two genuine connected components and the precise
size and boundary costs. -/
structure ObstructionSplit (G : Rotation n e f) (ds : List (Dart e)) (s : G.Sides ds) : Prop where
  exactCut : s.Exact
  separated : ∀ u v, G.off ds u → G.off ds v →
    (Inside G.H (G.off ds) u v ↔ s.side u = s.side v)
  interior : ∀ q, 0 < (s.inside q).length ∧ (ds.length = 5 → 2 ≤ (s.inside q).length)
  size : ∀ q, (s.vertices q).length < n+1
  nodes : (s.vertices true).length + (s.vertices false).length = n+1 + ds.length
  edges : (s.edgeIds true).length + (s.edgeIds false).length = e + ds.length
  boundary : ∀ q, Edges (s.restrict q) (ds.map G.arc) ∧ DiskOrder (s.restrict q) (ds.map G.arc)
  triangle : ds.length = 3 → ∀ q, Nonempty (s.Disk q)
  cap : ∀ q, Nonempty (s.Piece q)
  cost : (s.capVertices true).length + (s.capVertices false).length ≤ n+1 + 7
  shrink : ds.length = 5 → ∀ q, (s.capVertices q).length < n+1

theorem Obstructing.split (t : G.Triangulated) (obs : G.Obstructing ds)
    (free : G.Chordless ds) : ∃ s : G.Sides ds, ObstructionSplit G ds s := by
  obtain ⟨c,maxLen,s,ex,occ⟩ := obs
  refine ⟨s,ex,fun _ _ => Sides.two_components t c free ex,
    fun q => s.inside_size (occ q),fun q => (s.shorter c occ q).2.1,
    s.vertex_count c,s.edge_count c ex,?_,s.disks t c free ex occ,
    s.pieces t c free ex,?_,fun len q => (s.cap_size q c occ).2.2 len⟩
  · exact fun q => ⟨Sides.edges c s q,Sides.disk c ex t.sphere free q⟩
  · rw [s.sum_sizes c]
    omega

#print axioms Obstructing.split
#print axioms Sides.Disk.glue
#print axioms Sides.Piece.glue
end DFlat.Plane.Rotation
