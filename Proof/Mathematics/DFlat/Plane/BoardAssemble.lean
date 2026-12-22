import DFlat.Plane.BoardEdges
import DFlat.Plane.BoardSize

/-! Glue all face replacements at once, then number the result as a
rotation. No assumption on the number of holes or the depth of the
surrounding decomposition is made. -/
namespace DFlat.Plane.Tile.Board
open Outside
variable {n e f : Nat} {G : Rotation n e f} (B : Board G)
noncomputable section

theorem connected : Connected B.graph (· ∈ B.vertices) := by
  have oldPath (x y : Fin (n+1)) : Inside B.graph (· ∈ B.vertices) (.inl x) (.inl y) := by
    have go {x y} (p : Inside G.H (fun _ => True) x y) :
        Inside B.graph (· ∈ B.vertices) (.inl x) (.inl y) := by
      induction p with
      | stay => exact .stay (B.inl_mem_vertices _)
      | edge e _ _ => exact .edge (.inl e) (B.inl_mem_vertices _) (B.inl_mem_vertices _)
      | rev _ ih => exact ih.rev
      | trans _ _ a b => exact a.trans b
    exact go (G.connected x y trivial trivial)
  have near (x : V n f) (hx : x ∈ B.vertices) :
      ∃ v, Inside B.graph (· ∈ B.vertices) x (.inl v) := by
    cases x with
    | inl v => exact ⟨v,.stay hx⟩
    | inr j =>
      have l : 0 < rim (B.kind j) := Nat.lt_of_lt_of_le (by decide : 0 < 3) (counts _).1
      exact ⟨_,.edge (B.star ((B.inr_mem_vertices j).mp hx) l) hx (B.inl_mem_vertices _)⟩
  intro x y hx hy
  obtain ⟨u,l⟩ := near x hx
  obtain ⟨v,r⟩ := near y hy
  exact (l.trans (oldPath _ _)).trans r.rev

def chart (simple : G.Simple) : Cut.Chart B.vertices B.edges B.faces B.graph where
  tail := B.tail
  face := B.label
  step := B.next
  node := by
    intro d m
    have p := (B.slot d ((B.mem_edges _).mp m)).1
    simp only [tail]
    rcases (edge _ _ p).2.2.2.2.2.1 with lo|⟨top,h⟩
    · rw [B.rim_vertex lo];exact B.inl_mem_vertices _
    · rw [top,vertex,ite_eq_left rfl,B.inr_mem_vertices];exact h
  label := by
    intro d m
    have p := (B.slot d ((B.mem_edges _).mp m)).1
    exact (B.mem_faces _ _).mpr (edge _ _ p).2.2.2.1
  valid := by
    intro d m
    have p := (B.slot d ((B.mem_edges _).mp m)).1
    exact (B.mem_edges _).mpr (B.locate_at (edge _ _ p).1).2
  follows := by
    intro d m
    obtain ⟨p,eq⟩ := B.slot d ((B.mem_edges _).mp m)
    unfold next
    dsimp only
    rw [B.tail_at (edge _ _ p).1,(edge _ _ p).2.2.1,←B.head_at p,eq]
  stays := by
    intro d m
    have p := (B.slot d ((B.mem_edges _).mp m)).1
    unfold next
    dsimp only
    rw [B.label_at (edge _ _ p).1,(edge _ _ p).2.2.2.2.1]
    rfl
  triangle d h := B.triangle d ((B.mem_edges _).mp h)
  around := fun _ _ x y => B.rotation ((B.mem_edges _).mp x) ((B.mem_edges _).mp y)
  along := fun _ _ x y => B.orbit ((B.mem_edges _).mp x) ((B.mem_edges _).mp y)
  covers := by
    rintro ⟨j,i⟩ h
    obtain ⟨d,hd,face⟩ := Tile.covers _ _ ((B.mem_faces j i).mp h)
    have lo : d < span (B.kind j) := by unfold span;omega
    exact ⟨B.atD j d,(B.mem_edges _).mpr (B.locate_at lo).2,by rw [B.label_at lo,face]⟩
  adj x y := by simp only [B.mem_edges];exact B.incidence _ _
  conn := B.connected
  loopless := fun _ h => B.loopless ((B.mem_edges _).mp h)
  unique := fun _ _ h p => B.unique simple ((B.mem_edges _).mp h) ((B.mem_edges _).mp p)

abbrev filled := Rotation (B.vertices.length-1) B.edges.length (B.faces.length-1)

structure Filling where
  result : B.filled
  vi : Cut.Index B.vertices (B.vertices.length-1+1)
  ei : Cut.Index B.edges B.edges.length
  fi : Cut.Index B.faces (B.faces.length-1+1)
  tri : result.Triangulated
  adj : ∀ x y, result.H x y ↔ B.graph (vi.read x) (vi.read y)
  tails : ∀ a, vi.read (result.tail a) = B.tail (Cut.arc ei a)
  successors : ∀ a, Cut.arc ei (result.step a) = B.next (Cut.arc ei a)
  faces : ∀ a, fi.read (result.face a) = B.label (Cut.arc ei a)

theorem finish (simple : G.Simple) (sphere : G.Spherical) (size : 4 ≤ n+1) :
    Nonempty B.Filling := by
  have nv : n+1 ≤ B.vertices.length := by
    simp only [vertices,List.length_append,List.length_map,List.length_finRange]
    omega
  have ne : 0 < B.edges.length := by
    obtain ⟨d,_⟩ := G.hasFace 0
    exact List.length_pos_of_mem ((B.mem_edges (.inl d.1)).mpr trivial)
  have nf : 0 < B.faces.length :=
    List.length_pos_of_mem ((B.mem_faces 0 0).mpr (counts _).2.2.2.1)
  let v := Cut.index B.vertices_nodup (n:=B.vertices.length-1+1) (by omega) (by omega)
  let w := Cut.index B.edges_nodup rfl ne
  let r := Cut.index B.faces_nodup (n:=B.faces.length-1+1) (by omega) (by omega)
  let T := B.chart simple
  let R := Cut.number T v w r
  have sp : R.Spherical := by
    have := B.euler sphere
    unfold Rotation.Spherical;omega
  exact ⟨R,v,w,r,Cut.number_tri T v w r (by omega) sp,Cut.adjacent T v w,
    Cut.read_tail T v w,Cut.read_step T w,Cut.read_face T w r⟩

#print axioms finish
end
end DFlat.Plane.Tile.Board
