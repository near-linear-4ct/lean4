import DFlat.Plane.BoardDisk

/-! The rim of a hubbed face survives deleting its hub. For quadrilaterals
and pentagons, expose the rim edges and their disk order as literal lists. -/

namespace DFlat.Plane.Tile.Board.Filling
open Outside

variable {n e f : Nat} {G : Rotation n e f} {B : Board G} (F : B.Filling) (j : J f)

theorem rim_edge (hubbed : hub (B.kind j) = true) {i : Nat} (hi : i < rim (B.kind j)) :
    F.openGraph j (F.point j i) (F.point j (successor (B.kind j) i)) := by
  have pos : 0 < rim (B.kind j) := Nat.lt_of_lt_of_le (by decide : 0 < 3) (counts _).1
  have next : successor (B.kind j) i < rim (B.kind j) := Nat.mod_lt _ pos
  refine ⟨(F.adj _ _).mpr ?_,F.point_ne j hubbed hi,F.point_ne j hubbed next⟩
  simp only [point,F.vi.read_key _ (B.inl_mem_vertices _)]
  exact .inl ⟨(B.poly j).dart i,rfl,by rw [← (B.poly j).next i hi,G.follows]⟩

private theorem rim_edges (hubbed : hub (B.kind j) = true) :
    Edges (F.openGraph j) ((List.range (rim (B.kind j))).map
      (fun i => (F.point j i,F.point j (successor (B.kind j) i)))) := by
  intro edge mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  exact F.rim_edge j hubbed (List.mem_range.mp hi)

theorem four_edges (hubbed : hub (B.kind j) = true) (size : rim (B.kind j) = 4) :
    Edges (F.openGraph j) [(F.point j 0,F.point j 1),(F.point j 1,F.point j 2),
      (F.point j 2,F.point j 3),(F.point j 3,F.point j 0)] := by
  simpa [successor,size,List.range_succ] using F.rim_edges j hubbed

theorem four_order (hubbed : hub (B.kind j) = true) (size : rim (B.kind j) = 4) :
    DiskOrder (F.openGraph j) [(F.point j 0,F.point j 1),(F.point j 1,F.point j 2),
      (F.point j 2,F.point j 3),(F.point j 3,F.point j 0)] := by
  apply F.order j hubbed
  simp [indices,size]

theorem five_edges (hubbed : hub (B.kind j) = true) (size : rim (B.kind j) = 5) :
    Edges (F.openGraph j) [(F.point j 0,F.point j 1),(F.point j 1,F.point j 2),
      (F.point j 2,F.point j 3),(F.point j 3,F.point j 4),(F.point j 4,F.point j 0)] := by
  simpa [successor,size,List.range_succ] using F.rim_edges j hubbed

theorem five_order (hubbed : hub (B.kind j) = true) (size : rim (B.kind j) = 5) :
    DiskOrder (F.openGraph j) [(F.point j 0,F.point j 1),(F.point j 1,F.point j 2),
      (F.point j 2,F.point j 3),(F.point j 3,F.point j 4),(F.point j 4,F.point j 0)] := by
  apply F.order j hubbed
  simp [indices,size]

end DFlat.Plane.Tile.Board.Filling
