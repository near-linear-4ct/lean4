import RamCellInvocation
import DFlat.Plane.CellFloor
import DFlat.Plane.CellTask

/-! Use the geometric bounds on a cell to charge its physical preparation. -/
namespace DFlat.Ram.Peel
open GraphMinor.Compute Plane Tile Rotation.Laminar CellModes Recurrence.Tree
variable {n e f w : Nat} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s t : State} {q : Prepared G ds s} {plans : Plans n ds}
    {cuts : ∀ i : Label ds, Cut G q.ordered.root i.val} {j : Fin q.ordered.cellPostorder.length}
    (p : PreparedCell q w cuts plans j t)

theorem PreparedCell.piece_size (tri : G.Triangulated) (obs : ∀ l ∈ ds, G.Obstructing l)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds) :
    (piece q.ordered.domains p.lookup.cell).length = p.m+1 := by
  have names := cell_bucket q.ordered tri obs free apart p.lookup.cell p.lookup.cellMem
    p.lookup.representative p.lookup.owns p.lookup.off
  rw [← p.names.vertices,pieceVertices,piece]
  exact (names.append_right _).length_eq.symm

theorem PreparedCell.piece_floor (tri : G.Triangulated) (obs : ∀ l ∈ ds, G.Obstructing l)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds) (nonempty : ds ≠ []) :
    4 ≤ p.m+1 :=
  (q.ordered.decomposition.piece_floor tri cuts apart nonempty p.lookup.cellMem).trans
    (p.piece_size tri obs free apart).le

noncomputable def PreparedCell.filling (tri : G.Triangulated) (obs : ∀ l ∈ ds, G.Obstructing l)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds) (nonempty : ds ≠ []) :
    p.layout.board.OrderedFilling p.rows.ordering :=
  p.layout.board.finish_ordered p.rows.ordering p.simple p.spherical (p.piece_floor tri obs free apart nonempty)

theorem PreparedCell.edge_le (tri : G.Triangulated) (obs : ∀ l ∈ ds, G.Obstructing l)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds) (nonempty : ds ≠ []) :
    p.e ≤ 3*(p.m+1) :=
  (p.simple.edge_bound p.spherical ((show 3 ≤ 4 by decide).trans
    (p.piece_floor tri obs free apart nonempty))).trans (Nat.sub_le _ _)

theorem PreparedCell.incident_le (tri : G.Triangulated) (obs : ∀ l ∈ ds, G.Obstructing l)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds) :
    p.lookup.incidentIDs.length ≤ p.m+1 := by
  classical
  let first (i : Fin ds.length) := ((cuts (ringAt ds i)).cycle.nonempty).choose
  let mark (i : Fin ds.length) := G.tail (first i)
  have mem (i : Fin ds.length) : mark i ∈ (ringAt ds i).val.map G.tail :=
    List.mem_map.mpr ⟨first i,((cuts (ringAt ds i)).cycle.nonempty).choose_spec,rfl⟩
  have injective : Function.Injective mark := by
    intro i j eq
    by_contra different
    exact labels_disjoint apart (fun h => different (q.ordered.ring_id_injective apart h)) _
      (mem i) (eq.symm ▸ mem j)
  have nodup := p.lookup.incidentIDs_nodup.map injective
  have bound := nodup.length_le_of_subset (l₂ := piece q.ordered.domains p.lookup.cell) (by
    intro x hx
    obtain ⟨i,member,rfl⟩ := List.mem_map.mp hx
    have inside : mark i ∈ q.ordered.domains.border (ringAt ds i) := by
      rw [q.ordered.decomposition.boundary]
      exact mem i
    exact (q.ordered.decomposition.ring_mem_piece cuts apart p.lookup.cellMem inside).mpr
      ((p.lookup.incident_mem i).mp member))
  rwa [List.length_map,p.piece_size tri obs free apart] at bound

theorem PreparedCell.remaining_le (F : p.layout.board.Filling) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds) :
    p.layout.remaining F p.requests ≤ ceiling q.ordered.domains.rim p.lookup.cell :=
  p.layout.remaining_le F p.requests q.ordered.decomposition p.faces apart
    (p.piece_size tri obs free apart) p.childHub

end DFlat.Ram.Peel
