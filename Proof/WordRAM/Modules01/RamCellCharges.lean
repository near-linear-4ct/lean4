import RamCellSizing

namespace DFlat.Ram.Peel
open GraphMinor.Compute Plane Plane.Rotation Plane.Rotation.Laminar
  Plane.Rotation.Laminar.CellModes Recurrence.Tree Tile

variable {n e f w : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s t : State} {q : Prepared G ds s} {plans : Plans n ds}
    {cuts : ∀ i : Label ds, Cut G q.ordered.root i.val}
    {j : Fin q.ordered.cellPostorder.length} (p : PreparedCell q w cuts plans j t)

theorem PreparedCell.vertex_charge (tri : G.Triangulated) (obs : ∀ l ∈ ds, G.Obstructing l)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds) :
    p.m+1 ≤ ceiling q.ordered.domains.rim p.lookup.cell := by
  have charge := p.layout.vertices_le_ceiling q.ordered.decomposition p.faces
    (p.piece_size tri obs free apart) p.childHub
  have initial : p.m+1 ≤ p.layout.board.vertices.length := by
    have len := (p.layout.board.vertex_order p.rows.ordering).length_eq
    simp only [Board.vertexPrefix,List.length_append,List.length_map,List.length_finRange] at len
    omega
  exact initial.trans charge

theorem PreparedCell.local_charge (tri : G.Triangulated) (obs : ∀ l ∈ ds, G.Obstructing l)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds) (nonempty : ds ≠ []) :
    p.m+1+p.e+p.rows.ordering.rings.length+1 ≤ 6*ceiling q.ordered.domains.rim (q.ordered.cellPostorder.get j) := by
  have vertex := p.vertex_charge tri obs free apart
  have edges := p.edge_le tri obs free apart nonempty
  have count := p.incident_le tri obs free apart
  rw [p.rows.length,← p.cell]
  omega

theorem Ordered.local_budget {K C : ℕ} (o : Ordered G ds s) (apart : Apart G ds)
    (density : n+1 ≤ K*ds.length) (cost : Fin o.cellPostorder.length → ℕ)
    (fits : ∀ j, cost j ≤ C*ceiling o.domains.rim (o.cellPostorder.get j)) :
    ∑ j : Fin o.cellPostorder.length, cost j ≤ C*(n+1+7*ds.length) := by
  have all := (o.cell_postorder_time apart density (fun _ => 0) (fun _ => 0)
    (fun _ _ => Nat.zero_le _)).ceiling_sum
  have sum : (∑ j : Fin o.cellPostorder.length, ceiling o.domains.rim (o.cellPostorder.get j)) ≤
      n+1+7*ds.length := by
    rw [← List.sum_ofFn]
    change (List.ofFn (ceiling o.domains.rim ∘ o.cellPostorder.get)).sum ≤ _
    rw [← List.map_ofFn,List.ofFn_get]
    exact all
  have bound : (∑ j : Fin o.cellPostorder.length, cost j) ≤
      ∑ j : Fin o.cellPostorder.length, C*ceiling o.domains.rim (o.cellPostorder.get j) :=
    Finset.sum_le_sum (fun j _ => fits j)
  rw [← Finset.mul_sum] at bound
  exact bound.trans (Nat.mul_le_mul_left _ sum)

noncomputable def Ordered.pendingCeilings (o : Ordered G ds s) (cursor : ℕ) : ℕ :=
  ((o.cellPostorder.drop cursor).map (ceiling o.domains.rim)).sum

theorem Ordered.pending_ceilings_succ (o : Ordered G ds s) (j : Fin o.cellPostorder.length) :
    o.pendingCeilings j.val =
      ceiling o.domains.rim (o.cellPostorder.get j) + o.pendingCeilings (j.val+1) := by
  unfold Ordered.pendingCeilings
  have split : o.cellPostorder.drop j.val =
      o.cellPostorder.get j :: o.cellPostorder.drop (j.val+1) := List.drop_eq_getElem_cons j.isLt
  conv_lhs => rw [split,List.map_cons,List.sum_cons]

theorem Ordered.pending_ceilings_bound {K : ℕ} (o : Ordered G ds s) (apart : Apart G ds)
    (density : n+1 ≤ K*ds.length) :
    o.pendingCeilings 0 ≤ n+1+7*ds.length := by
  have bound := (o.cell_postorder_time apart density (fun _ => 0) (fun _ => 0)
    (fun _ _ => Nat.zero_le _)).ceiling_sum
  simpa [Ordered.pendingCeilings] using bound

end DFlat.Ram.Peel
