import RamPieceLookupRuntime
import RamPieceMap

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation

variable {n e f w m k l : ℕ} {G : Rotation n e f} {H : Rotation m k l}
    {ds : List (List (Plane.Dart e))} {s : State} {o : Ordered G ds s}
    {vertex : Fin (m+1) → Fin (n+1)}
    {r : G.Restriction H vertex (G.inducedEdges vertex)}

structure PieceNames (p : PieceLookup o w)
    (r : G.Restriction H vertex (G.inducedEdges vertex)) : Prop where
  vertices : (pieceVertices o p.cell p.representative).length = m+1
  edges : (pieceEdges o p.cell p.representative).length = k
  vertexAt : ∀ j : Fin (m+1), (pieceVertices o p.cell p.representative).get (Fin.cast vertices.symm j) = vertex j
  edgeAt : ∀ j : Fin k, (pieceEdges o p.cell p.representative).get (Fin.cast edges.symm j) = r.edge j

variable {p : PieceLookup o w}

theorem piece_sizes (r : G.Restriction H vertex (G.inducedEdges vertex)) : m+1 ≤ n+1 ∧ k ≤ e := by
  constructor
  · simpa only [Fintype.card_fin] using Fintype.card_le_of_injective vertex (fun _ _ => r.vertex_inj _ _)
  · simpa only [Fintype.card_fin] using Fintype.card_le_of_injective r.edge (fun _ _ => r.edge_inj _ _)

private theorem suffix_nodup {α β : Type} {left right : List α} {project : α → β}
    (nodup : (left ++ right).Nodup) (inj : Function.Injective project) :
    (right.map project).Nodup := (nodup.sublist (List.sublist_append_right left right)).map inj

theorem PieceNames.vertex_query (names : PieceNames p r) (j : Fin (m+1)) :
    ∃ pos, (s.arrs 623)[(vertex j).val]? = some pos ∧ pos < 2^w ∧
      (p.view .vertex).InverseCase (vertex j).val j.val pos := by
  have member : vertex j ∈ pieceVertices o p.cell p.representative := by
    rw [← names.vertexAt j]
    exact List.get_mem _ _
  obtain ⟨pos,i,h,hfit,loc,atI⟩ := p.vertex_inverse_data member
  have eq : Fin.cast names.vertices i = j := r.vertex_inj _ _ (by
    simpa only [Fin.cast_cast,Fin.cast_eq_self,atI] using (names.vertexAt (Fin.cast names.vertices i)).symm)
  have value : i.val = j.val := congrArg Fin.val eq
  exact ⟨pos,h,hfit,value ▸ loc⟩

noncomputable def edgeCode (r : G.Restriction H vertex (G.inducedEdges vertex)) (i : Fin e) : ℕ := by
  classical
  exact if hi : G.inducedEdges vertex i then ((r.image i).mp hi).choose.val else k

theorem edgeCode_lift (r : G.Restriction H vertex (G.inducedEdges vertex)) (j : Fin k) :
    edgeCode r (r.edge j) = j.val := by
  classical
  have mem := (r.image (r.edge j)).mpr ⟨j,rfl⟩
  rw [edgeCode,dite_eq_left mem]
  exact congrArg Fin.val (r.edge_inj _ _ ((r.image _).mp mem).choose_spec)

theorem edgeCode_live (r : G.Restriction H vertex (G.inducedEdges vertex)) (i : Fin e) :
    edgeCode r i ≠ k ↔ G.inducedEdges vertex i := by
  classical
  by_cases hi : G.inducedEdges vertex i
  · rw [edgeCode,dite_eq_left hi]
    exact ⟨fun _ => hi,fun _ => ((r.image i).mp hi).choose.isLt.ne⟩
  · simp [edgeCode,hi]

theorem edgeCode_bound (r : G.Restriction H vertex (G.inducedEdges vertex)) (i : Fin e) :
    edgeCode r i ≤ k := by
  classical
  by_cases hi : G.inducedEdges vertex i
  · rw [edgeCode,dite_eq_left hi]
    exact ((r.image i).mp hi).choose.isLt.le
  · simp [edgeCode,hi]

theorem PieceNames.edge_query (names : PieceNames p r) (i : Fin e) :
    ∃ (pos : ℕ) (result : Option ℕ), (s.arrs 634)[i.val]? = some pos ∧ pos < 2^w ∧
      result.elim ((p.view .edge).Miss i.val pos) (fun j => (p.view .edge).InverseCase i.val j pos) ∧
      result.getD k = edgeCode r i := by
  obtain ⟨pos,result,h,hfit,loc,hit | ⟨miss,no⟩⟩ := p.edge_inverse_data i
  · obtain ⟨j,eq,atJ⟩ := hit
    have same : r.edge (Fin.cast names.edges j) = i := by
      simpa only [Fin.cast_cast,Fin.cast_eq_self,atJ] using (names.edgeAt (Fin.cast names.edges j)).symm
    refine ⟨pos,result,h,hfit,loc,?_⟩
    rw [eq,← same,edgeCode_lift]
    rfl
  · have hi : ¬ G.inducedEdges vertex i := by
      intro hi
      obtain ⟨j,eq⟩ := (r.image i).mp hi
      have member := List.get_mem _ (Fin.cast names.edges.symm j)
      rw [names.edgeAt j, eq] at member
      exact no member
    exact ⟨pos,result,h,hfit,loc,by simp [miss,edgeCode,hi]⟩

theorem PieceNames.edge_forward (names : PieceNames p r) (i : Fin k) :
    ∃ j : Fin (p.view .edge).items.length, j.val = i.val ∧ (p.view .edge).items[j.val] = (r.edge i).val := by
  have length : (p.view .edge).items.length = k := by rw [p.edge_items,List.length_map,names.edges]
  let j := Fin.cast length.symm i
  refine ⟨j,rfl,?_⟩
  have left := congrArg (fun xs : List ℕ => xs[i.val]?) p.edge_items
  have ltL : i.val < (p.view .edge).items.length := j.isLt
  have ltR : i.val < (pieceEdges o p.cell p.representative).length := (Fin.cast names.edges.symm i).isLt
  rw [List.getElem?_eq_getElem ltL,List.getElem?_map,List.getElem?_eq_getElem ltR,Option.map_some] at left
  exact (Option.some.inj left).trans (congrArg Fin.val (names.edgeAt i))

theorem PieceNames.vertex_forward (names : PieceNames p r) (i : Fin (m+1)) :
    ∃ j : Fin (p.view .vertex).items.length,
      j.val = i.val ∧ (p.view .vertex).items[j.val] = (vertex i).val := by
  have length : (p.view .vertex).items.length = m+1 := by rw [p.vertex_items,List.length_map,names.vertices]
  let j := Fin.cast length.symm i
  refine ⟨j,rfl,?_⟩
  have left := congrArg (fun xs : List ℕ => xs[i.val]?) p.vertex_items
  have ltL : i.val < (p.view .vertex).items.length := j.isLt
  have ltR : i.val < (pieceVertices o p.cell p.representative).length := (Fin.cast names.vertices.symm i).isLt
  rw [List.getElem?_eq_getElem ltL,List.getElem?_map,List.getElem?_eq_getElem ltR,Option.map_some] at left
  exact (Option.some.inj left).trans (congrArg Fin.val (names.vertexAt i))

theorem PieceNames.vertex_suffix_nodup
    (nodup : (pieceVertices o p.cell p.representative).Nodup) :
    ((p.view .vertex).boundary.map (LookupKind.vertex.project G)).Nodup := by
  change (p.boundary.map (LookupKind.vertex.project G)).Nodup
  rw [p.vertex_suffix]
  exact suffix_nodup nodup Fin.val_injective

theorem PieceNames.edge_suffix_nodup
    (nodup : (pieceEdges o p.cell p.representative).Nodup) :
    ((p.view .edge).boundary.map (LookupKind.edge.project G)).Nodup := by
  change (p.boundary.map (LookupKind.edge.project G)).Nodup
  rw [p.edge_suffix]
  exact suffix_nodup nodup Fin.val_injective

end DFlat.Ram.Peel
