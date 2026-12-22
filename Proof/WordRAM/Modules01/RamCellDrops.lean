import RamBoardPositions
import RamBoardMatch

namespace DFlat.Ram.Peel
open Plane Plane.Rotation Plane.Rotation.Laminar Plane.Tile

variable {n e f m k l : ℕ} {G : Rotation n e f} {H : Rotation m k l}
    {ds : List (List (Plane.Dart e))} {root : Fin (n+1)} {c : Part n ds}
    {cuts : ∀ i : Label ds, Cut G root i.val} {v : Fin (m+1) → Fin (n+1)}
    {keep : Fin e → Prop} {r : G.Restriction H v keep}
    {placement : Placement G c} {t : CellLayout placement r cuts} {q : Requests placement}
    {ids : List (Fin ds.length)}

theorem CellRows.drop_rows (rows : CellRows t q ids)
    (covers : ∀ i : Label ds, IncidentRing c i → ∃ a ∈ ids, ringAt ds a = i) :
    Board.DropRows t q rows.drop := by
  constructor
  · intro i y sel
    obtain ⟨a,ha,hit⟩ := covers i (q.valid i y sel).1
    obtain ⟨j,hj,equal⟩ := List.mem_iff_getElem.mp ha
    let ix : Fin ids.length := ⟨j,hj⟩
    have eq : ringAt ds (ids.get ix) = i := (congrArg (ringAt ds) equal).trans hit
    let face := rows.ordering.rings.get (Fin.cast rows.length.symm ix)
    have on : BoundaryFace r i.val (pieceSide c (cuts i)) face := by
      have faceAt := rows.onFace ix
      dsimp only at faceAt
      rwa [eq] at faceAt
    have atDrop := rows.dropAt ix
    dsimp only at atDrop
    rw [eq,sel] at atDrop
    obtain ⟨fan,lo,hi⟩ := (rows.dropValid face).resolve_left atDrop.1
    let d := rows.drop face-3
    have dEq : rows.drop face = d+3 := by dsimp [d]; omega
    have valid : d < added (t.board.kind face) := by
      rw [added,ite_eq_right (by simp [fan])]
      dsimp [d]
      omega
    exact ⟨face,d,on,valid,dEq,(show d+2 = rows.drop face-1 by omega) ▸ atDrop.2⟩
  · intro face d valid eq
    have present : face ∈ rows.ordering.rings := by
      by_contra h
      have zero := rows.elsewhere _ h
      omega
    obtain ⟨j,hj,atFace⟩ := List.mem_iff_getElem.mp present
    let ix : Fin ids.length := Fin.cast rows.length ⟨j,hj⟩
    let i := ringAt ds (ids.get ix)
    have eqFace : rows.ordering.rings.get (Fin.cast rows.length.symm ix) = face := atFace
    have on := rows.onFace ix
    have atDrop := rows.dropAt ix
    change BoundaryFace r i.val (pieceSide c (cuts i))
      (rows.ordering.rings.get (Fin.cast rows.length.symm ix)) at on
    dsimp only at atDrop
    rw [eqFace] at on atDrop
    change (match q.drop i with
      | none => rows.drop face = 0
      | some y => rows.drop face ≠ 0 ∧ v (H.tail ((t.board.poly face).dart (rows.drop face-1))) = y) at atDrop
    cases sel : q.drop i with
    | none =>
      rw [sel] at atDrop
      exact False.elim (by omega)
    | some y =>
      rw [sel] at atDrop
      exact ⟨i,y,sel,on,valid,eq,(show d+2 = rows.drop face-1 by omega) ▸ atDrop.2⟩

end DFlat.Ram.Peel
