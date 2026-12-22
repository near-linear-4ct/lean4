import DFlat.Plane.CellFill
import DFlat.Plane.BoardBudget

/-! Charge a filled cell for its copy of the parent ring, its possible
outer apex, and the hub vertices of filled child pentagons. -/

namespace DFlat.Plane.Rotation.Laminar
open Classical Recurrence Recurrence.Tree Tile

variable {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {L : List (List (Dart e))} {root : Fin (n+1)} {D : Domains n L} {cs : List (Part n L)}
  {c : Part n L} {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}
  {cuts : ∀ i : Label L, Cut G root i.val} {r : G.Restriction H v keep}
  {p : Placement G c}

private theorem parent_ring_cost (d : Decomposition G L root D cs) (cuts : ∀ i : Label L, Cut G root i.val) :
    (parentRing D c).length = (tag D.rim c.key).copy := by
  cases key : c.key with
  | none => simp [parentRing,key,tag,Rim.copy]
  | some i =>
    rw [parentRing,key,tag]
    change (D.border i).length = (D.rim i).copy
    rw [d.boundary,List.length_map]
    have lo := (cuts i).cycle.length
    have hi := (cuts i).size
    have len : i.val.length = 3 ∨ i.val.length = 4 ∨ i.val.length = 5 := by omega
    rcases len with h | h | h
    · rw [(d.rim i).1.mpr h,h]; rfl
    · rw [(d.rim i).2.1.mpr h,h]; rfl
    · rw [(d.rim i).2.2.mpr h,h]; rfl

private theorem hub_rim : ∀ b : Kind, hub b = true → rim b = 4 ∨ rim b = 5 := by decide

namespace CellLayout

theorem vertices_le_ceiling (layout : CellLayout p r cuts) (decomp : Decomposition G L root D cs)
    (faces : CellFaces D c cuts r) (size : (piece D c).length = m+1)
    (childHub : ∀ i ∈ c.kids, hub (p.kind i) = true → i.val.length = 5) :
    layout.board.vertices.length ≤ ceiling D.rim c := by
  let charges : List (Bool × Label L) := c.key.toList.map (fun i => (true,i)) ++ c.kids.map (fun i => (false,i))
  let face (a : Bool × Label L) : Option (J l) :=
    if h : IncidentRing c a.2 then some (faces.exposed a.2 h).choose else none
  let weight (a : Bool × Label L) := if a.1 then (D.rim a.2).apex else (D.rim a.2).star
  have cover (j : J l) (isHub : hub (layout.board.kind j) = true) : ∃ a ∈ charges, face a = some j := by
    obtain ⟨i,incident,on,_,_⟩ := (layout.aligned j).resolve_left (fun old => by
      rw [old.2] at isHub
      exact Bool.false_ne_true isHub)
    have selected (b : Bool) : face (b,i) = some j := by
      change (if h : IncidentRing c i then some (faces.exposed i h).choose else none) = some j
      rw [dite_eq_left incident]
      exact congrArg some ((faces.exposed i incident).choose_spec.unique on)
    rcases incident with key | kid
    · exact ⟨(true,i),by simp [charges,key],selected true⟩
    · exact ⟨(false,i),List.mem_append_right _ (List.mem_map_of_mem kid),selected false⟩
  have positive (a : Bool × Label L) (mem : a ∈ charges) (j : J l) (selected : face a = some j)
      (isHub : hub (layout.board.kind j) = true) : 1 ≤ weight a := by
    obtain ⟨side,i⟩ := a
    have incident : IncidentRing c i := by
      by_cases present : IncidentRing c i
      · exact present
      · simp [face,present] at selected
    have eq : (faces.exposed i incident).choose = j := by simpa [face,incident] using selected
    have on : BoundaryFace r i.val (pieceSide c (cuts i)) j :=
      eq ▸ (faces.exposed i incident).choose_spec
    have kind := (layout.atRing faces on).1
    rw [kind] at isHub
    cases side
    · have kid : i ∈ c.kids := by
        rcases List.mem_append.mp mem with parent | child
        · obtain ⟨j,_,bad⟩ := List.mem_map.mp parent
          exact ((show true ≠ false by decide) (congrArg Prod.fst bad)).elim
        · obtain ⟨j,hj,same⟩ := List.mem_map.mp child
          have same' : j = i := congrArg Prod.snd same
          exact same' ▸ hj
      have five := (decomp.rim i).2.2.mpr (childHub i kid isHub)
      change 1 ≤ (D.rim i).star
      rw [five]
      decide
    · have rimSize := p.size i incident
      change 1 ≤ (D.rim i).apex
      rcases hub_rim (p.kind i) isHub with four | five
      · rw [(decomp.rim i).2.1.mpr (rimSize.symm.trans four)]; decide
      · rw [(decomp.rim i).2.2.mpr (rimSize.symm.trans five)]; decide
  have weightSum : (charges.map weight).sum = (tag D.rim c.key).apex + total Rim.star (c.kids.map D.rim) := by
    cases key : c.key <;> simp [charges,weight,key,tag,total,Rim.apex,List.map_map,Function.comp_def]
  have bound := layout.board.vertices_le_weight charges face weight cover positive
  rw [weightSum, ← size, piece_length, parent_ring_cost decomp cuts] at bound
  simpa only [ceiling,Nat.add_assoc] using bound

end CellLayout
end DFlat.Plane.Rotation.Laminar
