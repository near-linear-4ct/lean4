import RamBoardRun

/-! Interpret the finite writes in the numbered filled rotation. -/
namespace DFlat.Ram.Board
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Tile Physical
variable {n e f : Nat} {G : Rotation n e f} {B : Tile.Board G} {o : B.Ordering}
  {drop : J f → Nat} (F : B.OrderedFilling o)

def kill (a : Fin B.edges.length) : Bool :=
  match F.ei.read a with
  | .inl _ => false
  | .inr (j,i) => decide (drop j = i+3)

theorem vertex_number_eq (i : Fin o.rings.length) {d : Nat}
    (inside : d < rim (B.kind (o.rings.get i)) ∨
      d = 5 ∧ hub (B.kind (o.rings.get i)) = true) :
    vertexNumber B o i d = (F.vi.key (B.vertex (o.rings.get i) d)).val := by
  rcases inside with h|⟨rfl,star⟩
  · have bound := (counts (B.kind (o.rings.get i))).2.1
    rw [vertexNumber,ite_eq_right (by omega),B.rim_vertex h,F.old_vertex_key]
  · rw [vertexNumber,ite_eq_left rfl,Tile.Board.vertex,ite_eq_left rfl,F.new_vertex_key i star]

theorem dart_number_eq (i : Fin o.rings.length) {d : Nat}
    (inside : d < span (B.kind (o.rings.get i))) :
    dartNumber B o i d = idx (Cut.code F.ei (B.atD (o.rings.get i) d)) := by
  unfold dartNumber Tile.Board.atD
  dsimp only
  split
  · simp [Cut.code,Tile.old,idx,F.old_edge_key]
  · rename_i notRim
    have good : number (B.kind (o.rings.get i)) d < added (B.kind (o.rings.get i)) := by
      unfold number span at *
      omega
    rw [idx,Cut.code,F.new_edge_key i good]

theorem old_number (a : Plane.Dart e) :
    idx (Cut.code F.ei (Tile.old a : Tile.A e f)) = idx a := by
  simp [idx,Cut.code,Tile.old,F.old_edge_key]

theorem step_written (i : Fin o.rings.length) {d : Nat}
    (inside : d < span (B.kind (o.rings.get i))) :
    ⟨221,idx (Cut.code F.ei (B.atD (o.rings.get i) d)),
      idx (F.result.step (Cut.code F.ei (B.atD (o.rings.get i) d)))⟩ ∈
    faceEdits B o drop i := by
  let j := o.rings.get i
  have h := B.locate_at inside
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨d,List.mem_range.mpr inside,?_⟩
  rw [dart_number_eq F i inside,dart_number_eq F i (Tile.edge _ _ inside).1,
    F.step_code h.2,B.next_at inside]

theorem extra_slot (i : Fin o.rings.length) {d : Nat}
    (b : Bool) :
    B.atD (o.rings.get i) (extra (B.kind (o.rings.get i)) d b) =
      (.inr (o.rings.get i,d),b) := by
  have h := extra_ok (B.kind (o.rings.get i)) d b
  rw [Tile.Board.atD,ite_eq_right (Nat.not_lt_of_ge h.1),h.2.2.1,h.2.2.2]

theorem tail_written (i : Fin o.rings.length) {d : Nat}
    (fit : d < added (B.kind (o.rings.get i))) (b : Bool) :
    let a := Cut.code F.ei ((.inr (o.rings.get i,d),b) : Tile.A e f)
    ⟨if b then 37 else 36,a.1.val,(F.result.tail a).val⟩ ∈ faceEdits B o drop i := by
  let j := o.rings.get i
  let k := B.kind j
  have inside := ((extra_ok k d b).2.1).mpr fit
  have tail := F.tail_code ((B.locate_at inside).2)
  rw [extra_slot i b] at tail
  dsimp only
  rw [tail,← extra_slot i b,B.tail_at inside]
  rw [extra_slot i b,← vertex_number_eq F i (Tile.edge _ _ inside).2.2.2.2.2.1]
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨d,List.mem_range.mpr fit,?_⟩
  have key : (F.ei.key (.inr (o.rings.get i,d))).val = B.edgeBase o i.val+d := F.new_edge_key i fit
  cases b
  · dsimp only [Cut.code,Prod.fst]
    rw [key]
    exact .head _
  · dsimp only [Cut.code,Prod.fst]
    rw [key]
    exact .tail _ (.head _)

theorem kill_written (i : Fin o.rings.length) {d : Nat}
    (fit : d < added (B.kind (o.rings.get i))) :
    let a := F.ei.key (.inr (o.rings.get i,d))
    ⟨640,a.val,(kill (drop:=drop) F a).toNat⟩ ∈ faceEdits B o drop i := by
  dsimp only
  rw [kill,F.ei.read_key _ ((B.mem_edges (.inr (o.rings.get i,d))).mpr fit),F.new_edge_key i fit]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨d,List.mem_range.mpr fit,by simp⟩)

theorem edit_meaning (i : Fin o.rings.length) {x : Edit} (hx : x ∈ faceEdits B o drop i) :
    (∃ a, x = ⟨221,idx a,idx (F.result.step a)⟩) ∨
    (∃ a, x = ⟨if a.2 then 37 else 36,a.1.val,(F.result.tail a).val⟩) ∨
    (∃ a, x = ⟨640,a.val,(kill (drop:=drop) F a).toNat⟩) := by
  rcases List.mem_append.mp hx with step|append
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp step
    have h := List.mem_range.mp hd
    refine .inl ⟨Cut.code F.ei (B.atD (o.rings.get i) d),?_⟩
    rw [dart_number_eq F i h,dart_number_eq F i (Tile.edge _ _ h).1,F.step_code (B.locate_at h).2,B.next_at h]
  · obtain ⟨d,hd,mem⟩ := List.mem_flatMap.mp append
    have good := List.mem_range.mp hd
    let j := o.rings.get i
    let k := B.kind j
    have ep (b : Bool) :
        let a := Cut.code F.ei ((.inr (j,d),b) : Tile.A e f)
        (F.result.tail a).val = vertexNumber B o i (fromV k (extra k d b)) := by
      have h := ((extra_ok k d b).2.1).mpr good
      dsimp only
      rw [← extra_slot i b,F.tail_code (B.locate_at h).2,B.tail_at h,
        vertex_number_eq F i (Tile.edge _ _ h).2.2.2.2.2.1]
    have key : (F.ei.key (.inr (j,d))).val = B.edgeBase o i.val+d := F.new_edge_key i good
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · refine .inr (.inl ⟨Cut.code F.ei (.inr (j,d),false),?_⟩)
      rw [ep false]
      simp only [Cut.code,Bool.false_eq_true,↓reduceIte,key,k,j]
    · refine .inr (.inl ⟨Cut.code F.ei (.inr (j,d),true),?_⟩)
      rw [ep true]
      simp only [Cut.code,↓reduceIte,key,k,j]
    · exact .inr (.inr ⟨F.ei.key (.inr (j,d)),by
        rw [kill,F.ei.read_key _ ((B.mem_edges (.inr (j,d))).mpr good),key]⟩)

end DFlat.Ram.Board
