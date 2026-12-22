import RamBoardMeaning
import RamBoardSeed

/-! Read the completed endpoint and face-step arrays. -/
namespace DFlat.Ram.Board
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Tile Physical Classical
variable {n e f : Nat} {G : Rotation n e f} {B : Tile.Board G} {o : B.Ordering}
  {drop : J f → Nat} {s t : State} (F : B.OrderedFilling o)

def allEdits (B : Tile.Board G) (o : B.Ordering) (drop : J f → Nat) : List Edit :=
  entered B o drop o.rings.length

theorem allEdits_mem (i : Fin o.rings.length) {x : Edit} (h : x ∈ faceEdits B o drop i) :
    x ∈ allEdits B o drop := by
  unfold allEdits entered
  rw [List.take_of_length_le (by simp)]
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,h⟩

private theorem take_row {j : J f} (covered : j ∈ o.rings) :
    ∃ i : Fin o.rings.length, o.rings.get i = j := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp covered
  exact ⟨⟨i,hi⟩,eq⟩

private theorem step_edit (z : Plane.Dart B.edges.length)
    (on : (B.locate (Cut.arc F.ei z)).1 ∈ o.rings) :
    (⟨221,idx z,idx (F.result.step z)⟩ : Edit) ∈ allEdits B o drop := by
  let a := Cut.arc F.ei z
  obtain ⟨i,face⟩ := take_row on
  have loc := B.slot a ((B.mem_edges _).mp (Cut.arc_valid _ _))
  have p : (B.locate a).2 < span (B.kind (o.rings.get i)) := face.symm ▸ loc.1
  have eq : B.atD (o.rings.get i) (B.locate a).2 = a := face.symm ▸ loc.2
  have cell := step_written (drop:=drop) F i p
  rw [eq,Cut.code_arc] at cell
  exact allEdits_mem i cell

private theorem nonempty_row {j : J f} {a : Nat} (inside : a < added (B.kind j)) :
    ∃ i : Fin o.rings.length, o.rings.get i = j := by
  refine take_row (o.covered j fun eq => ?_)
  simp [eq,added,hub,rim] at inside

private theorem tail_edit (z : Plane.Dart B.edges.length) {j : J f} {a : Nat}
    (new : F.ei.read z.1 = .inr (j,a)) (inside : a < added (B.kind j)) :
    (⟨if z.2 then 37 else 36,z.1.val,(F.result.tail z).val⟩ : Edit) ∈ allEdits B o drop := by
  obtain ⟨i,face⟩ := nonempty_row (o:=o) inside
  have cell := tail_written (drop:=drop) F i (face.symm ▸ inside) z.2
  have code : Cut.code F.ei ((.inr (o.rings.get i,a),z.2) : Tile.A e f) = z := by
    rw [face,← new]
    exact Cut.code_arc F.ei z
  dsimp only at cell
  rw [code] at cell
  exact allEdits_mem i cell

private theorem mask_edit (z : Fin B.edges.length) {j : J f} {a : Nat}
    (new : F.ei.read z = .inr (j,a)) (inside : a < added (B.kind j)) :
    (⟨640,z.val,(kill (drop:=drop) F z).toNat⟩ : Edit) ∈ allEdits B o drop := by
  obtain ⟨i,face⟩ := nonempty_row (o:=o) inside
  have cell := kill_written (drop:=drop) F i (face.symm ▸ inside)
  dsimp only at cell
  rw [face,← new,F.ei.key_read] at cell
  exact allEdits_mem i cell

private theorem entries_agree {x : Edit} (h : x ∈ allEdits B o drop) :
    (∃ a, x = ⟨221,idx a,idx (F.result.step a)⟩) ∨
    (∃ a, x = ⟨if a.2 then 37 else 36,a.1.val,(F.result.tail a).val⟩) ∨
    (∃ a, x = ⟨640,a.val,(kill (drop:=drop) F a).toNat⟩) := by
  obtain ⟨i,_,hx⟩ := List.mem_flatMap.mp h
  exact edit_meaning F i hx

private theorem agree_step {x : Edit} (hx : x ∈ allEdits B o drop) (p : Plane.Dart B.edges.length)
    (a : x.array = 221) (i : x.index = idx p) :
    x.value = idx (F.result.step p) := by
  rcases entries_agree F hx with ⟨q,rfl⟩|⟨q,rfl⟩|⟨q,rfl⟩
  · rw [Physical.Add.code_injective i]
  · cases sign : q.2 <;> simp [sign] at a
  · cases a

private theorem same_endpoint (a b : Plane.Dart B.edges.length)
    (addr : (if a.2 then 37 else 36) = (if b.2 then 37 else 36))
    (index : a.1.val = b.1.val) : a = b := by
  apply Prod.ext (Fin.ext index)
  cases sa : a.2 <;> cases sb : b.2 <;> simp_all

private theorem agree_tail {x : Edit} (hx : x ∈ allEdits B o drop) (p : Plane.Dart B.edges.length)
    (a : x.array = (if p.2 then 37 else 36)) (i : x.index = p.1.val) :
    x.value = (F.result.tail p).val := by
  rcases entries_agree F hx with ⟨q,rfl⟩|⟨q,rfl⟩|⟨q,rfl⟩
  · cases sign : p.2 <;> simp [sign] at a
  · rw [same_endpoint q p a i]
  · cases sign : p.2 <;> simp [sign] at a

private theorem agree_mask {x : Edit} (hx : x ∈ allEdits B o drop) (p : Fin B.edges.length)
    (a : x.array = 640) (i : x.index = p.val) :
    x.value = (kill (drop:=drop) F p).toNat := by
  rcases entries_agree F hx with ⟨q,rfl⟩|⟨q,rfl⟩|⟨q,rfl⟩
  · cases a
  · cases sign : q.2 <;> simp [sign] at a
  · rw [Fin.ext i]

theorem final_tables (seeded : Seeded s t o drop) :
    let u := applyEdits t (allEdits B o drop)
    (∀ d : Plane.Dart B.edges.length,
      (u.arrs (if d.2 then 37 else 36))[d.1.val]? = some (F.result.tail d).val) ∧
    (∀ d : Plane.Dart B.edges.length, (u.arrs 221)[idx d]? = some (idx (F.result.step d))) ∧
    (∀ i : Fin B.edges.length, (u.arrs 640)[i.val]? = some (kill (drop:=drop) F i).toNat) := by
  have bound : B.edges.length ≤ edgeCapacity e o.rings.length := by
    rw [← B.edgeBase_end (o:=o)]
    exact B.edge_size _
  have writeOrKeep (a : Arr) (i value : Nat) (room : i < (t.arrs a).length)
      (agree : ∀ x ∈ allEdits B o drop, x.array = a → x.index = i → x.value = value)
      (backup : (∀ x ∈ allEdits B o drop, x.array ≠ a ∨ x.index ≠ i) →
        (t.arrs a)[i]? = some value) :
      ((applyEdits t (allEdits B o drop)).arrs a)[i]? = some value := by
    by_cases written : ∃ x ∈ allEdits B o drop, x.array = a ∧ x.index = i
    · exact edits_written _ _ _ _ _ room written agree
    · have no (x) (hx : x ∈ allEdits B o drop) : x.array ≠ a ∨ x.index ≠ i := by
        by_cases atA : x.array = a
        · exact .inr (fun atI => written ⟨x,hx,atA,atI⟩)
        · exact .inl atA
      exact (edits_cell _ _ _ _ no).trans (backup no)
  refine ⟨?_,?_,?_⟩
  · intro d
    refine writeOrKeep _ _ _ ?_ (fun x hx => agree_tail F hx d) ?_
    · rw [seeded.room _ (by cases d.2 <;> simp)]
      exact d.1.isLt.trans_le bound
    · intro no
      cases code : F.ei.read d.1 with
      | inl i =>
        let a : Plane.Dart e := (i,d.2)
        have old : Cut.arc F.ei d = Tile.old a := by simp [Cut.arc,Tile.old,a,code]
        have key : (Cut.code F.ei (Tile.old a)).1.val = i.val := F.old_edge_key i
        rw [← old,Cut.code_arc] at key
        have tail : F.result.tail d = F.vi.key (.inl (G.tail a)) := by
          rw [← F.vi.key_read (F.result.tail d),F.tails,old,B.tail_old]
        rw [tail,F.old_vertex_key,key]
        exact seeded.oldEnds a
      | inr p =>
        rcases p with ⟨j,i⟩
        have h := F.ei.valid d.1
        rw [code] at h
        have written := tail_edit (drop:=drop) F d code ((B.mem_edges _).mp h)
        exact ((no _ written).elim (fun bad => bad rfl) (fun bad => bad rfl)).elim
  · intro d
    refine writeOrKeep _ _ _ ?_ (fun x hx => agree_step F hx d) ?_
    · rw [seeded.dartRoom]
      have := Physical.Add.bound d
      omega
    · intro no
      have outside : (B.locate (Cut.arc F.ei d)).1 ∉ o.rings := by
        intro on
        have h := step_edit (drop:=drop) F d on
        exact (no _ h).elim (fun bad => bad rfl) (fun bad => bad rfl)
      have kzero : B.kind (B.locate (Cut.arc F.ei d)).1 = 0 :=
        Classical.byContradiction (fun nz => outside (o.covered _ nz))
      cases code : F.ei.read d.1 with
      | inl i =>
        let a : Plane.Dart e := (i,d.2)
        have old : Cut.arc F.ei d = Tile.old a := by simp [Cut.arc,Tile.old,a,code]
        have name := old_number F a
        rw [← old,Cut.code_arc] at name
        have face : (B.locate (Cut.arc F.ei d)).1 = G.face a := by rw [old,B.locate_old]
        have nxt := F.step_code (a:=Tile.old a) trivial
        rw [Tile.Board.OrderedFilling.triangle_next (B:=B) (G.face a) (face ▸ kzero) rfl,
          ← old,Cut.code_arc] at nxt
        rw [name,nxt,old_number F]
        exact seeded.oldSteps a
      | inr p =>
        rcases p with ⟨j,i⟩
        have good := F.ei.valid d.1
        rw [code] at good
        have atFace : (B.locate (Cut.arc F.ei d)).1 = j := by
          change (B.locate (F.ei.read d.1,d.2)).1 = j
          rw [code]
          rfl
        have h : i < added (B.kind j) := (B.mem_edges _).mp good
        rw [atFace] at kzero
        simp [kzero,added,hub,rim] at h
  · intro d
    refine writeOrKeep _ _ _ ?_ (fun x hx => agree_mask F hx d) ?_
    · rw [seeded.room _ (.inr (.inr rfl))]
      exact d.isLt.trans_le bound
    · intro no
      cases code : F.ei.read d with
      | inl i =>
        have key := F.old_edge_key i
        rw [← code,F.ei.key_read] at key
        rw [kill,code,key]
        exact seeded.unmarked _ (by have := i.isLt; unfold edgeCapacity; omega)
      | inr p =>
        rcases p with ⟨j,i⟩
        have h := F.ei.valid d
        rw [code] at h
        have written := mask_edit (drop:=drop) F d code ((B.mem_edges _).mp h)
        exact ((no _ written).elim (fun bad => bad rfl) (fun bad => bad rfl)).elim

end DFlat.Ram.Board
