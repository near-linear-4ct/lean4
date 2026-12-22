import RamBankAdvance
import RamCellPrepare

namespace DFlat.Ram.Peel
open GraphMinor.Compute Plane Plane.Rotation Plane.Rotation.Laminar Plane.Rotation.Laminar.CellModes

variable {n e f w : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s u : State} {q : Prepared G ds s} {bank : Bank n ds}

theorem Ordered.child_precedes (o : Ordered G ds s) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (j : Fin o.cellPostorder.length) (i : Label ds) (kid : i ∈ (o.cellPostorder.get j).kids) :
    ∃ k : Fin o.cellPostorder.length, k.val < j.val ∧ (o.cellPostorder.get k).key = some i := by
  obtain ⟨c,hc,key⟩ := o.decomposition.child_cell_exists i
  have mem := (o.cell_postorder_perm apart).mem_iff.mpr hc
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp mem
  let a : Fin o.cellPostorder.length := ⟨k,hk⟩
  have label : (o.cellPostorder.get a).key = some i :=
    (congrArg (fun c : Part n ds => c.key) eq).trans key
  refine ⟨a,?_,label⟩
  by_cases same : a = j
  · have bad : i ∈ c.kids := by
      have id : o.cellPostorder.get j = c := (congrArg o.cellPostorder.get same).symm.trans eq
      exact id ▸ kid
    exact False.elim (o.decomposition.no_self hc ⟨i,bad,key⟩)
  · by_contra! later
    have lt : j.val < k := lt_of_le_of_ne later (fun h => same (Fin.ext h.symm))
    exact (List.pairwise_iff_getElem.mp (o.cell_postorder_pairs tri obs free apart)
      j.val k j.isLt hk lt i kid) label

theorem Ordered.cell_slot_of_key (o : Ordered G ds s) (apart : Apart G ds)
    (j : Fin o.cellPostorder.length) (i : Fin ds.length) (key : (o.cellPostorder.get j).key = some (ringAt ds i)) :
    o.cellSlot j.val = i.val := by
  have lt : o.cellSlot j.val < ds.length := by
    by_contra! h
    have eq := (o.cell_slot_key j).2 h
    rw [eq] at key
    contradiction
  have same := Option.some.inj (((o.cell_slot_key j).1 lt).symm.trans key)
  exact congrArg Fin.val (o.ring_id_injective apart same)

theorem prior_requests (q : Prepared G ds s) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (j : Fin q.ordered.cellPostorder.length) (done : CompletedCells q.ordered w bank j.val u) :
    (∀ i ∈ (q.ordered.cellPostorder.get j).kids, ((planOf bank) i).Valid G i.val) ∧
    (∀ i ∈ (q.ordered.cellPostorder.get j).kids, Tile.hub ((planOf bank) i).kind = true → i.val.length = 5) ∧
    ∀ i : Fin ds.length, ringAt ds i ∈ (q.ordered.cellPostorder.get j).kids → RequestAt (planOf bank) u i := by
  have menu (i : Label ds) (kid : i ∈ (q.ordered.cellPostorder.get j).kids) :
      (planOf bank i).Valid G i.val ∧ (Tile.hub (planOf bank i).kind = true → i.val.length = 5) := by
    obtain ⟨k,prior,key⟩ := q.ordered.child_precedes tri obs free apart j i kid
    obtain ⟨saved⟩ := done k prior
    have eq : saved.lookup.cell.key = some i := (congrArg (fun c => c.key) saved.cell).trans key
    have good : Menu G i.val (LocalPaint G q.ordered.domains saved.lookup.cell (planOf bank))
        (planOf bank i) (bank (some i)).saved := by simpa [record,Reply,eq,planOf] using saved.record
    exact ⟨good.valid,good.star⟩
  refine ⟨fun i h => (menu i h).1,fun i h => (menu i h).2,?_⟩
  intro i kid
  obtain ⟨k,prior,key⟩ := q.ordered.child_precedes tri obs free apart j (ringAt ds i) kid
  obtain ⟨saved⟩ := done k prior
  have index := q.ordered.cell_slot_of_key apart k i key
  have eq : saved.lookup.cell.key = some (ringAt ds i) := (congrArg (fun c => c.key) saved.cell).trans key
  have data := saved.request
  rw [index,eq] at data
  exact ⟨data.kind,data.start,data.drop⟩

end DFlat.Ram.Peel
