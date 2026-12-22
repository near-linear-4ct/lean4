import RamBankAdvance
import RamCellMenu

namespace DFlat.Ram.Peel
open GraphMinor.Compute Plane Plane.Rotation Plane.Rotation.Laminar Plane.Rotation.Laminar.CellModes
  Recurrence.Tree

variable {n e f w : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s a u : State} {q : Prepared G ds s} {bank : Bank n ds}

theorem ram_complete_cell (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    {j : Fin q.ordered.cellPostorder.length}
    {cuts : ∀ i : Label ds, Cut G q.ordered.root i.val}
    (cell : PreparedCell q w cuts (planOf bank) j a)
    (request : RingRequest (Fin (n+1))) (paint : List (Palette n))
    (menu : Disk.MenuAt u cell.vertex request paint)
    (reply : Reply G q.ordered.domains cell.lookup.cell (planOf bank) request paint)
    (earlier : CompletedCells q.ordered w bank j.val u)
    (parent : ReplyTableFrame s u) (component : u.regs 640 = cell.lookup.component.val)
    (order : u.regs 650 = cell.m+1) (slot : u.regs 689 = q.ordered.cellSlot j.val)
    (capacity : CellBankCapacity u (n+1) ds.length)
    (fit : 10*(cell.m+1+paletteStride (n+1) ds.length)+100 < 2^w) :
    let bank' := storeAt bank (q.ordered.cellPostorder.get j).key ⟨request,paint⟩
    ∃ t time, Exec w saveReply u t time ∧ time ≤ 600*(cell.m+2) ∧
      CompletedCells q.ordered w bank' (j.val+1) t ∧ CellBankCapacity t (n+1) ds.length ∧
      ∀ a : Arr, a < 685 ∨ 690 < a → t.arrs a = u.arrs a := by
  classical
  let entry : Entry n := ⟨request,paint⟩
  let p := cell.lookup
  let bank' := storeAt bank (q.ordered.cellPostorder.get j).key entry
  have key : (q.ordered.cellPostorder.get j).key = p.cell.key := by rw [cell.cell]
  have recordAt : bank' p.cell.key = entry := by
    change storeAt bank (q.ordered.cellPostorder.get j).key entry p.cell.key = entry
    rw [storeAt,key,ite_eq_left rfl]
  have same (i : Label ds) (hi : i ∈ p.cell.kids) : planOf bank i = planOf bank' i := by
    have no : p.cell.key ≠ some i := fun eq => q.ordered.decomposition.no_self p.cellMem ⟨i,hi,eq⟩
    change (bank (some i)).plan = (storeAt bank (q.ordered.cellPostorder.get j).key entry (some i)).plan
    rw [storeAt,key,ite_eq_right no.symm]
  have replyNew : record G q.ordered.domains p.cell bank' (bank' p.cell.key) := by
    rw [recordAt]
    exact reply_replan reply same
  have label : p.component = q.ordered.cellLabel j.val := by
    obtain ⟨z,hz,off,whereAt⟩ := q.ordered.cellFor_label tri obs free apart j
    have ownZ : z ∈ p.cell.own := by rw [cell.cell]; exact hz
    have conn := q.ordered.decomposition.cell_iff_component tri obs free apart p.cellMem p.owns p.off (v:=z)
    exact ((q.ordered.labels.component p.representative z p.off off).mpr (conn.mp ⟨ownZ,off⟩)).trans whereAt
  obtain ⟨t,time,stored,run,tm,cap,keep,other,colors⟩ :=
    ram_store_reply cell.names j cell.cell label bank' replyNew parent component order capacity slot
      (by rw [recordAt]; exact menu.count) (by rw [recordAt]; exact menu.kind)
      (by rw [recordAt]; exact menu.start) (by rw [recordAt]; exact menu.drop)
      (by rw [recordAt]; exact menu.data) fit
  have preserved : ∀ i : Fin q.ordered.cellPostorder.length, i.val < j.val →
      ∀ old : StoredCell q.ordered w bank i u, Nonempty (StoredCell q.ordered w bank i t) := by
    intro i hi old
    exact preserve_stored_cell old (fun eq => hi.ne (congrArg Fin.val eq)) cell.cell label _ other colors
  exact ⟨t,time,run,tm,advance_completed_cells tri obs free apart j earlier entry bank' rfl stored preserved,cap,keep⟩

end DFlat.Ram.Peel
