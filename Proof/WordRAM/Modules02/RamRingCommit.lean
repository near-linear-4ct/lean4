import RamCompleteCell
import RamFinishPrepared
import RamSchedule

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation Plane.Rotation.Laminar Plane.Rotation.Laminar.CellModes
  Physical Recurrence.Tree DFlat.Outside
set_option maxRecDepth 5000

def commitReply : Cmd := ringLayout.cmd saveReply
def finishParked : Cmd := ringLayout.cmd finishPrepared

variable {n e f w floor : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s a u phys : State} {q : Prepared G ds s} {bank : Bank n ds}

def emptyCellBank (n : ℕ) (ds : List (List (Plane.Dart e))) : Bank n ds :=
  fun _ => ⟨⟨0,0,none⟩,[]⟩

theorem CompletedCells.empty (o : Ordered G ds s) (bank : Bank n ds) (u : State) :
    CompletedCells o w bank 0 u := fun _ bad => (Nat.not_lt_zero _ bad).elim

theorem CompletedCells.transport {o : Ordered G ds s} {j : ℕ} {t : State}
    (done : CompletedCells o w bank j u)
    (keep : ∀ a ∈ replyStorage, t.arrs a = u.arrs a) :
    CompletedCells o w bank j t := by
  intro i hi
  obtain ⟨stored⟩ := done i hi
  exact ⟨stored.transport keep⟩

theorem CompletedCells.set_register {o : Ordered G ds s} {j : ℕ}
    (done : CompletedCells o w bank j u) (reg : Reg) (value : ℕ) :
    CompletedCells o w bank j (u.setReg reg value) :=
  done.transport (fun _ _ => rfl)

noncomputable def CompletedCells.returnReady {o : Ordered G ds s}
    (done : CompletedCells o w bank (ds.length+1) u)
    (parent : PieceReadFrame s u) (rings : u.regs 600 = ds.length)
    (root : u.regs 610 = o.tree.root.val) (cap : CellBankCapacity u (n+1) ds.length) :
    ReturnContext o w bank u :=
  returnContext (show CompletedCells o w bank o.cellPostorder.length u from o.cell_postorder_length.symm ▸ done)
    parent rings root cap

theorem ram_commit_reply (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    {j : Fin q.ordered.cellPostorder.length}
    {cuts : ∀ i : Label ds, Cut G q.ordered.root i.val}
    (cell : PreparedCell q w cuts (planOf bank) j a)
    (request : RingRequest (Fin (n+1))) (paint : List (Palette n))
    (menu : Disk.MenuAt phys cell.vertex request paint)
    (reply : Reply G q.ordered.domains cell.lookup.cell (planOf bank) request paint)
    (earlier : CompletedCells q.ordered w bank j.val u)
    (parent : ReplyTableFrame s u) (component : phys.regs 640 = cell.lookup.component.val)
    (order : phys.regs 650 = cell.m+1) (slot : phys.regs 689 = q.ordered.cellSlot j.val)
    (capacity : CellBankCapacity u (n+1) ds.length) (view : Rebase.View ringLayout w floor u phys)
    (fit : 10*(cell.m+1+paletteStride (n+1) ds.length)+100 < 2^w) :
    let bank' := storeAt bank (q.ordered.cellPostorder.get j).key ⟨request,paint⟩
    ∃ v t time, Exec w commitReply phys t time ∧ time ≤ 1800*(cell.m+2) ∧
      Rebase.View ringLayout w floor v t ∧ Rebase.Preserves ringLayout floor phys t ∧
      CompletedCells q.ordered w bank' (j.val+1) v ∧ CellBankCapacity v (n+1) ds.length ∧
      (∀ a : Arr, a < 685 ∨ 690 < a → v.arrs a = u.arrs a) ∧
      ∀ j ∉ saveReply.writtenRegs, t.regs j = phys.regs j := by
  dsimp only
  have eq : phys.arrs 695 = u.arrs 695 := view.ordinary 695 (by decide) (by decide)
  have logicalMenu : Disk.MenuAt u cell.vertex request paint :=
    ⟨(congrFun view.regs 695).trans menu.count,(congrFun view.regs 696).trans menu.kind,
      (congrFun view.regs 697).trans menu.start,(congrFun view.regs 698).trans menu.drop,
      fun j i => by rw [← eq]; exact menu.data j i⟩
  obtain ⟨v,ticks,run,tm,done,cap,keep⟩ := ram_complete_cell tri obs free apart cell request paint logicalMenu reply earlier
    parent ((congrFun view.regs 640).trans component) ((congrFun view.regs 650).trans order)
    ((congrFun view.regs 689).trans slot) capacity fit
  obtain ⟨t,time,translated,fee,last,preserved⟩ := view.exec save_reply_safe run
  exact ⟨v,t,time,translated,by omega,last,preserved,done,cap,keep,
    fun j h => (congrFun last.regs.symm j).trans ((run.regs_eq_of_not_mem_writtenRegs h).trans (congrFun view.regs j))⟩

theorem ram_finish_parked {o : Ordered G ds s} {base : State} (ctx : ReturnContext o w bank base)
    (tri : G.Triangulated) (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l)
    (apart : Apart G ds) (cuts : ∀ i : Label ds, Cut G o.root i.val)
    (view : Rebase.View ringLayout w floor base phys)
    (fit : 12*paletteStride (n+1) ds.length+2*e+100 < 2^w) :
    ∃ (t : State) (time : ℕ) (paint : Palette n), Exec w finishParked phys t time ∧
      Coloring G.H paint ∧ t.arrs 1 = List.ofFn (fun x => (paint x).val) ∧
      time ≤ 3*(fixedPaletteCost+400)*(n+1+ds.length+1) ∧ Rebase.Preserves ringLayout floor phys t := by
  obtain ⟨z,k,paint,run,good,words,tm⟩ := ram_finish_prepared ctx tri obs free apart cuts fit
  obtain ⟨t,time,translated,fee,last,kept⟩ := view.exec finish_prepared_safe run
  refine ⟨t,time,paint,translated,good,(last.ordinary 1 (by decide) (by decide)).trans words,?_,kept⟩
  have bound := Nat.mul_le_mul_left 3 tm
  rw [← Nat.mul_assoc] at bound
  exact fee.trans bound

def commitAndAdvance : Cmd :=
  .seq (ringLayout.cmd selectCell) (.seq commitReply
    (.seq (.assign 793 (.op .add (.reg 793) (.const 1))) (.assign 794 (.const 0))))

theorem ram_commit_and_advance (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    {j : Fin q.ordered.cellPostorder.length}
    {cuts : ∀ i : Label ds, Cut G q.ordered.root i.val}
    (cell : PreparedCell q w cuts (planOf bank) j a)
    (request : RingRequest (Fin (n+1))) (paint : List (Palette n))
    (menu : Disk.MenuAt phys cell.vertex request paint)
    (reply : Reply G q.ordered.domains cell.lookup.cell (planOf bank) request paint)
    (earlier : CompletedCells q.ordered w bank j.val u)
    (parent : PieceParentFrame s u) (groups : ChildGrouped q.ordered.tree u)
    (cursor : phys.regs 793 = j.val) (order : phys.regs 650 = cell.m+1)
    (capacity : CellBankCapacity u (n+1) ds.length) (view : Rebase.View ringLayout w floor u phys)
    (fit : 10*(cell.m+1+paletteStride (n+1) ds.length)+100 < 2^w) :
    let bank' := storeAt bank (q.ordered.cellPostorder.get j).key ⟨request,paint⟩
    ∃ v t time, Exec w commitAndAdvance phys t time ∧ time ≤ 1800*(cell.m+2)+48 ∧
      Rebase.View ringLayout w floor v t ∧ Rebase.Preserves ringLayout floor phys t ∧
      CompletedCells q.ordered w bank' (j.val+1) v ∧ CellBankCapacity v (n+1) ds.length ∧
      PieceParentFrame s v ∧ ChildGrouped q.ordered.tree v ∧ t.regs 793 = j.val+1 ∧ t.regs 794 = 0 := by
  dsimp only
  have jFit : j.val < ds.length+1 := (Fin.cast q.ordered.cell_postorder_length j).isLt
  have width : n+1+ds.length+20 < 2^w := by unfold paletteStride at fit; omega
  obtain ⟨b,ticks,select,tm,slot,key,arrs,regs⟩ := ram_select_cell (w:=w) q.ordered width
    ((congrFun view.regs 793).trans cursor) (by omega)
    ⟨parent.1 613 (by decide),parent.1 614 (by decide)⟩
    ((parent.2 600 (by decide)).trans q.ordered.rings.count)
    ((parent.2 610 (by decide)).trans q.ordered.memory.root)
  obtain ⟨b',kt,selectReal,tm',viewB,keptB⟩ := view.exec (by decide : ringLayout.safe selectCell) select
  have bStable (r : ℕ) (h : r ≠ 689) (h' : r ≠ 640) : b'.regs r = phys.regs r :=
    (congrFun viewB.regs.symm r).trans ((regs r h h').trans (congrFun view.regs r))
  have bMenu : Disk.MenuAt b' cell.vertex request paint :=
    ⟨(bStable 695 (by decide) (by decide)).trans menu.count,
      (bStable 696 (by decide) (by decide)).trans menu.kind,
      (bStable 697 (by decide) (by decide)).trans menu.start,
      (bStable 698 (by decide) (by decide)).trans menu.drop,
      fun j i => by rw [viewB.ordinary 695 (by decide) (by decide),arrs,← view.ordinary 695 (by decide) (by decide)]
                    exact menu.data j i⟩
  have bCap : CellBankCapacity b (n+1) ds.length :=
    ⟨(regs 691 (by decide) (by decide)).trans capacity.order,
      (regs 692 (by decide) (by decide)).trans capacity.ringCount,
      (regs 690 (by decide) (by decide)).trans capacity.width,
      fun x h => by rw [arrs]; exact capacity.rows x h,
      (congrArg (fun a => (a 690).length) arrs).trans capacity.bank⟩
  have bParent : PieceParentFrame s b :=
    ⟨fun x h => (congrFun arrs x).trans (parent.1 x h),fun x h =>
      (regs x (((piece_register_bound x h).trans (by decide : 640 < 689)).ne) (piece_register_bound x h).ne).trans (parent.2 x h)⟩
  have keyCorrect : q.ordered.cellLabel j.val = cell.lookup.component := by
    obtain ⟨z,hz,off,here⟩ := q.ordered.cellFor_label tri obs free apart j
    have zMem : z ∈ cell.lookup.cell.own := cell.cell.symm ▸ hz
    have same := q.ordered.decomposition.cell_iff_component tri obs free apart cell.lookup.cellMem cell.lookup.owns cell.lookup.off (v:=z)
    exact here.symm.trans (((q.ordered.labels.component _ _ cell.lookup.off off).mpr (same.mp ⟨zMem,off⟩)).symm)
  obtain ⟨c,c',time,run,tmCommit,viewC,keptC,done,capC,arrC,regC⟩ :=
    ram_commit_reply tri obs free apart cell request paint bMenu reply
      (earlier.transport (fun k _ => congrFun arrs k)) bParent.replyTables
      ((congrFun viewB.regs.symm 640).trans (key.trans (congrArg Fin.val keyCorrect)))
      ((bStable 650 (by decide) (by decide)).trans order)
      ((congrFun viewB.regs.symm 689).trans slot) bCap viewB fit
  let logicD := c.setReg 793 (j.val+1)
  let v := logicD.setReg 794 0
  have cAt : c'.regs 793 = j.val := (regC 793 (by decide)).trans ((bStable 793 (by decide) (by decide)).trans cursor)
  have inc : Exec w (.assign 793 (.op .add (.reg 793) (.const 1))) c logicD 4 :=
    .assign (LookupEval.add (LookupEval.reg ((congrFun viewC.regs 793).trans cAt) (by omega))
      (eval_const (by omega)) (by omega))
  have zero : Exec w (.assign 794 (.const 0)) logicD v 2 := exec_setc (by omega)
  obtain ⟨t,k,advance,tk,viewFinal,keptT⟩ := viewC.exec
    (by decide : ringLayout.safe (.seq (.assign 793 (.op .add (.reg 793) (.const 1))) (.assign 794 (.const 0))))
    (inc.seq zero)
  have stableReg (k : ℕ) (q : k ∈ pieceParentRegs) : c.regs k = u.regs k := by
    have write : k ∉ saveReply.writtenRegs := by
      simp only [pieceParentRegs,List.mem_cons,List.not_mem_nil,or_false] at q
      rcases q with rfl|rfl|rfl <;> decide
    exact (congrFun viewC.regs k).trans ((regC k write).trans ((bStable k
      (((piece_register_bound k q).trans (by decide : 640 < 689)).ne) (piece_register_bound k q).ne).trans
      (congrFun view.regs.symm k)))
  have vParent : PieceParentFrame s v :=
    ⟨fun k h => (arrC k (.inl ((piece_parent_bound k h).trans (by decide : 636 < 685)))).trans (bParent.1 k h),
      fun k h => by
        have n793 : k ≠ 793 := ((piece_register_bound k h).trans (by decide : 640 < 793)).ne
        have n794 : k ≠ 794 := ((piece_register_bound k h).trans (by decide : 640 < 794)).ne
        simpa [v,logicD,n793,n794] using (stableReg k h).trans (parent.2 k h)⟩
  have vGroups : ChildGrouped q.ordered.tree v := groups.transport (fun k lo hi =>
    (arrC k (.inl (hi.trans_lt (by decide : 683 < 685)))).trans (congrFun arrs k))
  refine ⟨v,t,kt+(time+k),selectReal.seq (run.seq advance),by omega,
    viewFinal,keptB.trans (keptC.trans keptT),(done.set_register 793 _).set_register 794 0,
    ⟨capC.order,capC.ringCount,capC.width,capC.rows,capC.bank⟩,vParent,vGroups,?_,?_⟩
  · exact (congrFun viewFinal.regs.symm 793).trans (by simp [v,logicD])
  · exact (congrFun viewFinal.regs.symm 794).trans (by simp [v])

def finishCellFrame : Cmd :=
  .seq finishParked (.seq (Dispatch.discard 798) (.assign Dispatch.phase (.const 1)))

private theorem finish_control {j : ℕ} (above : 794 ≤ j) : j ∉ finishPrepared.writtenRegs := by
  have n (r : ℕ) (low : r < 794) : j ≠ r := by omega
  have selectWrites : selectReverseCell.writtenRegs ⊆ {793,689,640} := by decide
  have seedWrites : (seedBoundarySelect returnOutput).writtenRegs ⊆ {662,665,673,676,677,695} := by decide
  have pasteWrites : (pasteCellColors returnOutput).writtenRegs ⊆ {94,685} := by decide
  have rootWrites : (finishRootCell returnOutput).writtenRegs ⊆ {94,680,681,682,683,684,685,687,689} := by decide
  have finalWrites : (writeArray 691 1 (.read returnOutput (.reg 94))).writtenRegs ⊆ {94} := by decide
  have avoidSelect : j ∉ selectReverseCell.writtenRegs := fun h => by
    simpa [n 793 (by decide),n 689 (by decide),n 640 (by decide)] using selectWrites h
  have avoidSeed : j ∉ (seedBoundarySelect returnOutput).writtenRegs := fun h => by
    simpa [n 662 (by decide),n 665 (by decide),n 673 (by decide),n 676 (by decide),n 677 (by decide),n 695 (by decide)] using seedWrites h
  have avoidPaste : j ∉ (pasteCellColors returnOutput).writtenRegs := fun h => by
    simpa [n 94 (by decide),n 685 (by decide)] using pasteWrites h
  have avoidRoot : j ∉ (finishRootCell returnOutput).writtenRegs := fun h => by
    simpa [n 94 (by decide),n 680 (by decide),n 681 (by decide),n 682 (by decide),n 683 (by decide),
      n 684 (by decide),n 685 (by decide),n 687 (by decide),n 689 (by decide)] using rootWrites h
  have avoidCopy : j ∉ (writeArray 691 1 (.read returnOutput (.reg 94))).writtenRegs := fun h => by
    simpa [n 94 (by decide)] using finalWrites h
  have avoidChoice : j ∉ fixedPalette.writtenRegs :=
    fixed_palette_writes (show j < 680 ∨ 684 < j by omega)
  simp [finishPrepared,finishRing,reverseSweep,reverseCell,finishNonrootCell,seedPasteCell,forUp,
    Cmd.writtenRegs,avoidSelect,avoidSeed,avoidPaste,avoidRoot,avoidCopy,avoidChoice,
    n 792 (by decide),n 687 (by decide),n 689 (by decide)]

theorem ram_finish_cell_frame {o : Ordered G ds s} (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (cuts : ∀ i : Label ds, Cut G o.root i.val)
    (done : CompletedCells o w bank (ds.length+1) u)
    (parent : PieceReadFrame s u) (rings : u.regs 600 = ds.length)
    (root : u.regs 610 = o.tree.root.val) (capacity : CellBankCapacity u (n+1) ds.length)
    {cap : ℕ} {old own : List Nat} (view : Rebase.View ringLayout w old.length u phys)
    (hold : Dispatch.held cap (old++own) phys) (anchor : phys.regs 798 = old.length)
    (fit : 12*paletteStride (n+1) ds.length+2*e+100 < 2^w) (space : cap+100 < 2^w) :
    ∃ t time, Exec w finishCellFrame phys t time ∧
      time ≤ 3*(fixedPaletteCost+400)*(n+1+ds.length+1)+4 ∧
      Dispatch.Colored ⟨n,e,f,G⟩ t ∧ t.regs Dispatch.phase = 1 ∧ Dispatch.held cap old t := by
  let ctx := done.returnReady parent rings root capacity
  obtain ⟨z,k,paint,run,proper,words,tm⟩ := ram_finish_prepared ctx tri obs free apart cuts fit
  obtain ⟨a,kt,translated,fee,last,kept⟩ := view.exec finish_prepared_safe run
  have stable (j : ℕ) (above : 794 ≤ j) : a.regs j = phys.regs j :=
    (congrFun last.regs.symm j).trans ((run.regs_eq_of_not_mem_writtenRegs (finish_control above)).trans (congrFun view.regs j))
  obtain ⟨fresh,_,holdA⟩ := kept.held_after (by decide) hold (stable Dispatch.sp (by decide))
  let b := a.setReg Dispatch.sp old.length
  let t := b.setReg Dispatch.phase 1
  obtain ⟨drop,holdB⟩ := Dispatch.ram_discard (w:=w) holdA ((stable 798 (by decide)).trans anchor) (by omega)
  have mark : Exec w (.assign Dispatch.phase (.const 1)) b t 2 := exec_setc (by omega)
  have cost := Nat.mul_le_mul_left 3 tm
  rw [← Nat.mul_assoc] at cost
  refine ⟨t,kt+(2+2),translated.seq (drop.seq mark),by omega,⟨paint,?_,proper⟩,by simp [t],?_⟩
  · exact (last.ordinary 1 (by decide) (by decide)).trans words
  · exact ⟨holdB.1,(State.setReg_regs_ne _ _ (show Dispatch.sp ≠ Dispatch.phase by decide)).trans holdB.2.1,holdB.2.2⟩

theorem wordSize_four_le_twentyTwo_of_le_eight_mul {parent remaining : ℕ} (small : remaining ≤ 8*parent) :
    wordSize 4 remaining ≤ wordSize 22 parent := by
  have product : remaining+2 ≤ 8*(parent+2) := by omega
  have large : remaining+2 < 2^(3+(Nat.log 2 (parent+2)+1)) := by
    rw [Nat.pow_add]
    exact product.trans_lt (Nat.mul_lt_mul_of_pos_left (lt_two_pow_log_succ parent) (by decide))
  have log := (Nat.log_lt_iff_lt_pow (by decide) (show remaining+2 ≠ 0 by omega)).mpr large
  unfold wordSize
  omega

end DFlat.Ram.Peel
