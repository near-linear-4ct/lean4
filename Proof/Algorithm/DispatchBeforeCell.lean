import DispatchCells
import RamCellMenuRun
import RamParentMeta
import RamRingCommit
import RamPrepareFromBank

namespace DFlat.Ram.Recovery.DriverLoop
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Dispatch Plane Tile Physical Structure Peel Board Rotation.Laminar Recurrence.Tree
set_option maxRecDepth 5000

variable {n e f w cap floor : Nat} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {original v s : State} {q : Prepared G ds original} {bank : Bank n ds}

structure PendingCell (q : Prepared G ds original) (w cap : Nat) (bank : Bank n ds)
    (cuts : ∀ i : Label ds, Cut G q.ordered.root i.val) (j : Fin q.ordered.cellPostorder.length)
    (apart : Apart G ds) (s out : State) (tape : List Nat) where
  cellState : State
  cell : PreparedCell q w cuts (planOf bank) j cellState
  rim : CallRim cell
  F : cell.layout.board.OrderedFilling cell.rows.ordering
  boardState : State
  reduction : CellReduction cell F apart boardState
  saved : held cap
    (((tape ++ ringRegisters.map s.regs) ++ rimFrame rim.locals rim.names rim.kind) ++
      quotientFrame reduction.quotient (cell.layout.project F.toFilling cell.requests apart) (cell.m+1)) out
  arrays : ∀ a, a ≠ buf → out.arrs a = boardState.arrs a
  regs : ∀ r, r ≠ sp → r ≠ 94 → out.regs r = boardState.regs r

def frontCost : Nat := 2000000+6*Board.linearConstant

theorem ceiling_le (q : Prepared G ds original)
    (many : n+1 ≤ factor*ds.length) (few : ds.length ≤ n+1)
    (c : Part n ds) (hc : c ∈ q.ordered.cells) :
    ceiling q.ordered.domains.rim c ≤ 8*(n+1) := by
  have bounds := (q.ordered.decomposition.shrink many (ceiling q.ordered.domains.rim)
    (fun _ _ => Nat.le_refl _)).2.2.2
  exact (List.le_sum_of_mem (List.mem_map_of_mem hc)).trans (bounds.trans (by omega))

private theorem push_and_prepare (q : Prepared G ds original) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (low : ∀ l ∈ ds, ∀ x ∈ l.map G.tail, tri.graph.degree x ≤ 12)
    (j : Fin q.ordered.cellPostorder.length) (cursor : s.regs 793 = j.val)
    (complete : CompletedCells q.ordered w bank j.val v) (parent : PieceParentFrame original v)
    (groups : ChildGrouped q.ordered.tree v) {tape : List Nat}
    (view : Rebase.View ringLayout w floor v s) (hold : held cap tape s)
    (records : ∀ a p, ringLayout.slot a = some p → s.regs p.1+s.regs p.2 ≤ tape.length)
    (words : ∀ r ∈ ringRegisters, s.regs r < 2^w)
    (room : tape.length+100 ≤ cap) (capFit : cap+100 < 2^w)
    (fit : 2*(n+1)+3*e+5*ds.length+100 < 2^w) :
    ∃ u time, ∃ cell : PreparedCell q w (q.cuts tri obs free) (planOf bank) j u,
      Exec w (.seq (pushMeta ringRegisters) prepareInvocation) s u time ∧
      time ≤ 24000*(cell.e+cell.lookup.incidentIDs.length+1)+1811 ∧
      Nonempty (CallRim cell) ∧ held cap (tape ++ ringRegisters.map s.regs) u := by
  have length : ringRegisters.length ≤ 100 := by decide
  have safe (r : Reg) (h : r ∈ ringRegisters) : r ≠ sp ∧ s.regs r < 2^w :=
    ⟨fun eq => (show sp ∉ ringRegisters by decide) (eq ▸ h),words r h⟩
  obtain ⟨a,ka,saveMeta,fee,tapeA,mem,reg⟩ := ram_push_meta (w := w) ringRegisters hold
    (by omega) (by omega) safe
  let va := ringResumeState v a
  have restore (r : Reg) (h : r ∈ ringLayout.reserved) : a.regs r = s.regs r :=
    reg r (safe r (ring_reserved_mem r h)).1
  have viewA : Rebase.View ringLayout w floor va a :=
    ring_resume_view view (left := []) (by simpa using hold) tapeA restore records
  have arrA (a' : Arr) (ne : a' ≠ buf) : va.arrs a' = v.arrs a' := by
    by_cases h : a' ∈ ringTables
    · simp [va,ringResumeState,h]
    · have none : ringLayout.slot a' = none := by simp [ringLayout,parkedLayout,h]
      simpa [va,ringResumeState,h] using (mem a' ne).trans (view.ordinary a' ne none)
  have frame : PieceParentFrame original va := by
    refine ⟨fun i h => (arrA i (Nat.lt_trans (piece_parent_bound i h) (by decide : 636 < buf)).ne).trans
      (parent.1 i h),?_⟩
    intro r h
    have ne := (Nat.lt_trans (piece_register_bound r h) (by decide : 640 < sp)).ne
    exact (reg r ne).trans ((congrFun view.regs.symm r).trans (parent.2 r h))
  have groupsA := groups.transport (fun a _ high => arrA a ((high.trans_lt (by decide : 683 < buf))).ne)
  have safeStorage : ∀ a ∈ replyStorage, a ≠ buf := by decide
  have done := complete.transport (fun a h => arrA a (safeStorage a h))
  obtain ⟨valid,star,atBank⟩ := prior_requests q tri obs free apart j done
  obtain ⟨_,u,k,cell,go,feeCell,_,rim,arena⟩ := ram_prepare_invocation q tri obs free apart low j
    ((congrFun viewA.regs 793).trans ((reg 793 (by decide)).trans cursor))
    frame groupsA (planOf bank) valid star atBank fit viewA
  have pointer : u.regs sp = a.regs sp := go.regs_eq_of_not_mem_writtenRegs (by decide)
  have stk : held cap (tape ++ ringRegisters.map s.regs) u := by
    unfold held Stack.Holds at *
    rwa [arena,pointer]
  exact ⟨u,ka+k,cell,saveMeta.seq go,by omega,rim,stk⟩

private theorem rim_fits {a : State} {cuts : ∀ i : Label ds, Cut G q.ordered.root i.val}
    {j : Fin q.ordered.cellPostorder.length} {p : PreparedCell q w cuts (planOf bank) j a}
    (rim : CallRim p) (fit : 1000*(n+1)+200 < 2^w) :
    ∀ x ∈ rim.locals ++ rim.names ++ [rim.kind], x < 2^w := by
  by_cases nonroot : q.ordered.cellSlot j.val < ds.length
  · obtain ⟨i,zero,on,data,locals,names⟩ := rim.parent nonroot
    have cap : rim.kind = (p.layout.board.kind (p.rows.ordering.rings.get i)).val :=
      rim.atRim.code.symm.trans data.code
    have piece : p.m+1 ≤ n+1 := (piece_sizes p.restriction).1
    intro x hx
    rw [locals,names,cap] at hx
    simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with (left|right)|rfl
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp left
      exact (p.H.tail _).isLt.trans (by omega)
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp right
      exact (p.vertex _).isLt.trans (by omega)
    · exact (p.layout.board.kind _).isLt.trans (by omega)
  · obtain ⟨locals,names,kind⟩ := rim.root (Nat.le_of_not_gt nonroot)
    intro x hx
    simp [locals,names,kind] at hx
    subst x
    omega

theorem ram_cell_prefix (C : CellCommands) (rimCode : C.rim = snapshotOuterRim)
    (q : Prepared G ds original) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (low : ∀ l ∈ ds, ∀ x ∈ l.map G.tail, tri.graph.degree x ≤ 12)
    (many : n+1 ≤ factor*ds.length) (j : Fin q.ordered.cellPostorder.length) (cursor : s.regs 793 = j.val)
    (complete : CompletedCells q.ordered w bank j.val v) (parent : PieceParentFrame original v)
    (groups : ChildGrouped q.ordered.tree v) {tape : List Nat}
    (view : Rebase.View ringLayout w floor v s) (hold : held cap tape s)
    (records : ∀ a p, ringLayout.slot a = some p → s.regs p.1+s.regs p.2 ≤ tape.length)
    (words : ∀ r ∈ ringRegisters, s.regs r < 2^w)
    (room : tape.length+10000*(n+1) ≤ cap) (capFit : cap+100 < 2^w)
    (word : wordSize 22 (n+1) ≤ w) (fit : 1000*(n+1)+200 < 2^w) :
    ∃ (t : State) (time : Nat) (data : PendingCell q w cap bank (q.cuts tri obs free) j apart s t tape),
      Exec w C.prefix s t time ∧
      time ≤ frontCost*(ceiling q.ordered.domains.rim (q.ordered.cellPostorder.get j)+1) ∧
      t.regs 797 = s.regs 797 ∧ t.regs 600 = s.regs 600 := by
  have nonempty : ds ≠ [] := by rintro rfl; simp at many
  have nPos := tri.order
  have eBound := tri.size_exact
  have rings := CycleUnpack.cycle_count_le obs apart
  have metaRoom : tape.length+100 ≤ cap := by omega
  obtain ⟨a,ka,p,start,feeA,⟨rim⟩,heldA⟩ := push_and_prepare q tri obs free apart low j cursor
    complete parent groups view hold records words metaRoom capFit (by omega)
  let F := p.filling tri obs free apart nonempty
  have pSize := p.piece_size tri obs free apart
  have pEdges := p.edge_le tri obs free apart nonempty
  have pRing := p.incident_le tri obs free apart
  have rowCount := p.rows.length
  have smallP := (piece_sizes p.restriction).1
  have smallE := (piece_sizes p.restriction).2
  have wideP : wordSize 2 (p.m+1+p.rows.ordering.rings.length) ≤ w := by
    apply Nat.le_trans (wordSize_mono_left (by decide : 2 ≤ 4) _)
    exact (wordSize_four_le_twentyTwo_of_le_eight_mul (by omega)).trans word
  obtain ⟨b,kb,reduce,feeB,⟨red⟩,snap,bufB⟩ := ram_reduce_cell p F apart wideP (by omega) rim
  have heldB : held cap (tape ++ ringRegisters.map s.regs) b := by
    unfold held Stack.Holds at *
    rwa [bufB,reduce.regs_eq_of_not_mem_writtenRegs (r := sp) (by decide)]
  let top := ceiling q.ordered.domains.rim p.lookup.cell
  have capTop : top ≤ 8*(n+1) := ceiling_le q many rings _ p.lookup.cellMem
  have nb := p.layout.vertices_le_ceiling q.ordered.decomposition p.faces pSize p.childHub
  have pLe : p.m+1 ≤ top := by
    have bridge : p.m+1 ≤ p.layout.board.vertices.length := by
      simp only [Tile.Board.vertices,List.length_append,List.length_map,List.length_finRange]
      omega
    exact bridge.trans nb
  let M := p.layout.remaining F.toFilling p.requests-1+1
  have remain := p.remaining_le F.toFilling tri obs free apart
  have positive := (p.layout.matching F.toFilling p.requests apart).counts.2.2.1
  change 2 ≤ p.layout.remaining F.toFilling p.requests at positive
  have mLe : M ≤ top := by unfold M; omega
  have filledE : p.layout.board.edges.length ≤ p.e+5*p.rows.ordering.rings.length := by
    rw [← p.layout.board.edgeBase_end (o := p.rows.ordering)]
    exact p.layout.board.edge_size _
  have quotientE : red.edges ≤ 11*top := by
    have d := red.edgeBudget
    change red.edges ≤ p.layout.board.edges.length+3*M at d
    omega
  have zFit : M+(p.m+1)+20 < 2^w := by omega
  have saveRoom : ((tape ++ ringRegisters.map s.regs) ++ rimFrame rim.locals rim.names rim.kind ++
      quotientFrame red.quotient (p.layout.project F.toFilling p.requests apart) (p.m+1)).length ≤ cap := by
    have lr := rim.atRim.short
    have same := rim.atRim.same
    have ml : ringRegisters.length ≤ 100 := by decide
    simp only [List.length_append,List.length_map,rim_frame_length,quotient_frame_length]
    omega
  obtain ⟨t,kc,save,feeC,heldT,arr,reg⟩ := ram_save_cell_call (w := w)
    (p.layout.project F.toFilling p.requests apart) red.packed red.mapSize red.size red.map snap heldB
    (by simpa only [List.append_assoc] using saveRoom) capFit zFit (rim_fits rim fit)
  have total : ka+(kb+kc) ≤ frontCost*(top+1) := by
    have localCost : ka+kc ≤ 1100000*(top+1) := by
      change kc ≤ 180*(red.edges+(p.layout.board.vertices.length-1+1)+1)+500 at feeC
      omega
    have big := Nat.mul_le_mul_left (Board.linearConstant+150000)
      (show p.m+1+p.e+p.rows.ordering.rings.length+1 ≤ 6*(top+1) by omega)
    have height : kb ≤ (6*Board.linearConstant+900000)*(top+1) := by
      have pay := feeB.trans big
      rw [← Nat.mul_assoc,Nat.add_mul,Nat.mul_comm Board.linearConstant 6] at pay
      exact pay
    calc
      _ = (ka+kc)+kb := by omega
      _ ≤ 1100000*(top+1)+(6*Board.linearConstant+900000)*(top+1) :=
        Nat.add_le_add localCost height
      _ = _ := by rw [← Nat.add_mul]; simp [frontCost,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  have runPrefix : Exec w C.prefix s t (ka+(kb+kc)) := by
    unfold CellCommands.prefix
    rw [rimCode]
    exact start.seq (reduce.seq save)
  let data : PendingCell q w cap bank (q.cuts tri obs free) j apart s t tape :=
    ⟨a,p,rim,F,b,red,heldT,arr,reg⟩
  refine ⟨t,_,data,runPrefix,?_,?_,?_⟩
  · simpa only [top,p.cell] using total
  · exact runPrefix.regs_eq_of_not_mem_writtenRegs (by unfold CellCommands.prefix; rw [rimCode]; decide)
  · exact runPrefix.regs_eq_of_not_mem_writtenRegs (by unfold CellCommands.prefix; rw [rimCode]; decide)

end DFlat.Ram.Recovery.DriverLoop
