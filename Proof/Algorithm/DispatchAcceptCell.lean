import DispatchBeforeCell
import RamAcceptCell
import RamCellCharges

namespace DFlat.Ram.Recovery.DriverLoop
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Tile Physical Dispatch Peel Board
  DFlat.Outside Rotation.Laminar CellModes Recurrence.Tree DFlat.Structure
set_option maxRecDepth 5000

variable {n e f w cap : Nat} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {origin v before out s : State} {q : Prepared G ds origin} {bank : Bank n ds}

theorem ram_accept_pending (C : CellCommands) (menuCode : C.menu = Disk.cellMenu)
    (saveCode : C.save = saveReply)
    (tri : G.Triangulated) (obs : ∀ l ∈ ds, G.Obstructing l)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    {cuts : ∀ i : Label ds, Cut G q.ordered.root i.val}
    {j : Fin q.ordered.cellPostorder.length} {old own : List Nat}
    (pending : PendingCell q w cap bank cuts j apart before out (old++own))
    (paint : Fin (pending.cell.layout.remaining pending.F.toFilling pending.cell.requests-1+1) → Color)
    (answer : ∀ x, (s.arrs 1)[x.val]? = some (paint x).val)
    (proper : pending.cell.layout.Solution pending.F.toFilling pending.cell.requests
      (paint ∘ pending.cell.layout.project pending.F.toFilling pending.cell.requests apart))
    (earlier : CompletedCells q.ordered w bank j.val v)
    (parent : PieceParentFrame origin v) (groups : ChildGrouped q.ordered.tree v)
    (capacity : CellBankCapacity v (n+1) ds.length) (cursor : before.regs 793 = j.val)
    (view : Rebase.View ringLayout w old.length v before) (heldBefore : held cap (old++own) before)
    (inside : ∀ a p, ringLayout.slot a = some p → before.regs p.1+before.regs p.2 ≤ (old++own).length)
    (metadata : ∀ r ∈ ringRegisters, before.regs r < 2^w)
    (resumed : held cap (let p := pending.cell; let rim := pending.rim
      ((((old++own) ++ ringRegisters.map before.regs) ++ rimFrame rim.locals rim.names rim.kind) ++
        quotientFrame pending.reduction.quotient
          (p.layout.project pending.F.toFilling p.requests apart) (p.m+1))) s)
    (many : n+1 ≤ factor*ds.length) (space : cap+100 < 2^w)
    (word : wordSize 22 (n+1) ≤ w) (fit : 1000*(n+1)+200 < 2^w) :
    ∃ (v' t : State) (time : ℕ) (bank' : Bank n ds) (fresh : List Nat),
      Exec w C.accept s t time ∧
      time ≤ (15*acceptCost)*(ceiling q.ordered.domains.rim (q.ordered.cellPostorder.get j)+1) ∧
      CompletedCells q.ordered w bank' (j.val+1) v' ∧ CellBankCapacity v' (n+1) ds.length ∧
      PieceParentFrame origin v' ∧ ChildGrouped q.ordered.tree v' ∧
      Rebase.View ringLayout w old.length v' t ∧ held cap (old++fresh) t ∧ fresh.length = own.length ∧
      (∀ a p, ringLayout.slot a = some p → t.regs p.1+t.regs p.2 ≤ (old++fresh).length) ∧
      (∀ r ∈ ringRegisters, r ≠ 793 → t.regs r = before.regs r) ∧ t.regs 793 = j.val+1 ∧ t.regs 794 = 0 := by
  let p := pending.cell
  let F := pending.F
  let red := pending.reduction
  let M := p.layout.remaining F.toFilling p.requests-1+1
  let top := ceiling q.ordered.domains.rim p.lookup.cell
  have charged := p.vertex_charge tri obs free apart
  have rings := CycleUnpack.cycle_count_le obs apart
  have topBound : top ≤ 8*(n+1) := ceiling_le q many rings _ p.lookup.cellMem
  have positive := (p.layout.matching F.toFilling p.requests apart).counts.2.2.1
  change 2 ≤ p.layout.remaining F.toFilling p.requests at positive
  have rem := p.remaining_le F.toFilling tri obs free apart
  have mLe : M ≤ top := by unfold M top; omega
  have boardLe : p.layout.board.vertices.length ≤ top :=
    p.layout.vertices_le_ceiling q.ordered.decomposition p.faces (p.piece_size tri obs free apart) p.childHub
  have nonempty : ds ≠ [] := by rintro rfl; simp at many
  have edges := p.edge_le tri obs free apart nonempty
  have incidents := p.incident_le tri obs free apart
  have rowCount := p.rows.length
  have filledE : p.layout.board.edges.length ≤ p.e+5*p.rows.ordering.rings.length := by
    rw [← p.layout.board.edgeBase_end (o := p.rows.ordering)]
    exact p.layout.board.edge_size _
  have quotientE : red.edges ≤ 11*top := by
    have d := red.edgeBudget
    change red.edges ≤ p.layout.board.edges.length+3*M at d
    change p.m+1 ≤ top at charged
    omega
  have width : wordSize 4 M ≤ w :=
    (wordSize_four_le_twentyTwo_of_le_eight_mul (mLe.trans topBound)).trans word
  have menuFit : 10*(p.layout.board.vertices.length-1+1+M+(n+1))+100 < 2^w := by omega
  have saveFit : 10*(p.m+1+paletteStride (n+1) ds.length)+100 < 2^w := by
    unfold paletteStride
    change p.m+1 ≤ top at charged
    omega
  obtain ⟨v',t,time,bank',fresh,run,tm,done,capDone,par,gp,newView,stack,len,windows,regs,atJ,status⟩ :=
    ram_accept_cell tri obs free apart p F pending.rim red paint answer proper earlier parent groups capacity cursor
      view heldBefore inside metadata resumed space (pending.rim.fits (show n+1+(p.m+1)+10 < 2^w by
        change p.m+1 ≤ top at charged
        omega))
      (show M+(p.m+1)+20 < 2^w by change p.m+1 ≤ top at charged; omega) width menuFit saveFit
  have steps : p.m+1+M+red.edges+(p.layout.board.vertices.length-1+1)+1 ≤ 15*(top+1) := by
    change p.m+1 ≤ top at charged
    omega
  refine ⟨v',t,time,bank',fresh,?_,?_,done,capDone,par,gp,newView,stack,len,windows,regs,atJ,status⟩
  · simpa [acceptCell,CellCommands.accept,commitAndAdvance,commitReply,advanceCell,menuCode,saveCode,ringStatus] using run
  · have le := tm.trans (Nat.mul_le_mul_left acceptCost steps)
    rw [← Nat.mul_assoc,Nat.mul_comm acceptCost 15] at le
    change time ≤ (15*acceptCost)*(top+1) at le
    have eq : top = ceiling q.ordered.domains.rim (q.ordered.cellPostorder.get j) :=
      congrArg (ceiling q.ordered.domains.rim) pending.cell.cell
    exact le.trans_eq (congrArg (fun b => 15*acceptCost*(b+1)) eq)

theorem ram_finish_pending_ring (C : CellCommands) (pasteCode : C.paste = finishPrepared)
    (tri : G.Triangulated) (obs : ∀ l ∈ ds, G.Obstructing l)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (cuts : ∀ i : Label ds, Cut G q.ordered.root i.val)
    (done : CompletedCells q.ordered w bank (ds.length+1) v)
    (parent : PieceParentFrame origin v) (capacity : CellBankCapacity v (n+1) ds.length)
    {old own : List Nat} (view : Rebase.View ringLayout w old.length v s)
    (stack : held cap (old++own) s) (anchor : s.regs 798 = old.length)
    (space : cap+100 < 2^w) (fit : 1000*(n+1)+200 < 2^w) :
    ∃ t time, Exec w C.finish s t time ∧ CallAnswer ⟨⟨n,e,f,G⟩,cap,old⟩ t ∧
      time ≤ 3*(fixedPaletteCost+400)*(n+1+ds.length+1)+4 := by
  have rings := CycleUnpack.cycle_count_le obs apart
  have edges := tri.size_exact
  have diskFit : 12*paletteStride (n+1) ds.length+2*e+100 < 2^w := by
    unfold paletteStride
    omega
  obtain ⟨t,time,run,tm,answer,status,held⟩ := ram_finish_cell_frame tri obs free apart cuts done parent.readFrame
    ((parent.2 600 (by decide)).trans q.ordered.rings.count)
    ((parent.2 610 (by decide)).trans q.ordered.memory.root)
    capacity view stack anchor diskFit space
  exact ⟨t,time,by simpa [CellCommands.finish,pasteCode,finishCellFrame,finishParked,markReturned] using run,
    ⟨answer,status,held⟩,tm⟩

noncomputable def PendingCell.callTape {cuts : ∀ i : Label ds, Cut G q.ordered.root i.val}
    {j : Fin q.ordered.cellPostorder.length} {apart : Apart G ds} {tape : List Nat}
    (pending : PendingCell q w cap bank cuts j apart before out tape) : List Nat :=
  (((tape ++ ringRegisters.map before.regs) ++ rimFrame pending.rim.locals pending.rim.names pending.rim.kind) ++
    quotientFrame pending.reduction.quotient
      (pending.cell.layout.project pending.F.toFilling pending.cell.requests apart) (pending.cell.m+1))

def smallSolveCost (limit : ℕ) : ℕ := 120*4^limit+3*limit+200

theorem small_limit_fit {w N M : ℕ} (size : 4 ≤ N) (bounded : M ≤ 8*N)
    (width : wordSize 33 N ≤ w) : smallLimit+4*M+30 < 2^w := by
  have number : smallLimit+100 ≤ 6^32 := by decide +kernel
  have coefficient := number.trans (Nat.pow_le_pow_left (show 6 ≤ N+2 by omega) 32)
  have scaled := Nat.mul_le_mul_right (N+2) coefficient
  rw [Nat.add_mul,← Nat.pow_succ] at scaled
  change smallLimit*(N+2)+100*(N+2) ≤ (N+2)^33 at scaled
  have keep : smallLimit ≤ smallLimit*(N+2) := Nat.le_mul_of_pos_right _ (by omega)
  exact (show smallLimit+4*M+30 ≤ (N+2)^33 by omega).trans_lt
    ((pow_lt_two_pow_wordSize (by decide : 1 ≤ 33) N).trans_le
      (Nat.pow_le_pow_right (by decide) width))

theorem ram_solve_pending_small (tri : G.Triangulated) (obs : ∀ l ∈ ds, G.Obstructing l)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    {cuts : ∀ i : Label ds, Cut G q.ordered.root i.val} {j : Fin q.ordered.cellPostorder.length} {tape : List Nat}
    (pending : PendingCell q w cap bank cuts j apart before out tape)
    (existsColor : ∀ {m e f : ℕ} {R : Rotation m e f}, R.Triangulated → ∃ paint, Coloring R.H paint)
    (limit : ℕ) (small : pending.cell.layout.remaining pending.F.toFilling pending.cell.requests-1+1 ≤ limit)
    (fit : limit+4*(pending.cell.layout.remaining pending.F.toFilling pending.cell.requests-1+1)+30 < 2^w) :
    ∃ (t : State) (time : ℕ)
      (paint : Fin (pending.cell.layout.remaining pending.F.toFilling pending.cell.requests-1+1) → Color),
      Exec w (solveBounded limit) out t time ∧
      time ≤ smallSolveCost limit*(ceiling q.ordered.domains.rim (q.ordered.cellPostorder.get j)+1) ∧
      (∀ x, (t.arrs 1)[x.val]? = some (paint x).val) ∧
      pending.cell.layout.Solution pending.F.toFilling pending.cell.requests
        (paint ∘ pending.cell.layout.project pending.F.toFilling pending.cell.requests apart) ∧
      held cap pending.callTape t := by
  let p := pending.cell
  let F := pending.F
  let red := pending.reduction
  let M := p.layout.remaining F.toFilling p.requests-1+1
  let top := ceiling q.ordered.domains.rim (q.ordered.cellPostorder.get j)
  have order : out.regs 30 = M := (pending.regs 30 (by decide) (by decide)).trans red.order
  have positive := (p.layout.matching F.toFilling p.requests apart).counts.2.2.1
  change 2 ≤ p.layout.remaining F.toFilling p.requests at positive
  have remain := p.remaining_le F.toFilling tri obs free apart
  have eq : M = pending.cell.layout.remaining pending.F.toFilling pending.cell.requests :=
    Nat.sub_add_cancel (by omega)
  change M ≤ limit at small
  change limit+4*M+30 < 2^w at fit
  have bound : M ≤ top := eq.le.trans (remain.trans_eq (congrArg (ceiling q.ordered.domains.rim) p.cell))
  rcases red.result with ⟨tiny,paint,identity,solution⟩ | ⟨e,f,R,ready,_,_,ends,_,_,solution⟩
  · have mTiny : M ≤ 3 := eq.le.trans tiny
    obtain ⟨t,time,run,tm,colors,arrs,regs⟩ :=
      ram_solve_tiny (w:=w) (limit:=limit) order mTiny (by omega)
    have saved : held cap pending.callTape t := by
      have old := pending.saved
      exact ⟨(congrArg List.length (arrs buf (by decide))).trans old.1,
        (regs sp (by decide)).trans old.2.1,(congrArg (fun xs : List ℕ => xs.take pending.callTape.length)
          (arrs buf (by decide))).trans old.2.2⟩
    refine ⟨t,time,paint,run,?_,fun x => (colors x).trans (congrArg some (identity x).symm),solution,saved⟩
    exact tm.trans ((show 123 ≤ smallSolveCost limit by unfold smallSolveCost; omega).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  · have large := ready.order
    have size := ready.size_exact
    have endsOut : Endpoints out R :=
      ⟨(pending.regs 37 (by decide) (by decide)).trans ends.1,fun d => by
        rw [pending.arrays _ (by cases d.2 <;> decide)]
        exact ends.2 d⟩
    obtain ⟨t,time,run,tm,⟨paint,values,proper⟩,arrs,regs⟩ :=
      ram_solve_bounded (w:=w) order large small endsOut (existsColor ready) (by
        change e = 3*M-6 at size
        omega)
    have saved : held cap pending.callTape t := by
      have old := pending.saved
      exact ⟨(congrArg List.length (arrs buf (by decide))).trans old.1,
        (regs sp (by decide) (by decide)).trans old.2.1,
        (congrArg (fun xs : List ℕ => xs.take pending.callTape.length) (arrs buf (by decide))).trans old.2.2⟩
    refine ⟨t,time,paint,run,?_,?_,solution paint proper,saved⟩
    · have height : M+e+1 ≤ 4*(top+1) := by change e = 3*M-6 at size; omega
      have k := (Nat.mul_le_mul_right (4^limit) (Nat.mul_le_mul_left 30 height)).trans_eq
        (show 30*(4*(top+1))*4^limit = (120*4^limit)*(top+1) by ring)
      have slack : 3*limit+4 ≤ (3*limit+200)*(top+1) :=
        (show 3*limit+4 ≤ 3*limit+200 by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      change time ≤ smallSolveCost limit*(top+1)
      change time ≤ 30*(M+e+1)*4^limit+3*limit+4 at tm
      unfold smallSolveCost
      rw [Nat.add_assoc,Nat.add_mul]
      rw [Nat.add_assoc] at tm
      exact tm.trans (Nat.add_le_add k slack)
    · intro x
      rw [show t.arrs 1 = List.ofFn (fun y => (paint y).val) from values,List.getElem?_ofFn,dite_eq_left x.isLt]

theorem PendingCell.ready_child (apart : Apart G ds)
    {cuts : ∀ i : Label ds, Cut G q.ordered.root i.val} {j : Fin q.ordered.cellPostorder.length} {tape : List Nat}
    (pending : PendingCell q w cap bank cuts j apart before out tape)
    (width slots : Nat)
    (strict : pending.cell.layout.remaining pending.F.toFilling pending.cell.requests-1+1 < n+1)
    (large : 4 ≤ pending.cell.layout.remaining pending.F.toFilling pending.cell.requests-1+1)
    (room : pending.callTape.length+1+slots*(2*factor*(pending.cell.layout.remaining pending.F.toFilling pending.cell.requests-1+1)) ≤ cap)
    (capFit : cap+100 < 2^w)
    (word : wordSize width (pending.cell.layout.remaining pending.F.toFilling pending.cell.requests-1+1) ≤ w)
    (suspendRoom : pending.callTape.length < cap) :
    ∃ (child : Query) (t : State), Exec w suspendCell out t 11 ∧ CallReady width slots w child t ∧
      child.input.n+1 = pending.cell.layout.remaining pending.F.toFilling pending.cell.requests-1+1 ∧
      child.input.n+1 < n+1 ∧ child.caller = pending.callTape ++ [1] ∧ child.cap = cap ∧
      t.regs ringStatus = 1 ∧
      (∀ returned, CallAnswer child returned →
        ∃ paint : Fin (pending.cell.layout.remaining pending.F.toFilling pending.cell.requests-1+1) → Color,
          (∀ x, (returned.arrs 1)[x.val]? = some (paint x).val) ∧
          pending.cell.layout.Solution pending.F.toFilling pending.cell.requests
            (paint ∘ pending.cell.layout.project pending.F.toFilling pending.cell.requests apart)) := by
  let p := pending.cell
  let F := pending.F
  let z := p.layout.remaining F.toFilling p.requests-1
  have red := pending.reduction
  rcases red.result with ⟨tiny,_⟩ | ⟨e,f,R,tri,_,_,ends,arrs,degrees,solution⟩
  · have positive : 4 ≤ p.layout.remaining F.toFilling p.requests-1+1 := large
    omega
  · obtain ⟨a,push,heldA,arrA,regsA⟩ := push_tag (w:=w) true
      (show held cap pending.callTape out from pending.saved) suspendRoom (by omega)
    let b := a.setReg Dispatch.phase 0
    let t := b.setReg ringStatus 1
    have reset : Exec w (.assign Dispatch.phase (.const 0)) a b 2 := exec_setc (by omega)
    have pause : Exec w (.assign ringStatus (.const 1)) b t 2 := exec_setc (by omega)
    have run : Exec w suspendCell out t 11 := push.seq (reset.seq pause)
    have stack : held cap (pending.callTape++[1]) t := by
      simpa [held,Stack.Holds,t,b,show sp ≠ Dispatch.phase by decide,show sp ≠ ringStatus by decide] using heldA
    have phase : t.regs Dispatch.phase = 0 := by simp [t,b,show Dispatch.phase ≠ ringStatus by decide]
    have mem : ∀ j : Arr, j ≠ buf → t.arrs j = out.arrs j := arrA
    have regs (j : Reg) (h : j ≠ sp) (hp : j ≠ Dispatch.phase) (hs : j ≠ ringStatus) :
        t.regs j = out.regs j := by simpa [t,b,hp,hs] using regsA j h
    let child : Query := ⟨⟨z,e,f,R⟩,cap,pending.callTape++[1]⟩
    have allArrs (a : Arr) (h : a ≠ buf) : t.arrs a = pending.boardState.arrs a :=
      (mem a h).trans (pending.arrays a h)
    have allRegs (r : Reg) (h₁ : r ≠ sp) (h₂ : r ≠ 94) (h₃ : r ≠ Dispatch.phase) (h₄ : r ≠ ringStatus) :
        t.regs r = pending.boardState.regs r :=
      (regs r h₁ h₃ h₄).trans (pending.regs r h₁ h₂)
    have order : t.regs 30 = z+1 := (allRegs 30 (by decide) (by decide) (by decide) (by decide)).trans red.order
    have endpoints : Endpoints t R := ⟨(allRegs 37 (by decide) (by decide) (by decide) (by decide)).trans ends.1,
      fun d => by rw [allArrs _ (by cases d.2 <;> decide)]; exact ends.2 d⟩
    have rotation : Arrays t R := fun d => by
      rw [allArrs 220 (by decide),allArrs 221 (by decide)]
      exact arrs d
    have degree : Degrees t R := fun x => by rw [allArrs 223 (by decide)]; exact degrees x
    have stackSpace : child.caller.length+slots*(2*factor*(child.input.n+1)) ≤ child.cap := by
      simpa [child,z,List.length_append,List.length_cons,List.length_nil] using room
    refine ⟨child,t,run,⟨tri,⟨order,endpoints,rotation,degree⟩,phase,stack,capFit,word,stackSpace⟩,
      rfl,strict,rfl,rfl,by simp [t],?_⟩
    intro returned res
    obtain ⟨paint,colors,proper⟩ := res.1
    refine ⟨paint,?_,solution paint proper⟩
    intro x
    rw [show returned.arrs 1 = List.ofFn (fun i => (paint i).val) from colors,
      List.getElem?_ofFn,dite_eq_left x.isLt]

end DFlat.Ram.Recovery.DriverLoop
