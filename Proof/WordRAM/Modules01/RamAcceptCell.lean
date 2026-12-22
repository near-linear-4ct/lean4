import RamCellMenuRun
import RamParentMeta
import RamRingCommit

/-! Resume a cell, use the returned coloring, and publish the reply into
the still-parked parent before advancing the postorder cursor. -/
namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation.Laminar
  Plane.Rotation.Laminar.CellModes DFlat.Outside Physical Dispatch
set_option maxRecDepth 5000

noncomputable def acceptCell : Cmd :=
  .seq Board.restoreCellCall (.seq Disk.cellMenu (.seq (popMeta ringRegisters) commitAndAdvance))

noncomputable def acceptCost : ℕ := menuCost+10000

private theorem commit_keep_parent (r : Reg) (mem : r ∈ ringRegisters) (cursor : r ≠ 793) :
    r ∉ commitAndAdvance.writtenRegs := by
  have subset : commitAndAdvance.writtenRegs ∩ ringRegisters.toFinset ⊆ ({793} : Finset Reg) := by decide
  intro h
  have bad := subset (Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr mem⟩)
  exact cursor (Finset.mem_singleton.mp bad)

variable {n e f w cap : ℕ} {G : Plane.Rotation n e f}
    {ds : List (List (Plane.Dart e))} {origin v before a reduced s : State}
    {q : Prepared G ds origin} {bank : Bank n ds}

theorem CallRim.fits {j : Fin q.ordered.cellPostorder.length}
    {cuts : ∀ i : Label ds, Cut G q.ordered.root i.val}
    {p : PreparedCell q w cuts (planOf bank) j a} (rim : CallRim p)
    (fit : n+1+(p.m+1)+10 < 2^w) :
    ∀ x ∈ rim.locals ++ rim.names ++ [rim.kind], x < 2^w := by
  by_cases h : q.ordered.cellSlot j.val < ds.length
  · obtain ⟨i,_,_,snap,localEq,nameEq⟩ := rim.parent h
    have kindEq : rim.kind = (p.layout.board.kind (p.rows.ordering.rings.get i)).val :=
      rim.atRim.code.symm.trans snap.code
    intro x mem
    rw [localEq,nameEq,kindEq] at mem
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with (storedLoc | names) | kind
    · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp storedLoc
      exact (p.H.tail _).isLt.trans (by omega)
    · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp names
      exact (p.vertex _).isLt.trans (by omega)
    · rw [kind]
      exact (p.layout.board.kind (p.rows.ordering.rings.get i)).isLt.trans (by omega)
  · obtain ⟨localEq,nameEq,kindEq⟩ := rim.root (Nat.le_of_not_gt h)
    intro x mem
    simp [localEq,nameEq,kindEq] at mem
    rw [mem]
    omega

theorem ram_accept_cell (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    {j : Fin q.ordered.cellPostorder.length} {cuts : ∀ i : Label ds, Cut G q.ordered.root i.val}
    (p : PreparedCell q w cuts (planOf bank) j a)
    (F : p.layout.board.OrderedFilling p.rows.ordering)
    (rim : CallRim p) (red : CellReduction p F apart reduced)
    (paint : Fin (p.layout.remaining F.toFilling p.requests-1+1) → Color)
    (answer : ∀ x, (s.arrs 1)[x.val]? = some (paint x).val)
    (proper : p.layout.Solution F.toFilling p.requests (paint ∘ p.layout.project F.toFilling p.requests apart))
    (earlier : CompletedCells q.ordered w bank j.val v)
    (parent : PieceParentFrame origin v) (groups : ChildGrouped q.ordered.tree v)
    (capacity : CellBankCapacity v (n+1) ds.length) (cursor : before.regs 793 = j.val)
    {old own : List Nat}
    (view : Rebase.View ringLayout w old.length v before)
    (heldBefore : held cap (old++own) before)
    (inside : ∀ a p, ringLayout.slot a = some p → before.regs p.1+before.regs p.2 ≤ (old++own).length)
    (metadata : ∀ r ∈ ringRegisters, before.regs r < 2^w)
    (resumed : held cap ((((old++own) ++ ringRegisters.map before.regs) ++ Board.rimFrame rim.locals rim.names rim.kind) ++
      Board.quotientFrame red.quotient (p.layout.project F.toFilling p.requests apart) (p.m+1)) s)
    (space : cap+100 < 2^w)
    (rimFit : ∀ x ∈ rim.locals ++ rim.names ++ [rim.kind], x < 2^w)
    (restoreFit : (p.layout.remaining F.toFilling p.requests-1+1)+(p.m+1)+20 < 2^w)
    (word : wordSize 4 (p.layout.remaining F.toFilling p.requests-1+1) ≤ w)
    (menuFit : 10*(p.layout.board.vertices.length-1+1+(p.layout.remaining F.toFilling p.requests-1+1)+(n+1))+100 < 2^w)
    (saveFit : 10*(p.m+1+paletteStride (n+1) ds.length)+100 < 2^w) :
    ∃ (v' t : State) (time : ℕ) (bank' : Bank n ds) (fresh : List Nat),
      Exec w acceptCell s t time ∧
      time ≤ acceptCost*(p.m+1+(p.layout.remaining F.toFilling p.requests-1+1)+red.edges+
        (p.layout.board.vertices.length-1+1)+1) ∧
      CompletedCells q.ordered w bank' (j.val+1) v' ∧ CellBankCapacity v' (n+1) ds.length ∧
      PieceParentFrame origin v' ∧ ChildGrouped q.ordered.tree v' ∧
      Rebase.View ringLayout w old.length v' t ∧ held cap (old++fresh) t ∧ fresh.length = own.length ∧
      (∀ a p, ringLayout.slot a = some p → t.regs p.1+t.regs p.2 ≤ (old++fresh).length) ∧
      (∀ r ∈ ringRegisters, r ≠ 793 → t.regs r = before.regs r) ∧
      t.regs 793 = j.val+1 ∧ t.regs 794 = 0 := by
  let tape := old++own
  let parentWords := ringRegisters.map before.regs
  let map := p.layout.project F.toFilling p.requests apart
  obtain ⟨u,restore,run,tmRestore,stack,order,sizeEnds,size,_,keys,Rim,arrs⟩ :=
    Board.ram_restore_cell_call (w:=w) map resumed rim.atRim.same rim.atRim.short space restoreFit rimFit
  have returned (x : Fin (p.layout.remaining F.toFilling p.requests-1+1)) :
      (u.arrs 1)[x.val]? = some (paint x).val := by
    rw [arrs 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact answer x
  obtain ⟨m,km,menu,tmMenu,out⟩ := ram_cell_menu p F apart rim Rim red order size sizeEnds keys paint returned proper word menuFit
  obtain ⟨⟨new⟩,localSize,sameSp,sameBuf⟩ := out
  have still : held cap (tape++parentWords) m :=
    ⟨(congrArg List.length sameBuf).trans stack.1,sameSp.trans stack.2.1,by rw [sameBuf]; exact stack.2.2⟩
  obtain ⟨r,metaTime,pop,tmPop,ready,arrKeep,regKeep,other⟩ :=
    ram_pop_parent_meta (w:=w) before still metadata (by omega)
  let logical := ringResumeState v r
  have prior : held cap (tape++[]) before := by simpa [tape] using heldBefore
  have later : held cap (tape++[]) r := by simpa using ready
  have viewR : Rebase.View ringLayout w old.length logical r :=
    ring_resume_view view prior later (fun j h => regKeep j (ring_reserved_mem _ h)) inside
  have listed (x : Arr) (h : x ∈ ringTables) : logical.arrs x = v.arrs x := by simp [logical,ringResumeState,h]
  have parentR : PieceParentFrame origin logical := by
    refine ⟨fun x h => (listed x ?_).trans (parent.1 x h),fun r h => ?_⟩
    · simp only [pieceParentArrays,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · have mem : r ∈ ringRegisters := by
        simp only [pieceParentRegs,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl <;> decide
      exact (regKeep r mem).trans ((congrFun view.regs.symm r).trans (parent.2 r h))
  have groupsR : ChildGrouped q.ordered.tree logical := groups.transport (fun x a b => by
    change (680 : ℕ) ≤ x at a
    change (x : ℕ) ≤ 683 at b
    interval_cases x <;> exact listed _ (by decide))
  have capR : CellBankCapacity logical (n+1) ds.length := by
    have atReg (x : Reg) (h : x ∈ ringRegisters) : logical.regs x = v.regs x :=
      (regKeep x h).trans (congrFun view.regs.symm x)
    refine ⟨(atReg 691 (by decide)).trans capacity.order,(atReg 692 (by decide)).trans capacity.ringCount,
      (atReg 690 (by decide)).trans capacity.width,?_,?_⟩
    · intro x h
      have mem : x ∈ ringTables := by simp [requestSlots] at h; rcases h with rfl|rfl|rfl|rfl <;> decide
      rw [listed x mem]
      exact capacity.rows x h
    · rw [listed 690 (by decide)]
      exact capacity.bank
  have priorDone : CompletedCells q.ordered w bank j.val logical :=
    earlier.transport (fun x h => by
      apply listed
      simp only [replyStorage,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> decide)
  have menuR : Disk.MenuAt r p.vertex new.plan new.palettes := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact (other 695 (by decide) (by decide)).trans new.data.count
    · exact (other 696 (by decide) (by decide)).trans new.data.kind
    · exact (other 697 (by decide) (by decide)).trans new.data.start
    · exact (other 698 (by decide) (by decide)).trans new.data.drop
    · intro j i; rw [arrKeep]; exact new.data.data j i
  obtain ⟨v',t,k,commit,tmCommit,viewT,kept,done,capT,parT,groupsT,cursorT,statusT⟩ :=
    ram_commit_and_advance tri obs free apart p new.plan new.palettes menuR new.reply priorDone
      parentR groupsR ((regKeep 793 (by decide)).trans cursor)
      ((other 650 (by decide) (by decide)).trans localSize) capR viewR saveFit
  have sp : t.regs Dispatch.sp = r.regs Dispatch.sp := commit.regs_eq_of_not_mem_writtenRegs (by decide)
  obtain ⟨fresh,lenFresh,holdT⟩ := kept.held_after (by decide) ready sp
  have invariant (x : Reg) (h : x ∈ ringRegisters) (notCursor : x ≠ 793) :
      t.regs x = before.regs x :=
    (commit.regs_eq_of_not_mem_writtenRegs (commit_keep_parent x h notCursor)).trans (regKeep x h)
  have budget :
      restore+(km+(metaTime+k)) ≤ acceptCost*(p.m+1+(p.layout.remaining F.toFilling p.requests-1+1)+red.edges+
        (p.layout.board.vertices.length-1+1)+1) := by
    let bound := p.m+1+(p.layout.remaining F.toFilling p.requests-1+1)+red.edges+(p.layout.board.vertices.length-1+1)+1
    have m := Nat.mul_le_mul_left menuCost (show p.m+1+(p.layout.remaining F.toFilling p.requests-1+1)+1 ≤ bound by dsimp [bound]; omega)
    have regSize : ringRegisters.length ≤ 100 := by decide
    change restore+(km+(metaTime+k)) ≤ (menuCost+10000)*bound
    rw [Nat.add_mul]
    dsimp [bound] at *
    omega
  refine ⟨v',t,restore+(km+(metaTime+k)),_,fresh,run.seq (menu.seq (pop.seq commit)),budget,done,capT,
    parT,groupsT,viewT,holdT,lenFresh,?_,invariant,cursorT,statusT⟩
  intro a p slot
  have members := ringLayout.slot_regs a p slot
  have kept₁ := invariant p.1 (ring_reserved_mem _ members.1) (by
    intro eq; exact (by decide : (793 : Reg) ∉ ringLayout.reserved) (eq ▸ members.1))
  have kept₂ := invariant p.2 (ring_reserved_mem _ members.2) (by
    intro eq; exact (by decide : (793 : Reg) ∉ ringLayout.reserved) (eq ▸ members.2))
  rw [kept₁,kept₂,List.length_append,lenFresh,← List.length_append]
  exact inside a p slot

end DFlat.Ram.Peel
