import DispatchPath
import DispatchAcceptCell
import ColorSphere

/-! Execute the ring sweeps in physical postorder, interleaved with the
common recursive dispatcher. -/
namespace DFlat.Ram.Recovery.DriverLoop
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Dispatch Plane Tile Outside Physical Board Disk Structure Peel Rotation.Laminar Recurrence Recurrence.Tree
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000
set_option maxHeartbeats 1800000

noncomputable def cellCommands : CellCommands := ⟨snapshotOuterRim,cellMenu,saveReply,finishPrepared⟩

def arenaSlots : Nat := 500000

theorem cell_word_bound {N w : Nat} (width : wordSize 80 N ≤ w) :
    1000*(N+1)+smallLimit+200 < 2^w := by
  have grow := Nat.lt_of_lt_of_le (pow_lt_two_pow_wordSize (by decide : 1 ≤ 80) N)
    (Nat.pow_le_pow_right (by decide) width)
  have h : smallLimit+2000 ≤ 2^79 := by
    rw [smallLimit,factor,Structure.familyBound_value]
    decide +kernel
  have power := h.trans (Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 79)
  have mul := Nat.mul_le_mul_right (N+2) power
  rw [show 80 = 79+1 from rfl,Nat.pow_succ] at grow
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add] at mul
  omega

variable {n e f w cap : Nat} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {original : State}

structure AtCursor (q : Prepared G ds original) (w cap : Nat) (old : List Nat) (j : Nat) (s : State) where
  logical : State
  bank : Bank n ds
  own : List Nat
  view : Rebase.View ringLayout w old.length logical s
  held : held cap (old++own) s
  space : own.length ≤ 400000*(n+1)
  inside : ∀ a p, ringLayout.slot a = some p → s.regs p.1+s.regs p.2 ≤ (old++own).length
  earlier : CompletedCells q.ordered w bank j logical
  parent : PieceParentFrame original logical
  groups : ChildGrouped q.ordered.tree logical
  bankCap : CellBankCapacity logical (n+1) ds.length
  metadata : ∀ r ∈ ringRegisters, s.regs r < 2^w
  cursor : s.regs 793 = j
  status : s.regs ringStatus = 0
  anchor : s.regs 798 = old.length
  parentSize : s.regs 797 = n+1

theorem AtCursor.count {q : Prepared G ds original} {old : List Nat} {j : Nat} {s : State}
    (c : AtCursor q w cap old j s) : s.regs 600 = ds.length :=
  (congrFun c.view.regs.symm 600).trans ((c.parent.2 600 (by decide)).trans q.ordered.rings.count)

noncomputable def smallFrameFee : Nat :=
  Classical.choose (show ∃ k : Nat, k = smallSolveCost smallLimit from ⟨_,rfl⟩)

private theorem small_frame_fee : smallFrameFee = smallSolveCost smallLimit :=
  Classical.choose_spec (show ∃ k : Nat, k = smallSolveCost smallLimit from ⟨_,rfl⟩)

noncomputable def upCoefficient : Nat := frontCost+smallFrameFee+15*acceptCost+1000
noncomputable def finalCredit (N : Nat) : Nat := (12*(fixedPaletteCost+400)+100)*N

noncomputable def upCredit (q : Prepared G ds original) (position : Nat) : Nat :=
  upCoefficient * (((q.ordered.cellPostorder.drop position).map
    (fun c => ceiling q.ordered.domains.rim c+1)).sum) + finalCredit (n+1)

theorem upCredit_step (q : Prepared G ds original) (j : Fin q.ordered.cellPostorder.length) :
    upCredit q j.val = upCoefficient*(ceiling q.ordered.domains.rim (q.ordered.cellPostorder.get j)+1)
      + upCredit q (j.val+1) := by
  unfold upCredit
  have eq : q.ordered.cellPostorder.drop j.val =
      q.ordered.cellPostorder.get j :: q.ordered.cellPostorder.drop (j.val+1) :=
    List.drop_eq_getElem_cons j.isLt
  rw [eq,List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_assoc]

theorem AtCursor.accept {q : Prepared G ds original} {old : List Nat} {before out s : State}
    {j : Fin q.ordered.cellPostorder.length} (state : AtCursor q w cap old j.val before)
    (tri : G.Triangulated) (obs : ∀ l ∈ ds, G.Obstructing l)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (pending : PendingCell q w cap state.bank (q.cuts tri obs free) j apart before out (old++state.own))
    (paint : Fin (pending.cell.layout.remaining pending.F.toFilling pending.cell.requests-1+1) → Color)
    (answer : ∀ x, (s.arrs 1)[x.val]? = some (paint x).val)
    (proper : pending.cell.layout.Solution pending.F.toFilling pending.cell.requests
      (paint ∘ pending.cell.layout.project pending.F.toFilling pending.cell.requests apart))
    (resumed : Dispatch.held cap ((((old++state.own) ++ ringRegisters.map before.regs) ++
      rimFrame pending.rim.locals pending.rim.names pending.rim.kind) ++
      quotientFrame pending.reduction.quotient
        (pending.cell.layout.project pending.F.toFilling pending.cell.requests apart) (pending.cell.m+1)) s)
    (many : n+1 ≤ factor*ds.length) (space : cap+100 < 2^w) (word : wordSize 22 (n+1) ≤ w)
    (fit : 1000*(n+1)+200 < 2^w) :
    ∃ t time, Exec w cellCommands.accept s t time ∧
      time ≤ (15*acceptCost)*(ceiling q.ordered.domains.rim (q.ordered.cellPostorder.get j)+1) ∧
      Nonempty (AtCursor q w cap old (j.val+1) t) := by
  obtain ⟨v,t,time,bank',fresh,run,cost,done,bankCap,parent,groups,view,held,eq,inside,keep,cursor,status⟩ :=
    ram_accept_pending cellCommands rfl rfl tri obs free apart pending paint answer proper
      state.earlier state.parent state.groups state.bankCap state.cursor state.view state.held state.inside
      state.metadata resumed many space word fit
  have metadata (r : Reg) (h : r ∈ ringRegisters) : t.regs r < 2^w := by
    by_cases eq : r = 793
    · subst r
      have rings := CycleUnpack.cycle_count_le obs apart
      have count : j.val < ds.length+1 := (Fin.cast q.ordered.cell_postorder_length j).isLt
      rw [cursor]
      omega
    · rw [keep r h eq]
      exact state.metadata r h
  exact ⟨t,time,run,cost,⟨⟨v,bank',fresh,view,held,by rw [eq]; exact state.space,inside,
    done,parent,groups,bankCap,metadata,cursor,status,(keep 798 (by decide) (by decide)).trans state.anchor,
    (keep 797 (by decide) (by decide)).trans state.parentSize⟩⟩⟩

theorem AtCursor.finish {q : Prepared G ds original} {old : List Nat} {s : State}
    (c : AtCursor q w cap old (ds.length+1) s)
    (tri : G.Triangulated) (obs : ∀ l ∈ ds, G.Obstructing l)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (fit : 1000*(n+1)+200 < 2^w) (space : cap+100 < 2^w) :
    ∃ t time, Exec w cellCommands.ring.drive s t time ∧
      time ≤ finalCredit (n+1) ∧ CallAnswer ⟨⟨n,e,f,G⟩,cap,old⟩ t := by
  let u := s.setReg ringStatus 2
  let v := c.logical.setReg ringStatus 2
  have rings := CycleUnpack.cycle_count_le obs apart
  have guard : moreCells.eval w s = some 0 := by
    have ev := more_cells (w := w) c.cursor c.count (by omega)
    simpa only [Nat.not_succ_le_self,ite_false] using ev
  have step : Exec w cellCommands.step s u 5 := .ite_false guard (exec_setc (by omega))
  have view : Rebase.View ringLayout w old.length v u :=
    c.view.set_reg (by decide : ringStatus ∉ ringLayout.reserved)
  have parent : PieceParentFrame original v := by
    refine ⟨c.parent.1,fun r h => ?_⟩
    have eq : r ≠ ringStatus := (Nat.lt_trans (piece_register_bound r h) (by decide : 640 < ringStatus)).ne
    exact (State.setReg_regs_ne _ _ eq).trans (c.parent.2 r h)
  have bankCap : CellBankCapacity v (n+1) ds.length :=
    ⟨(State.setReg_regs_ne _ _ (by decide : 691 ≠ ringStatus)).trans c.bankCap.order,
      (State.setReg_regs_ne _ _ (by decide : 692 ≠ ringStatus)).trans c.bankCap.ringCount,
      (State.setReg_regs_ne _ _ (by decide : 690 ≠ ringStatus)).trans c.bankCap.width,
      c.bankCap.rows,c.bankCap.bank⟩
  have heldU : Dispatch.held cap (old++c.own) u := by
    simpa [Dispatch.held,Stack.Holds,u,show sp ≠ ringStatus by decide] using c.held
  have anchor : u.regs 798 = old.length := (State.setReg_regs_ne _ _ (by decide : 798 ≠ ringStatus)).trans c.anchor
  obtain ⟨t,k,finish,done,cost⟩ :=
    ram_finish_pending_ring cellCommands rfl tri obs free apart (q.cuts tri obs free)
      (c.earlier.set_register ringStatus 2) parent bankCap view heldU anchor space fit
  have stay : (Expr.reg ringStatus).eval w u = some 2 := by simp [u,show 2 < 2^w by omega]
  have stop : localPending.eval w u = some 0 :=
    (eval_op stay (eval_const (by omega : 0 < 2^w))).trans ((binop_eq (by omega : 1 < 2^w)).trans rfl)
  have finishTest : localFinished.eval w u = some 1 :=
    (eval_op stay (eval_const (by omega : 2 < 2^w))).trans ((binop_eq (by omega : 1 < 2^w)).trans rfl)
  have go : Exec w cellCommands.ring.drive s t (11+(3+k)) :=
    (Exec.while_true (local_pending_one c.status (by omega)) (by decide) step (.while_false stop)).seq
      (.ite_true finishTest (by decide) finish)
  have term : n+1+ds.length+1 ≤ 3*(n+1) := by omega
  have bill := cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (3*(fixedPaletteCost+400)) term) 4)
  have mono : 3*(fixedPaletteCost+400)*(3*(n+1)) ≤ (12*(fixedPaletteCost+400))*(n+1) := by
    let x := fixedPaletteCost+400
    change (3*x)*(3*(n+1)) ≤ (12*x)*(n+1)
    rw [← Nat.mul_assoc, Nat.mul_right_comm 3 x 3, Nat.mul_assoc (3*3) x (n+1)]
    exact (Nat.mul_le_mul_right _ (by decide : 3*3 ≤ 12)).trans_eq (Nat.mul_assoc 12 x (n+1)).symm
  refine ⟨t,_,go,?_,done⟩
  have max := Nat.add_le_add_right mono 4
  unfold finalCredit
  rw [Nat.add_mul]
  omega

private theorem pending_budget {q : Prepared G ds original} {bank : Bank n ds}
    {before out : State} {j : Fin q.ordered.cellPostorder.length} {tape : List Nat}
    (tri : G.Triangulated) (obs : ∀ l ∈ ds, G.Obstructing l)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds) (many : n+1 ≤ factor*ds.length)
    (data : PendingCell q w cap bank (q.cuts tri obs free) j apart before out tape) :
    let M := data.cell.layout.remaining data.F.toFilling data.cell.requests-1+1
    M ≤ ceiling q.ordered.domains.rim (q.ordered.cellPostorder.get j) ∧
      data.callTape.length+1 ≤ tape.length+10000*(n+1) := by
  let p := data.cell
  let F := data.F
  let top := ceiling q.ordered.domains.rim p.lookup.cell
  have rings := CycleUnpack.cycle_count_le obs apart
  have roof : top ≤ 8*(n+1) := ceiling_le q many rings _ p.lookup.cellMem
  have vertices := p.piece_size tri obs free apart
  have charge := p.layout.vertices_le_ceiling q.ordered.decomposition p.faces vertices p.childHub
  have remain := p.remaining_le F.toFilling tri obs free apart
  have positive := (p.layout.matching F.toFilling p.requests apart).counts.2.2.1
  change 2 ≤ p.layout.remaining F.toFilling p.requests at positive
  have mLe : p.layout.remaining F.toFilling p.requests-1+1 ≤ top := by
    unfold top
    omega
  refine ⟨by simpa only [top,p.cell] using mLe,?_⟩
  have ne : ds ≠ [] := by rintro rfl; simp at many
  have pEdges := p.edge_le tri obs free apart ne
  have incidence := p.incident_le tri obs free apart
  have pLe := (piece_sizes p.restriction).1
  have rows := p.rows.length
  have fillEdges : p.layout.board.edges.length ≤ p.e+5*p.rows.ordering.rings.length := by
    rw [← p.layout.board.edgeBase_end (o := p.rows.ordering)]
    exact p.layout.board.edge_size _
  have edge := data.reduction.edgeBudget
  have rim := data.rim.atRim.short
  have names := data.rim.atRim.same
  have metaSize : ringRegisters.length ≤ 100 := by decide
  simp only [PendingCell.callTape,List.length_append,List.length_map,rim_frame_length,quotient_frame_length]
  change tape.length+ringRegisters.length+(data.rim.locals.length+data.rim.names.length+3)+
    (2*data.reduction.edges+(p.layout.board.vertices.length-1+1)+5)+1 ≤ tape.length+10000*(n+1)
  change data.reduction.edges ≤ p.layout.board.edges.length+3*(p.layout.remaining F.toFilling p.requests-1+1) at edge
  omega

private theorem nonrecursive_size {M R N : Nat} (many : N ≤ factor*R) (pos : 0 < R)
    (small : cellBig N R M = false) : M ≤ smallLimit := by
  have no : ¬100*(N+7*R) < M*R := by
    intro h; simp [cellBig,h] at small
  have le := Nat.le_of_not_gt no
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [smallLimit,Nat.mul_assoc,Nat.add_mul]
  exact le.trans (Nat.mul_le_mul_left 100 (Nat.add_le_add_right many _))

private theorem recursive_space {q : Prepared G ds original} {M slots : Nat} {old : List Nat}
    (c : Part n ds) (hc : c ∈ q.ordered.cells) (many : n+1 ≤ factor*ds.length)
    (mLe : M ≤ ceiling q.ordered.domains.rim c) (big : cellBig (n+1) ds.length M = true)
    (space : old.length+slots*(2*factor*(n+1)) ≤ cap) :
    4 ≤ M ∧ M < n+1 ∧ old.length+slots*(n+1)+slots*(2*factor*M) ≤ cap := by
  have hBig : 100*(n+1+7*ds.length) < M*ds.length := of_decide_eq_true big
  have yes : 100*(n+1+7*ds.length) < ceiling q.ordered.domains.rim c*ds.length :=
    hBig.trans_le (Nat.mul_le_mul_right _ mLe)
  have branch := (q.ordered.decomposition.shrink many _ (fun _ _ => Nat.le_refl _)).1
  have mem : ceiling q.ordered.domains.rim c ∈ recursive (n+1) ds.length (ceiling q.ordered.domains.rim) q.ordered.cells :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem hc,decide_eq_true yes⟩
  have hk : 0 < factor := by rw [factor,Structure.familyBound_value]; decide
  have short := (branch.child hk (Nat.succ_pos n) mem).2
  have capC := reserve_child branch hk mem old.length space (B := slots)
  have capM := Nat.add_le_add_left (Nat.mul_le_mul_left slots (Nat.mul_le_mul_left (2*factor) mLe))
    (old.length+slots*(n+1))
  refine ⟨?_,mLe.trans_lt short,capM.trans capC⟩
  by_contra no
  have small : M ≤ 3 := by omega
  have bound := Nat.mul_le_mul_right ds.length small
  rw [Nat.mul_add] at hBig
  omega

private theorem bundle_fee {x y z w A B C : Nat} (positive : 0 < w)
    (a : x ≤ A*w) (b : y ≤ B*w) (c : z ≤ C*w) :
    x+y+z+100 ≤ (A+B+C+1000)*w := by
  have extra := (show 100 ≤ 1000 by decide).trans (Nat.le_mul_of_pos_right _ positive)
  simp only [Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) extra

private theorem extend_sizes {q : Prepared G ds original} {sizes : List Nat}
    (j : Fin q.ordered.cellPostorder.length) (size : Nat)
    (history : List.Forall₂ (fun c n => n ≤ ceiling q.ordered.domains.rim c)
      (q.ordered.cellPostorder.take j.val) sizes)
    (bound : size ≤ ceiling q.ordered.domains.rim (q.ordered.cellPostorder.get j)) :
    List.Forall₂ (fun c n => n ≤ ceiling q.ordered.domains.rim c)
      (q.ordered.cellPostorder.take (j.val+1)) (sizes++[size]) := by
  rw [List.take_succ_eq_append_getElem j.isLt]
  have append {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys)
      {a : α} {b : β} (step : R a b) : List.Forall₂ R (xs++[a]) (ys++[b]) := by
    induction h with
    | nil => exact .cons step .nil
    | cons good _ ih => exact .cons good ih
  exact append history bound

theorem ring_work (D : FrontEnd) (returning : D.ringReturn = cellCommands.ring.returning)
    (q : Prepared G ds original) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (low : ∀ l ∈ ds, ∀ x ∈ l.map G.tail, tri.graph.degree x ≤ 12)
    (many : n+1 ≤ factor*ds.length) {old : List Nat} (slotSpace : arenaSlots ≤ D.slots)
    (space : old.length+D.slots*(2*factor*(n+1)) ≤ cap) (capFit : cap+100 < 2^w)
    (wide : wordSize D.width (n+1) ≤ w) (minWord : 80 ≤ D.width)
    {j : Nat} {s u : State} {prep room : Nat} {sizes : List Nat}
    (prefixRun : Prefix D.handlers w cellCommands.ring.drive s u prep)
    (state : AtCursor q w cap old j u) (index : j ≤ q.ordered.cellPostorder.length)
    (history : List.Forall₂ (fun c n => n ≤ ceiling q.ordered.domains.rim c)
      (q.ordered.cellPostorder.take j) sizes)
    (budget : prep+upCredit q j ≤ room) :
    Work D.I D.handlers w factor (n+1) (CallAnswer ⟨⟨n,e,f,G⟩,cap,old⟩)
      s (SeenSizes (n+1) ds.length sizes) room := by
  have word := ((wordSize_mono_left ((show 22 ≤ 80 by decide).trans minWord) _).trans wide)
  have word80 := (wordSize_mono_left minWord _).trans wide
  have fit := cell_word_bound word80
  have rings := CycleUnpack.cycle_count_le obs apart
  have nonempty : 0 < ds.length := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,Nat.mul_zero] at many
    omega
  generalize lengthEq : q.ordered.cellPostorder.length-j = fuel
  induction fuel using Nat.strongRecOn generalizing j s u prep room sizes with
  | ind fuel ih =>
    by_cases atEnd : j = q.ordered.cellPostorder.length
    · have completed : j = ds.length+1 := atEnd.trans q.ordered.cell_postorder_length
      obtain ⟨t,k,run,fee,answer⟩ := AtCursor.finish (completed ▸ state) tri obs free apart (by omega) capFit
      have paid : prep+k ≤ room := by
        have eq : upCredit q j = finalCredit (n+1) := by
          unfold upCredit
          rw [List.drop_of_length_le atEnd.ge]
          simp
        rw [eq] at budget
        omega
      have permutation := q.ordered.cell_postorder_perm apart
      have uniqueCells : q.ordered.cells.Nodup :=
        (List.pairwise_map.mp (q.ordered.decomposition.keys_nodup apart)).imp
          (fun ne eq => ne (congrArg (fun c : Part n ds => c.key) eq))
      have witness : List.Forall₂ (fun c n => n ≤ ceiling q.ordered.domains.rim c)
          q.ordered.cellPostorder sizes := by
        simpa only [List.take_of_length_le atEnd.ge] using history
      obtain ⟨names,perm,branch⟩ := witnessed_branch q.ordered.decomposition many permutation
        (permutation.nodup_iff.mpr uniqueCells) witness
      exact .finish_permuted (prefixRun _ _ run) answer paid perm branch
    · have visit : j < q.ordered.cellPostorder.length := Nat.lt_of_le_of_ne index atEnd
      let i : Fin q.ordered.cellPostorder.length := ⟨j,visit⟩
      let top := ceiling q.ordered.domains.rim (q.ordered.cellPostorder.get i)
      have limit : j ≤ ds.length := by
        have here := (Fin.cast q.ordered.cell_postorder_length i).isLt
        exact Nat.le_of_lt_succ here
      have tail : q.ordered.cellPostorder.length-(j+1) < fuel := by omega
      have nextBound : j+1 ≤ q.ordered.cellPostorder.length := visit
      have capacity : old.length+arenaSlots*(n+1) ≤ cap := by
        have dense : n+1 ≤ 2*factor*(n+1) := Nat.le_mul_of_pos_left _ (by
          have pos : 0 < factor := by rw [factor,Structure.familyBound_value]; decide
          omega)
        exact (Nat.add_le_add_left (Nat.mul_le_mul slotSpace dense) _).trans space
      have margin : (old++state.own).length+10000*(n+1) ≤ cap := by
        rw [List.length_append,Nat.add_assoc]
        apply Nat.le_trans _ capacity
        apply Nat.add_le_add_left
        exact (Nat.add_le_add_right state.space _).trans
          ((Nat.add_mul 400000 10000 (n+1)).symm.le.trans
            (Nat.mul_le_mul_right _ (by decide : 410000 ≤ arenaSlots)))
      obtain ⟨a,k,pending,front,frontFee,sz,nrings⟩ :=
        ram_cell_prefix cellCommands rfl q tri obs free apart low many i state.cursor state.earlier
          state.parent state.groups state.view state.held state.inside state.metadata margin capFit word (by omega)
      let M := pending.cell.layout.remaining pending.F.toFilling pending.cell.requests-1+1
      obtain ⟨mLe,tapeSize⟩ := pending_budget tri obs free apart many pending
      have hc := (q.ordered.cell_postorder_perm apart).mem_iff.mp (List.get_mem _ i)
      have upper : M ≤ 8*(n+1) := mLe.trans (ceiling_le q many rings _ hc)
      have orderA : a.regs 30 = M := (pending.regs 30 (by decide) (by decide)).trans pending.reduction.order
      have cutoff := cell_cutoff (w := w) (sz.trans state.parentSize) (nrings.trans state.count) orderA
        (cell_cutoff_fit tri.order rings upper ((wordSize_mono_left (by decide : 6 ≤ 22) _).trans word))
      have more : moreCells.eval w u = some 1 := by
        have eq := more_cells (w := w) state.cursor state.count (by omega)
        simpa only [ite_eq_left limit] using eq
      have localTest := local_pending_one state.status (by omega : 1 < 2^w)
      have budget' : prep+(upCoefficient*(top+1)+upCredit q (j+1)) ≤ room := by
        have bill := upCredit_step q i
        change upCredit q j = upCoefficient*(top+1)+upCredit q (j+1) at bill
        rwa [bill] at budget
      have trace := extend_sizes (q := q) i M history mLe
      by_cases large : cellBig (n+1) ds.length M = true
      · obtain ⟨big,strict,allow⟩ := recursive_space (c := q.ordered.cellPostorder.get i) hc many mLe large space
        have childSpace : pending.callTape.length+1+D.slots*(2*factor*M) ≤ cap := by
          have grow := state.space
          have last : pending.callTape.length+1 ≤ old.length+arenaSlots*(n+1) := by
            apply tapeSize.trans
            rw [List.length_append,Nat.add_assoc]
            exact Nat.add_le_add_left ((Nat.add_le_add_right grow _).trans
              ((Nat.add_mul 400000 10000 (n+1)).symm.le.trans
                (Nat.mul_le_mul_right _ (by decide : 410000 ≤ arenaSlots)))) _
          exact (Nat.add_le_add_right
            (last.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ slotSpace) _)) _).trans allow
        have suspendRoom : pending.callTape.length < cap := by omega
        obtain ⟨child,a',suspend,ready,childSize,childStrict,childTape,childCap,paused,back⟩ :=
          pending.ready_child apart D.width D.slots strict big childSpace capFit
            ((wordSize_mono_right D.width strict.le).trans wide) suspendRoom
        have test : bigCell.eval w a = some 1 := by simpa only [large,Bool.toNat_true] using cutoff
        have step : Exec w cellCommands.step u a' (3+(k+(11+11))) :=
          .ite_true more (by decide) (front.seq (.ite_true test (by decide) suspend))
        let debt := prep+(3+(3+(k+(11+11))))+7
        have walk : Walk w D.handlers s a' debt := by
          have segment := cellCommands.ring.after_step prefixRun localTest step
          exact segment _ _ (cellCommands.ring.paused paused (by omega))
        have price := bundle_fee (show 0 < top+1 by omega) frontFee
          (show 0 ≤ smallFrameFee*(top+1) from Nat.zero_le _)
          (show 0 ≤ (15*acceptCost)*(top+1) from Nat.zero_le _)
        have paid : debt ≤ room := by change k+0+0+100 ≤ upCoefficient*(top+1) at price; unfold debt; omega
        refine .child walk paid childStrict ready ?_
        intro returned answer
        obtain ⟨paint,values,proper⟩ := back returned answer
        have saved : held cap (pending.callTape++[1]) returned := by
          simpa only [childTape,childCap] using answer.2.2
        have noTag := pulled_holds (w := w) true saved (by omega)
        let a₀ := returned.setReg sp pending.callTape.length
        obtain ⟨t,l,accept,acceptFee,⟨current⟩⟩ :=
          AtCursor.accept (q := q) (old := old) (before := u) (out := a) (s := a₀) (j := i)
            state tri obs free apart pending paint values proper
            (by simpa only [PendingCell.callTape,a₀] using noTag) many capFit word (by omega)
        have mark := cellCommands.ring.resume_prefix D returning answer.2.1 saved (by omega) accept
        have total := bundle_fee (show 0 < top+1 by omega) frontFee
          (show 0 ≤ smallFrameFee*(top+1) from Nat.zero_le _) acceptFee
        change k+0+l+100 ≤ upCoefficient*(top+1) at total
        have credits : (13+l)+upCredit q (j+1) ≤ room-debt := by unfold debt; omega
        have sub := ih _ tail mark current nextBound trace credits rfl
        have same := seen_big (sizes := sizes) large
        have sameSize : D.I.size child = M := childSize
        simpa only [same,sameSize] using sub
      · have small : cellBig (n+1) ds.length M = false := Bool.eq_false_iff.mpr large
        have test : bigCell.eval w a = some 0 := by simpa only [small,Bool.toNat_false] using cutoff
        have bound := nonrecursive_size many nonempty small
        obtain ⟨paintState,l,paint,solve,solveFee,values,proper,heldPaint⟩ :=
          ram_solve_pending_small tri obs free apart pending (fun color => triangulation_four_color color)
            smallLimit bound (by omega)
        obtain ⟨t,k',accept,acceptFee,⟨current⟩⟩ :=
          AtCursor.accept (q := q) (old := old) (before := u) (out := a) (s := paintState) (j := i)
            state tri obs free apart pending paint values proper
            (by simpa only [PendingCell.callTape] using heldPaint) many capFit word (by omega)
        have step : Exec w cellCommands.step u t (3+(k+(11+(l+k')))) :=
          .ite_true more (by decide) (front.seq (.ite_false test (solve.seq accept)))
        have next := cellCommands.ring.after_step prefixRun localTest step
        rw [← small_frame_fee] at solveFee
        have bill := bundle_fee (show 0 < top+1 by omega) frontFee solveFee acceptFee
        change k+l+k'+100 ≤ upCoefficient*(top+1) at bill
        have credits : (prep+(3+(3+(k+(11+(l+k'))))))+upCredit q (j+1) ≤ room := by omega
        have sub := ih _ tail next current nextBound trace credits rfl
        simpa only [seen_small (sizes := sizes) small] using sub

attribute [local irreducible] upCoefficient fixedPaletteCost

private theorem initial_metadata {v s : State} {floor : Nat} (q : Prepared G ds v)
    (view : Rebase.View ringLayout w floor v s) (bank : CellBankCapacity v (n+1) ds.length)
    (rings : ds.length ≤ n+1) (anchor : s.regs 798 = floor) (parentSize : s.regs 797 = n+1)
    (cursor : s.regs 793 = 0) (floorFit : floor < 2^w)
    (width : n+1+e+paletteStride (n+1) ds.length+20 < 2^w) :
    ∀ r ∈ ringRegisters, s.regs r < 2^w := by
  have output : q.ordered.output.output.length = ds.length := q.ordered.all.length_eq.trans List.length_finRange
  have stop : q.ordered.output.output.length+q.ordered.output.pending.length ≤ n+1 := by
    by_cases empty : q.ordered.output.pending.length = 0
    · rw [empty,Nat.add_zero,output]; exact rings
    · let i : Fin q.ordered.output.pending.length := ⟨q.ordered.output.pending.length-1,by omega⟩
      have word := q.ordered.memory.pending i
      have valid : q.ordered.output.output.length+i.val < (v.arrs 612).length := by
        by_contra no
        rw [List.getElem?_eq_none (Nat.le_of_not_gt no)] at word
        contradiction
      rw [q.ordered.memory.queueLength] at valid
      dsimp only [i] at valid
      omega
  intro r h
  rcases List.mem_append.mp h with known|offset
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at known
    rcases known with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [← view.regs,q.order]; omega
    · rw [← view.regs,q.endpoints.1]; omega
    · rw [← view.regs,q.ordered.rings.count]; omega
    · rw [← view.regs,q.ordered.memory.root]
      exact q.ordered.tree.root.isLt.trans (by omega)
    · rw [← view.regs,q.ordered.memory.head,output]; omega
    · rw [← view.regs,q.ordered.memory.tail]; omega
    · rw [← view.regs,bank.width]; omega
    · rw [← view.regs,bank.order]; omega
    · rw [← view.regs,bank.ringCount]; omega
    · rw [cursor]; omega
    · rw [parentSize]; omega
    · rw [anchor]; exact floorFit
  · obtain ⟨x,mem,eq⟩ := List.mem_flatMap.mp offset
    have slot : ringLayout.slot x = some (baseReg x,lengthReg x) := by simp [ringLayout,parkedLayout,mem]
    obtain ⟨_,_,bound,_⟩ := view.slices x (baseReg x,lengthReg x) slot
    have fits := view.capacity
    change s.regs (baseReg x)+s.regs (lengthReg x) ≤ (s.arrs ringLayout.arena).length at bound
    simp only [List.mem_cons,List.not_mem_nil,or_false] at eq
    rcases eq with rfl|rfl <;> omega

noncomputable def ringBudget : Nat := 18000000+10*upCoefficient+(12*(fixedPaletteCost+400)+100)

private theorem sum_plus_one {α : Type} (xs : List α) (g : α → Nat) :
    (xs.map (fun a => g a+1)).sum = (xs.map g).sum+xs.length := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
    omega

private theorem proved_ring_rules (D : FrontEnd)
    (start : D.ringStart = cellCommands.ring.enter D.rings)
    (returning : D.ringReturn = cellCommands.ring.returning)
    (slots : D.slots = arenaSlots) (minimum : 80 ≤ D.width) :
    RingRules D ringBudget := by
  intro w job s u i ready inspect fee order flag chosen
  rcases job with ⟨⟨n,e,f,G⟩,cap,old⟩
  obtain ⟨tri,input,phase,stk,capFit,wide,room⟩ := ready
  change wordSize D.width (n+1) ≤ w at wide
  change old.length+D.slots*(2*factor*(n+1)) ≤ cap at room
  change cap+100 < 2^w at capFit
  change held cap old s at stk
  change u.regs 30 = n+1 at order
  have wide80 := (wordSize_mono_left minimum (n+1)).trans wide
  have fit := cell_word_bound wide80
  have oldStack := holds_keep stk inspect D.inspectFrame.1
  obtain ⟨ds,a,k,prepare,feeA,⟨q⟩,many,apart,good,scratch,stackA,phaseA⟩ :=
    prepare_rings D tri order wide chosen oldStack
  have obs (r) (mem : r ∈ ds) := (good r mem).1
  have free (r) (mem : r ∈ ds) := (good r mem).2.1
  have low (r) (mem : r ∈ ds) := (good r mem).2.2
  have rings : ds.length ≤ n+1 := CycleUnpack.cycle_count_le obs apart
  have edge : e = 3*(n+1)-6 := tri.size_exact
  have slotSpace : arenaSlots ≤ D.slots := slots.ge
  have factorPos : 0 < factor := by rw [factor,Structure.familyBound_value]; decide
  have scale : 400000*(n+1) ≤ D.slots*(2*factor*(n+1)) :=
    (Nat.mul_le_mul (show 400000 ≤ D.slots from (by decide : 400000 ≤ arenaSlots).trans slotSpace)
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 2) factorPos)))
  have bootMath (N E L Q : Nat) (hE : E ≤ 3*N) (hL : L ≤ N) (hW : 1000*(N+1)+200 < Q) :
      N+7*(N+5*L)+2*E+100 < Q := by omega
  have bootWidth : n+1+7*paletteStride (n+1) ds.length+2*e+100 < 2^w :=
    bootMath (n+1) e ds.length _ (edge.trans_le (Nat.sub_le _ _)) rings ((Nat.add_le_add_right (Nat.le_add_right (1000*(n+1+1)) smallLimit) 200).trans_lt fit)
  obtain ⟨b,kb,source,boot,feeB,footprint,heldB,view,⟨qB⟩,inside,bank,anchor,rootN,cursor,mode,phaseB⟩ :=
    ram_ring_boot (w := w) q tri rings scratch stackA
      ((Nat.add_le_add_left scale _).trans room) capFit bootWidth
  let v := ringVirtual source b e
  let tape := parkWords (ringData source e)
  have floorFit : old.length < 2^w := by
    have available : old.length+D.slots*(2*factor*(n+1)) ≤ cap := room
    omega
  have numericWidth : n+1+e+paletteStride (n+1) ds.length+20 < 2^w := by
    let N := n+1
    let V := paletteStride N ds.length
    have boot : N+7*V+2*e+100 < 2^w := bootWidth
    change N+e+V+20 < 2^w
    omega
  let here : AtCursor qB w cap old 0 b :=
    ⟨v,emptyCellBank n ds,tape,view,heldB,footprint,inside,CompletedCells.empty _ _ _,
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩,qB.children,bank,
      initial_metadata qB view bank rings anchor rootN cursor floorFit numericWidth,cursor,mode,anchor,rootN⟩
  have prefixRun := cellCommands.ring.entry_prefix D start phase (by omega) inspect flag prepare boot
  have sumBound := (qB.ordered.cell_postorder_time apart many (ceiling qB.ordered.domains.rim)
    (fun _ => 0) (fun _ _ => Nat.le_refl _)).ceiling_sum
  have tails : ((qB.ordered.cellPostorder.map (fun c => ceiling qB.ordered.domains.rim c+1)).sum) ≤ 10*(n+1) := by
    change ((qB.ordered.cellPostorder.map (ceiling qB.ordered.domains.rim)).sum) ≤ n+1+7*ds.length at sumBound
    have len : qB.ordered.cellPostorder.length = ds.length+1 := qB.ordered.cell_postorder_length
    rw [sum_plus_one,len]
    exact (Nat.add_le_add_right sumBound _).trans ((Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 7 rings) (n+1)) (Nat.succ_le_succ rings)).trans (by omega))
  have payUp : upCredit qB 0 ≤ (10*upCoefficient+(12*(fixedPaletteCost+400)+100))*(n+1) := by
    let A := upCoefficient
    let B := 12*(fixedPaletteCost+400)+100
    change A * (((qB.ordered.cellPostorder.drop 0).map (fun c => ceiling qB.ordered.domains.rim c+1)).sum) + B*(n+1) ≤ (10*A+B)*(n+1)
    rw [List.drop_zero]
    have one := Nat.mul_le_mul_left A tails
    have two : A*(10*(n+1)) = (10*A)*(n+1) :=
      (Nat.mul_assoc A 10 _).symm.trans (congrArg (fun x => x*(n+1)) (Nat.mul_comm A 10))
    exact (Nat.add_le_add_right (one.trans_eq two) (B*(n+1))).trans_eq (Nat.add_mul (10*A) B _).symm
  have scan : i ≤ (2*D.inspectTime)*(n+1) := by
    change i ≤ D.inspectTime*(n+1+1) at fee
    have k := Nat.mul_le_mul_left D.inspectTime (show n+1+1 ≤ 2*(n+1) by omega)
    rw [← Nat.mul_assoc,Nat.mul_comm D.inspectTime 2] at k
    exact fee.trans k
  have beginCost : 5+i+k+kb ≤ (2*D.inspectTime+18000000)*(n+1) := by
    have pos := tri.order
    change k ≤ 10600*(n+1) at feeA
    change kb ≤ 17000000*(n+1) at feeB
    rw [Nat.add_mul]
    omega
  have localRoom : 5+i+k+kb+upCredit qB 0 ≤ frame (D.localBudget ringBudget) (n+1) := by
    have total := Nat.add_le_add beginCost payUp
    rw [← Nat.add_mul] at total
    have le : (2*D.inspectTime+18000000)+(10*upCoefficient+(12*(fixedPaletteCost+400)+100)) ≤
        D.localBudget ringBudget := by
      let A := 2*D.inspectTime
      let C := 10*upCoefficient
      let F := 12*(fixedPaletteCost+400)+100
      have budgetEq : ringBudget = 18000000+C+F := rfl
      have localEq : D.localBudget ringBudget = A+D.replayTime+26000+ringBudget := rfl
      have plus : A ≤ A+D.replayTime+26000 := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
      calc
        (A+18000000)+(C+F) = A+(18000000+(C+F)) := Nat.add_assoc _ _ _
        _ = A+(18000000+C+F) := congrArg (Nat.add A) (Nat.add_assoc 18000000 C F).symm
        _ = A+ringBudget := congrArg (Nat.add A) budgetEq.symm
        _ ≤ A+D.replayTime+26000+ringBudget := Nat.add_le_add_right plus _
        _ = D.localBudget ringBudget := localEq.symm
    have charged := total.trans (Nat.mul_le_mul_right (n+1) le)
    exact charged.trans (show D.localBudget ringBudget*(n+1) ≤ frame (D.localBudget ringBudget) (n+1) from Nat.le_mul_of_pos_right _ (by omega))
  exact ring_work D returning qB tri obs free apart low many slotSpace room capFit wide minimum
    prefixRun here (Nat.zero_le _) List.Forall₂.nil localRoom

theorem four_coloring_program_correct : DFlat.Ram.HasNLogNFourColoringAlgorithm := by
  apply cellCommands.ring.target (slots := arenaSlots) (width := 80) (ringBudget := ringBudget)
    (by decide)
  exact proved_ring_rules

end DFlat.Ram.Recovery.DriverLoop
