import RamVoteOrder

/-! Count requests by their partition and choose a largest group, with
ties resolved in the same order as the specification. -/

namespace DFlat.Ram.Vote
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Simultaneous

private def countStep (part : Fin 3) (dst : Reg) : Cmd :=
  .assign dst (.op .add (.reg dst)
    (.op .eq (.read 450 (.op .mul (.const 38) (.reg 470))) (.const part.val)))

private def partitionCount (part : Fin 3) (dst : Reg) : Cmd :=
  .seq (.assign dst (.const 0))
    (.seq (.assign 470 (.const 0)) (forUp 470 (.reg 455) (countStep part dst)))

private def chooseLargest : Cmd :=
  .ite (.op .le (.reg 472) (.reg 471))
    (.ite (.op .le (.reg 473) (.reg 471)) (.assign 469 (.const 0)) (.assign 469 (.const 2)))
    (.ite (.op .le (.reg 473) (.reg 472)) (.assign 469 (.const 1)) (.assign 469 (.const 2)))

/-- Read the request count from register 455 and return the partition in register 469. -/
def majorityProgram : Cmd :=
  .seq (partitionCount 0 471)
    (.seq (partitionCount 1 472) (.seq (partitionCount 2 473) chooseLargest))

variable {M w : ℕ} {q : Fin M → Request} {s : State}

private def groupCount (q : Fin M → Request) (part : Fin 3) (i : ℕ) : ℕ :=
  (Simultaneous.group q ((List.finRange M).take i) part).length

private theorem groupCount_step (i : Fin M) (part : Fin 3) :
    groupCount q part (i.val+1) = groupCount q part i.val +
      if (q i).partition = part then 1 else 0 := by
  have lt : i.val < (List.finRange M).length := by simp
  have get : (List.finRange M)[i.val] = i := by rw [List.getElem_finRange]; rfl
  simp only [groupCount, Simultaneous.group, List.take_succ_eq_append_getElem lt,
    get, List.filter_append, List.length_append]
  by_cases eq : (q i).partition = part <;> simp [eq]

private theorem count_partition (part : Fin 3) (dst : Reg) (hCursor : dst ≠ 470)
    (hCount : dst ≠ 455) (order : s.regs 455 = M)
    (fields : ∀ i, Fields s (38*i.val) (q i)) (fit : 38*M+50 < 2^w) :
    ∃ t cost, Exec w (partitionCount part dst) s t cost ∧ cost ≤ 16*M+7 ∧
      t.regs dst = (Simultaneous.group q (List.finRange M) part).length ∧
      t.arrs = s.arrs ∧ ∀ j, j ≠ 470 → j ≠ dst → t.regs j = s.regs j := by
  let I (i : ℕ) (u : State) :=
    u.regs 455 = M ∧ u.regs 470 = i ∧ u.regs dst = groupCount q part i ∧ u.arrs = s.arrs
  let a := s.setReg dst 0
  let init := a.setReg 470 0
  have start : I 0 init := by
    simp [I, init, a, order, hCursor, hCount.symm, groupCount, Simultaneous.group]
  have test (i : ℕ) (_ : i ≤ M) (u : State) (h : I i u) :
      u.regs 470 = i ∧ (Expr.reg 455).eval w u = some M :=
    ⟨h.2.1, by simp [h.1, show M < 2^w by omega]⟩
  have body : ∀ i < M, ⦃I i⦄[w] countStep part dst
      ⦃fun t => I (i+1) (t.setReg 470 (i+1)) ∧ t.regs 470 = i⦄ ≤ fun _ => 9 := by
    rintro i li u ⟨count, atI, acc, arrays⟩
    let j : Fin M := ⟨i, li⟩
    have lim : groupCount q part i ≤ i :=
      (List.length_filter_le _ _).trans (List.length_take_le _ _)
    have index : (Expr.reg 470).eval w u = some i := by simp [atI, show i < 2^w by omega]
    have address := (eval_op (bop := .mul) (eval_const (show 38 < 2^w by omega)) index).trans
      (checkWord_of_lt (show 38*i < 2^w by omega))
    have code := eval_read (a := 450) address (by rw [arrays]; exact (fields j).1)
      (show (q j).partition.val < 2^w by omega)
    have equal := (eval_op (bop := .eq) code (eval_const (show part.val < 2^w by omega))).trans
      (binop_eq (show 1 < 2^w by omega))
    have equal' : (Expr.op .eq (.read 450 (.op .mul (.const 38) (.reg 470)))
        (.const part.val)).eval w u = some (if (q j).partition = part then 1 else 0) := by
      simpa only [← Fin.ext_iff] using equal
    have readAcc : (Expr.reg dst).eval w u = some (groupCount q part i) :=
      by simp [acc, show groupCount q part i < 2^w by omega]
    have openStep : groupCount q part i + (if (q j).partition = part then 1 else 0) =
        groupCount q part (i+1) := (groupCount_step j part).symm
    have bound : groupCount q part i + (if (q j).partition = part then 1 else 0) < 2^w := by
      split <;> omega
    have result := (eval_op (bop := .add) readAcc equal').trans (binop_add bound)
    rw [openStep] at result
    refine ⟨_, 9, Exec.assign result, le_rfl, ⟨?_, by simp, ?_, arrays⟩, ?_⟩
    · simpa [hCount.symm] using count
    · simp [hCursor]
    · simpa [hCursor.symm] using atI
  obtain ⟨t, k, loop, cost, _, _, out, arr⟩ := Triple.forUp_const I M 9 (by omega) (by omega) test body _ start
  have initAcc : Exec w (.assign dst (.const 0)) s a 2 := exec_setc (by omega)
  have initCursor : Exec w (.assign 470 (.const 0)) a init 2 := exec_setc (by omega)
  have run : Exec w (partitionCount part dst) s t _ := initAcc.seq (initCursor.seq loop)
  change k ≤ 3+M*16 at cost
  refine ⟨t, _, run, by omega, ?_, arr, ?_⟩
  · simpa [groupCount, List.take_of_length_le] using out
  · intro j h₁ h₂
    apply run.regs_eq_of_not_mem_writtenRegs
    simp [partitionCount,countStep,forUp,h₁,h₂]

private theorem compareWord {a b x y : ℕ} (ha : s.regs a = x) (hb : s.regs b = y)
    (one : 1 < 2^w) (xFit : x < 2^w) (yFit : y < 2^w) :
    (Expr.op .le (.reg a) (.reg b)).eval w s = some (if x ≤ y then 1 else 0) := by
  have ea : (Expr.reg a).eval w s = some x := by simp [ha,xFit]
  have eb : (Expr.reg b).eval w s = some y := by simp [hb,yFit]
  rw [eval_op ea eb]
  by_cases h : x ≤ y <;> simp [BinOp.eval,BinOp.raw,h,one,show 0 < 2^w by omega]

private theorem choose_largest (a b c : ℕ)
    (ha : s.regs 471 = a) (hb : s.regs 472 = b) (hc : s.regs 473 = c)
    (fit : a+b+c+3 < 2^w) :
    Exec w chooseLargest s
      (s.setReg 469 (if b ≤ a then (if c ≤ a then 0 else 2) else if c ≤ b then 1 else 2)) 8 := by
  have xy := compareWord hb ha (by omega : 1 < 2^w) (by omega) (by omega)
  have ca := compareWord hc ha (by omega : 1 < 2^w) (by omega) (by omega)
  have cb := compareWord hc hb (by omega : 1 < 2^w) (by omega) (by omega)
  have ret0 := exec_setc (s := s) (dst := 469) (show 0 < 2^w by omega)
  have ret1 := exec_setc (s := s) (dst := 469) (show 1 < 2^w by omega)
  have ret2 := exec_setc (s := s) (dst := 469) (show 2 < 2^w by omega)
  have nz : (1 : ℕ) ≠ 0 := by decide
  by_cases h : b ≤ a
  · rw [ite_eq_left h] at xy ⊢
    by_cases k : c ≤ a
    · rw [ite_eq_left k] at ca ⊢
      exact Exec.ite_true xy nz (Exec.ite_true ca nz ret0)
    · rw [ite_eq_right k] at ca ⊢
      exact Exec.ite_true xy nz (Exec.ite_false ca ret2)
  · rw [ite_eq_right h] at xy ⊢
    by_cases k : c ≤ b
    · rw [ite_eq_left k] at cb ⊢
      exact Exec.ite_false xy (Exec.ite_true cb nz ret1)
    · rw [ite_eq_right k] at cb ⊢
      exact Exec.ite_false xy (Exec.ite_false cb ret2)

theorem ram_majority (q : Fin M → Request) (order : s.regs 455 = M)
    (data : ∀ i, Fields s (38*i.val) (q i)) (fit : 38*M+50 < 2^w) :
    ∃ t cost, Exec w majorityProgram s t cost ∧ cost ≤ 48*M+29 ∧
      t.regs 469 = (Simultaneous.majority q (List.finRange M)).val ∧
      t.arrs = s.arrs ∧ ∀ j, j < 469 ∨ 475 < j → t.regs j = s.regs j := by
  obtain ⟨a, ka, runA, costA, countA, arrA, frameA⟩ :=
    count_partition (w := w) 0 471 (by decide) (by decide) order data fit
  obtain ⟨b, kb, runB, costB, countB, arrB, frameB⟩ :=
    count_partition (w := w) 1 472 (by decide) (by decide)
      ((frameA _ (by decide) (by decide)).trans order) (by intro i; simpa [Fields, arrA] using data i) fit
  obtain ⟨c, kc, runC, costC, countC, arrC, frameC⟩ :=
    count_partition (w := w) 2 473 (by decide) (by decide)
      ((frameB _ (by decide) (by decide)).trans ((frameA _ (by decide) (by decide)).trans order))
      (by intro i; simpa [Fields, arrB, arrA] using data i) fit
  let amount (i : Fin 3) := (Simultaneous.group q (List.finRange M) i).length
  have sizes (i : Fin 3) : amount i ≤ M :=
    (List.length_filter_le _ _).trans List.length_finRange.le
  have count0 := (frameC 471 (by decide) (by decide)).trans
    ((frameB 471 (by decide) (by decide)).trans countA)
  have count1 := (frameC 472 (by decide) (by decide)).trans countB
  have fitAll : amount 0 + amount 1 + amount 2 + 3 < 2^w := by
    have := sizes 0
    have := sizes 1
    have := sizes 2
    omega
  let t := c.setReg 469 (Simultaneous.majority q (List.finRange M)).val
  have out : Exec w chooseLargest c t 8 := by
    have choose := choose_largest (w := w) (amount 0) (amount 1) (amount 2) count0 count1 countC fitAll
    have same : (Simultaneous.majority q (List.finRange M)).val =
        if amount 1 ≤ amount 0 then (if amount 2 ≤ amount 0 then 0 else 2)
        else if amount 2 ≤ amount 1 then 1 else 2 := by
      unfold Simultaneous.majority
      change ((if amount 1 ≤ amount 0 then (if amount 2 ≤ amount 0 then 0 else 2)
        else if amount 2 ≤ amount 1 then 1 else 2) : Fin 3).val = _
      split <;> split <;> rfl
    simpa only [t, same] using choose
  have run : Exec w majorityProgram s t _ := runA.seq (runB.seq (runC.seq out))
  refine ⟨t, _, run, by omega, by simp [t], arrC.trans (arrB.trans arrA), ?_⟩
  intro j outside
  have ne (r : ℕ) (lo : 469 ≤ r) (hi : r ≤ 475) : j ≠ r := by
    rcases outside with h | h
    · exact (h.trans_le lo).ne
    · exact (hi.trans_lt h).ne.symm
  apply run.regs_eq_of_not_mem_writtenRegs
  simp [majorityProgram, partitionCount, countStep, forUp, chooseLargest,
    ne 469 le_rfl (by decide), ne 470 (by decide) (by decide), ne 471 (by decide) (by decide),
    ne 472 (by decide) (by decide), ne 473 (by decide) (by decide)]

end DFlat.Ram.Vote
