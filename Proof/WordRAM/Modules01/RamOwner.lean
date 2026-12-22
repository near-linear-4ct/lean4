import RamOwnerIndex

/-! Assign each old vertex to the component that owns it. A ring vertex
belongs to the parent component of that incoming ring. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

def owner {N m : ℕ} (T : Tree N m) (ringTable : Fin N → Option (Fin m))
    (label : Fin N → Fin N) (x : Fin N) : Fin N :=
  (ringTable x).elim (label x) T.parent

structure OwnerTables {N m : ℕ} (T : Tree N m) (p : Status N m)
    (ringTable : Fin N → Option (Fin m)) (label : Fin N → Fin N) (s : State) : Prop
    extends OwnerIndex T p s where
  owner : ∀ x : Fin N, (s.arrs 629)[x.val]? = some (Peel.owner T ringTable label x).val

private def parentLabel : Expr := .read 625 (.op .sub (.reg 634) (.const 1))
private def plainLabel : Expr := .read 603 (.reg 633)
private def ownerStep : Cmd :=
  .seq (.assign 634 (.read 602 (.reg 633)))
    (.ite (.reg 634) (.write 629 (.reg 633) parentLabel) (.write 629 (.reg 633) plainLabel))

private def ownerScan : Cmd :=
  .seq (.alloc 629 (.reg 30))
    (.seq (.assign 633 (.const 0)) (forUp 633 (.reg 30) ownerStep))

def ownerProgram : Cmd := .seq ownerIndexProgram ownerScan

variable {N m w : ℕ} {s : State} {T : Tree N m} {p : Status N m}
    {ringTable : Fin N → Option (Fin m)} {label : Fin N → Fin N}

private theorem readReg {u : State} {r x : ℕ} (eq : u.regs r = x) (fit : x < 2^w) :
    (Expr.reg r).eval w u = some x := by simp [eq,fit]

private theorem owner_step (x : Fin N) (loc : s.regs 633 = x.val)
    (atRing : (s.arrs 602)[x.val]? = some ((ringTable x).elim 0 (fun i => i.val+1)))
    (atLabel : ringTable x = none → (s.arrs 603)[x.val]? = some (label x).val)
    (atParent : ∀ i : Fin m, (s.arrs 625)[i.val]? = some (T.parent i).val)
    (capacity : (s.arrs 629).length = N) (fit : N+m+20 < 2^w) :
    ∃ t time, Exec w ownerStep s t time ∧ time ≤ 10 ∧
      t.arrs 629 = (s.arrs 629).set x.val (owner T ringTable label x).val ∧
      (∀ j, j ≠ 629 → t.arrs j = s.arrs j) ∧
      ∀ j, j ≠ 634 → t.regs j = s.regs j := by
  let code := (ringTable x).elim 0 (fun i => i.val+1)
  let u := s.setReg 634 code
  have codeFit : code < 2^w := by
    cases h : ringTable x with
    | none => simp [code,h]
    | some i => change (ringTable x).elim _ _ < _; rw [h]; simp; omega
  have addr := readReg loc (show x.val < 2^w by omega)
  have lookup : Exec w (.assign 634 (.read 602 (.reg 633))) s u 3 :=
    .assign (eval_read addr atRing codeFit)
  have locU : (Expr.reg 633).eval w u = some x.val := by simpa [u] using addr
  have test := readReg (u := u) (r := 634) (by simp [u]) codeFit
  have room : x.val < (u.arrs 629).length := capacity.symm ▸ x.isLt
  cases h : ringTable x with
  | none =>
    have val : plainLabel.eval w u = some (label x).val :=
      eval_read locU (atLabel h) ((label x).isLt.trans (by omega))
    have run : Exec w ownerStep s (u.writeArr 629 x.val (label x).val) 8 :=
      lookup.seq (.ite_false (by simpa [code,h] using test) (.write locU val room))
    refine ⟨_,_,run,by decide,?_,?_,?_⟩
    · simp [u,owner,h]
    · intro j ne; simp [u,ne]
    · intro j ne; simp [u,ne]
  | some i =>
    have nonzero : code ≠ 0 := by simp [code,h]
    have edge : (Expr.op .sub (.reg 634) (.const 1)).eval w u = some i.val := by
      rw [eval_op test (eval_const (show 1 < 2^w by omega))]
      simp [BinOp.eval,BinOp.raw,code,h,show i.val < 2^w by omega]
    have val : parentLabel.eval w u = some (T.parent i).val :=
      eval_read edge (atParent i) ((T.parent i).isLt.trans (by omega))
    have run : Exec w ownerStep s (u.writeArr 629 x.val (T.parent i).val) 10 :=
      lookup.seq (.ite_true test nonzero (.write locU val room))
    refine ⟨_,_,run,le_rfl,?_,?_,?_⟩
    · simp [u,owner,h]
    · intro j ne; simp [u,ne]
    · intro j ne; simp [u,ne]

private theorem owner_scan (index : OwnerIndex T p s) (order : s.regs 30 = N)
    (ringWords : ∀ x, (s.arrs 602)[x.val]? = some ((ringTable x).elim 0 (fun i => i.val+1)))
    (labelWords : ∀ x, ringTable x = none → (s.arrs 603)[x.val]? = some (label x).val)
    (fit : N+m+20 < 2^w) :
    ∃ t time, Exec w ownerScan s t time ∧ time ≤ 18*N+6 ∧ OwnerTables T p ringTable label t ∧
      (∀ j, j ≠ 629 → t.arrs j = s.arrs j) ∧
      ∀ j, j ≠ 633 → j ≠ 634 → t.regs j = s.regs j := by
  let a := s.setArr 629 (List.replicate N 0)
  let init := a.setReg 633 0
  let I (k : ℕ) (u : State) :=
    u.regs 633 = k ∧ u.regs 30 = N ∧ (u.arrs 629).length = N ∧
    (∀ x : Fin N, x.val < k → (u.arrs 629)[x.val]? = some (owner T ringTable label x).val) ∧
    ∀ j, j ≠ 629 → u.arrs j = s.arrs j
  have start : I 0 init := by
    refine ⟨by simp [init], order, by simp [init,a], by simp, ?_⟩
    intro j ne
    simp [init,a,ne]
  have nFit : N < 2^w := by omega
  have test (k : ℕ) (_ : k ≤ N) (u : State) (h : I k u) :
      u.regs 633 = k ∧ (Expr.reg 30).eval w u = some N :=
    ⟨h.1,readReg h.2.1 nFit⟩
  have step : ∀ k < N, ⦃I k⦄[w] ownerStep ⦃fun t => I (k+1) (t.setReg 633 (k+1)) ∧
      t.regs 633 = k⦄ ≤ fun _ => 10 := by
    rintro k hk u ⟨cursor,order,size,known,keep⟩
    let x : Fin N := ⟨k,hk⟩
    have read : (u.arrs 602)[k]? = some ((ringTable x).elim 0 (fun i => i.val+1)) :=
      (keep 602 (by decide)).symm ▸ ringWords x
    obtain ⟨t,c,run,tm,set,arrs,regs⟩ := owner_step x cursor read
      (fun h => (keep 603 (by decide)).symm ▸ labelWords x h)
      (fun i => (keep 625 (by decide)).symm ▸ index.parent i) size fit
    refine ⟨t,c,run,tm,⟨by simp,?_ ,?_ ,?_ ,?_⟩,?_⟩
    · rw [State.setReg_regs_ne _ _ (by decide), regs 30 (by decide)]
      exact order
    · rw [State.setReg_arrs, set, List.length_set, size]
    · intro y hy
      rw [State.setReg_arrs, set]
      by_cases same : k = y.val
      · have eq : y = x := Fin.ext same.symm
        subst y
        exact List.getElem?_set_self (size.symm ▸ hk)
      · rw [List.getElem?_set_ne same]
        exact known y (by omega)
    · intro j h
      exact (arrs j h).trans (keep j h)
    · exact (regs 633 (by decide)).trans cursor
  obtain ⟨t,k,loop,cost,_,_,_,written,keep⟩ :=
    Triple.forUp_const I N 10 (by omega) nFit test step _ start
  have alloc : Exec w (.alloc 629 (.reg 30)) s a (1+N) := .alloc (readReg order nFit)
  have boot : Exec w (.assign 633 (.const 0)) a init 2 := exec_setc (by omega)
  have run : Exec w ownerScan s t (1+N+(2+k)) := alloc.seq (boot.seq loop)
  change k ≤ 3+N*17 at cost
  refine ⟨t,_,run,by omega,⟨⟨?_,?_,?_,?_,?_⟩,fun x => written x x.isLt⟩,keep,?_⟩
  · intro i; rw [keep 625 (by decide)]; exact index.parent i
  · intro i; rw [keep 626 (by decide)]; exact index.child i
  · intro i; rw [keep 627 (by decide)]; exact index.position i
  · intro i; rw [keep 628 (by decide)]; exact index.incoming i
  · intro x h; rw [keep 628 (by decide)]; exact index.noIncoming x h
  · intro j a b
    apply run.regs_eq_of_not_mem_writtenRegs
    simp [ownerScan,ownerStep,forUp,a,b]

theorem ram_owner (memory : Memory T p s) (all : p.output.Perm (List.finRange m))
    (order : s.regs 30 = N) (count : s.regs 600 = m) (small : m ≤ N) (fit : N+m+20 < 2^w)
    (ringWords : ∀ x, (s.arrs 602)[x.val]? = some ((ringTable x).elim 0 (fun i => i.val+1)))
    (labelWords : ∀ x, ringTable x = none → (s.arrs 603)[x.val]? = some (label x).val) :
    ∃ t time, Exec w ownerProgram s t time ∧ time ≤ 100*(N+1) ∧ OwnerTables T p ringTable label t ∧
      (∀ j, j ≠ 625 → j ≠ 626 → j ≠ 627 → j ≠ 628 → j ≠ 629 → t.arrs j = s.arrs j) ∧
      ∀ j, j < 633 ∨ 639 < j → t.regs j = s.regs j := by
  obtain ⟨u,k,first,tk,index,keep,regs⟩ := ram_owner_index memory all order count fit
  obtain ⟨t,l,second,tl,result,keepT,regsT⟩ :=
    owner_scan index ((regs 30 (by decide)).trans order)
      (fun x => (keep 602 (by decide) (by decide) (by decide) (by decide)).symm ▸ ringWords x)
      (fun x h => (keep 603 (by decide) (by decide) (by decide) (by decide)).symm ▸ labelWords x h) fit
  refine ⟨t,_,first.seq second,by omega,result,?_,?_⟩
  · intro j p c f g z
    exact (keepT j z).trans (keep j p c f g)
  · intro j h
    have ne (k : ℕ) (lo : 633 ≤ k) (hi : k ≤ 639) : j ≠ k := by
      rcases h with low | high
      · exact (low.trans_le lo).ne
      · exact (hi.trans_lt high).ne.symm
    exact (regsT j (ne 633 le_rfl (by decide)) (ne 634 (by decide) (by decide))).trans
      (regs j (h.imp id (fun h => (by decide : 636 < 639).trans h)))

end DFlat.Ram.Peel
