import RamPeelMemory
import GraphMinor.Compute.PlanarityRamSolveList

/-! Reindex the peeling records by original ring number. A component has
at most one incoming ring, whose stored index is one based. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

structure OwnerIndex {N m : ℕ} (T : Tree N m) (p : Status N m) (s : State) : Prop where
  parent : ∀ i : Fin m, (s.arrs 625)[i.val]? = some (T.parent i).val
  child : ∀ i : Fin m, (s.arrs 626)[i.val]? = some (T.child i).val
  position : ∀ j : Fin p.output.length, (s.arrs 627)[(p.output.get j).val]? = some j.val
  incoming : ∀ i : Fin m, (s.arrs 628)[(T.child i).val]? = some (i.val+1)
  noIncoming : ∀ x : Fin N, (∀ i, T.child i ≠ x) → (s.arrs 628)[x.val]? = some 0

private def indexEdge : Cmd :=
  .seq (.assign 634 (.read 613 (.reg 633)))
    (.seq (.assign 635 (.read 615 (.reg 633)))
      (.seq (.assign 636 (.read 614 (.reg 633)))
        (.seq (.write 625 (.reg 634) (.reg 635))
          (.seq (.write 626 (.reg 634) (.reg 636))
            (.seq (.write 627 (.reg 634) (.reg 633))
              (.write 628 (.reg 636) (.op .add (.reg 634) (.const 1))))))))

def ownerIndexProgram : Cmd :=
  .seq (.alloc 625 (.reg 600))
    (.seq (.alloc 626 (.reg 600))
      (.seq (.alloc 627 (.reg 600))
        (.seq (.alloc 628 (.reg 30))
          (.seq (.assign 633 (.const 0)) (forUp 633 (.reg 600) indexEdge)))))

variable {N m w : ℕ} {s : State} {T : Tree N m} {p : Status N m}

private theorem readReg {u : State} {r x : ℕ} (eq : u.regs r = x) (fit : x < 2^w) :
    (Expr.reg r).eval w u = some x := by simp [eq,fit]

private def indexedState (s : State) (T : Tree N m) (i : Fin m) (j : ℕ) : State :=
  let a := ((s.setReg 634 i.val).setReg 635 (T.parent i).val).setReg 636 (T.child i).val
  let b := a.writeArr 625 i.val (T.parent i).val
  let c := b.writeArr 626 i.val (T.child i).val
  let d := c.writeArr 627 i.val j
  d.writeArr 628 (T.child i).val (i.val+1)

private theorem index_edge (i : Fin m) {j : ℕ} (lj : j < m) (atJ : s.regs 633 = j)
    (edge : (s.arrs 613)[j]? = some i.val)
    (parent : (s.arrs 615)[j]? = some (T.parent i).val)
    (child : (s.arrs 614)[j]? = some (T.child i).val)
    (cap625 : (s.arrs 625).length = m) (cap626 : (s.arrs 626).length = m)
    (cap627 : (s.arrs 627).length = m) (cap628 : (s.arrs 628).length = N)
    (fit : N+m+20 < 2^w) : Exec w indexEdge s (indexedState s T i j) 23 := by
  have loc := readReg atJ (show j < 2^w by omega)
  have idWord := eval_read loc edge (show i.val < 2^w by omega)
  let a := s.setReg 634 i.val
  have locA : (Expr.reg 633).eval w a = some j := loc
  have parentWord := eval_read locA parent ((T.parent i).isLt.trans (by omega))
  let b := a.setReg 635 (T.parent i).val
  have locB : (Expr.reg 633).eval w b = some j := loc
  have childWord := eval_read locB child ((T.child i).isLt.trans (by omega))
  let c := b.setReg 636 (T.child i).val
  have idC : (Expr.reg 634).eval w c = some i.val := by simp [c,b,a,show i.val < 2^w by omega]
  have parentC : (Expr.reg 635).eval w c = some (T.parent i).val :=
    by simp [c,b,show (T.parent i).val < 2^w by omega]
  have childC : (Expr.reg 636).eval w c = some (T.child i).val :=
    by simp [c,show (T.child i).val < 2^w by omega]
  let d := c.writeArr 625 i.val (T.parent i).val
  let e := d.writeArr 626 i.val (T.child i).val
  let z := e.writeArr 627 i.val j
  have atD : (Expr.reg 634).eval w d = some i.val := idC
  have atE : (Expr.reg 634).eval w e = some i.val := idC
  have atZ : (Expr.reg 634).eval w z = some i.val := idC
  have childD : (Expr.reg 636).eval w d = some (T.child i).val := childC
  have childZ : (Expr.reg 636).eval w z = some (T.child i).val := childC
  have locE : (Expr.reg 633).eval w e = some j := loc
  have add := (eval_op (bop := .add) atZ (eval_const (show 1 < 2^w by omega))).trans
    (binop_add (show i.val+1 < 2^w by omega))
  have put625 : Exec w (.write 625 (.reg 634) (.reg 635)) c d 3 :=
    .write idC parentC (cap625.symm ▸ i.isLt)
  have put626 : Exec w (.write 626 (.reg 634) (.reg 636)) d e 3 :=
    .write atD childD (by simp [d,c,b,a,cap626,i.isLt])
  have put627 : Exec w (.write 627 (.reg 634) (.reg 633)) e z 3 :=
    .write atE locE (by simp [e,d,c,b,a,cap627,i.isLt])
  have put628 : Exec w (.write 628 (.reg 636) (.op .add (.reg 634) (.const 1))) z
      (indexedState s T i j) 5 :=
    Exec.write (a := 628) childZ add (by simp [z,e,d,c,b,a,cap628,(T.child i).isLt])
  exact (Exec.assign idWord).seq ((Exec.assign parentWord).seq ((Exec.assign childWord).seq
    (put625.seq (put626.seq (put627.seq put628)))))

theorem ram_owner_index (memory : Memory T p s) (all : p.output.Perm (List.finRange m))
    (order : s.regs 30 = N) (count : s.regs 600 = m) (fit : N+m+20 < 2^w) :
    ∃ t time, Exec w ownerIndexProgram s t time ∧ time ≤ N+33*m+9 ∧ OwnerIndex T p t ∧
      (∀ j, j ≠ 625 → j ≠ 626 → j ≠ 627 → j ≠ 628 → t.arrs j = s.arrs j) ∧
      ∀ j, j < 633 ∨ 636 < j → t.regs j = s.regs j := by
  have outLen : p.output.length = m := all.length_eq.trans List.length_finRange
  have nd : p.output.Nodup := all.nodup_iff.mpr (List.nodup_finRange _)
  let Prefix (k : ℕ) (u : State) :=
    ∀ j : Fin p.output.length, j.val < k →
      let i := p.output.get j
      (u.arrs 625)[i.val]? = some (T.parent i).val ∧
      (u.arrs 626)[i.val]? = some (T.child i).val ∧
      (u.arrs 627)[i.val]? = some j.val ∧
      (u.arrs 628)[(T.child i).val]? = some (i.val+1)
  let Zeros (k : ℕ) (u : State) :=
    ∀ x : Fin N, (∀ j : Fin p.output.length, j.val < k → T.child (p.output.get j) ≠ x) →
      (u.arrs 628)[x.val]? = some 0
  let I (k : ℕ) (u : State) :=
    u.regs 633 = k ∧ u.regs 600 = m ∧
    (u.arrs 625).length = m ∧ (u.arrs 626).length = m ∧
    (u.arrs 627).length = m ∧ (u.arrs 628).length = N ∧
    u.arrs 613 = s.arrs 613 ∧ u.arrs 614 = s.arrs 614 ∧ u.arrs 615 = s.arrs 615 ∧
    Prefix k u ∧ Zeros k u
  let a := s.setArr 625 (List.replicate m 0)
  let b := a.setArr 626 (List.replicate m 0)
  let c := b.setArr 627 (List.replicate m 0)
  let d := c.setArr 628 (List.replicate N 0)
  let init := d.setReg 633 0
  have start : I 0 init := by
    refine ⟨by simp [init], count, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [Prefix], ?_⟩
    · simp [init,d,c,b,a]
    · simp [init,d,c,b,a]
    · simp [init,d,c,b,a]
    · simp [init,d,c,b,a]
    · simp [init,d,c,b,a]
    · simp [init,d,c,b,a]
    · simp [init,d,c,b,a]
    · intro x _
      simp [init,d,c,b,a,x.isLt]
  have test (j : ℕ) (_ : j ≤ m) (u : State) (h : I j u) :
      u.regs 633 = j ∧ (Expr.reg 600).eval w u = some m :=
    ⟨h.1, readReg h.2.1 (by omega)⟩
  have step : ∀ j < m, ⦃I j⦄[w] indexEdge ⦃fun t => I (j+1) (t.setReg 633 (j+1)) ∧
      t.regs 633 = j⦄ ≤ fun _ => 23 := by
    rintro j hj u ⟨pos,cnt,l625,l626,l627,l628,a613,a614,a615,prev,zero⟩
    let x : Fin p.output.length := ⟨j,outLen.symm ▸ hj⟩
    let i := p.output.get x
    have rl : (u.arrs 613)[j]? = some i.val := a613.symm ▸ memory.edge x
    have rp : (u.arrs 615)[j]? = some (T.parent i).val := a615.symm ▸ memory.parent x
    have rc : (u.arrs 614)[j]? = some (T.child i).val := a614.symm ▸ memory.child x
    have run := index_edge i hj pos rl rp rc l625 l626 l627 l628 fit
    let t := indexedState u T i j
    have set625 : (t.arrs 625) = (u.arrs 625).set i.val (T.parent i).val := by simp [t,indexedState]
    have set626 : (t.arrs 626) = (u.arrs 626).set i.val (T.child i).val := by simp [t,indexedState]
    have set627 : (t.arrs 627) = (u.arrs 627).set i.val j := by simp [t,indexedState]
    have set628 : (t.arrs 628) = (u.arrs 628).set (T.child i).val (i.val+1) := by simp [t,indexedState]
    refine ⟨t,23,run,le_rfl,⟨by simp,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    · simpa [t,indexedState] using cnt
    · simpa [t,indexedState] using l625
    · simpa [t,indexedState] using l626
    · simpa [t,indexedState] using l627
    · simpa [t,indexedState] using l628
    · simpa [t,indexedState] using a613
    · simpa [t,indexedState] using a614
    · simpa [t,indexedState] using a615
    · intro y hy
      simp only [State.setReg_arrs,set625,set626,set627,set628]
      by_cases early : y.val < j
      · have ne : i ≠ p.output.get y := fun same =>
          (Nat.ne_of_gt early) (congrArg Fin.val (nd.get_inj_iff.mp same))
        have neId : i.val ≠ (p.output.get y).val := fun h => ne (Fin.ext h)
        have neChild : (T.child i).val ≠ (T.child (p.output.get y)).val := fun h =>
          ne (T.child_injective (Fin.ext h))
        rw [List.getElem?_set_ne neId, List.getElem?_set_ne neId,
          List.getElem?_set_ne neId, List.getElem?_set_ne neChild]
        exact prev y early
      · have same : y = x := Fin.ext (show y.val = x.val by dsimp [x]; omega)
        subst y
        refine ⟨List.getElem?_set_self (l625.symm ▸ i.isLt),
          List.getElem?_set_self (l626.symm ▸ i.isLt), List.getElem?_set_self (l627.symm ▸ i.isLt),
          List.getElem?_set_self (l628.symm ▸ (T.child i).isLt)⟩
    · intro y absent
      rw [State.setReg_arrs,set628, List.getElem?_set_ne (fun h => absent x (by dsimp [x]; omega) (Fin.ext h))]
      exact zero y (fun x h => absent x (by omega))
    · simpa [t,indexedState] using pos
  obtain ⟨t,time,loop,cost,_,_,_,_,_,_,_,_,_,filled,zeros⟩ :=
    Triple.forUp_const I m 23 (by omega) (by omega) test step _ start
  have mFit : m < 2^w := by omega
  have readM := readReg count mFit
  have readN := readReg order (show N < 2^w by omega)
  have allocA : Exec w (.alloc 625 (.reg 600)) s a (1+m) := .alloc readM
  have allocB : Exec w (.alloc 626 (.reg 600)) a b (1+m) := .alloc (show _ from readM)
  have allocC : Exec w (.alloc 627 (.reg 600)) b c (1+m) := .alloc (show _ from readM)
  have allocD : Exec w (.alloc 628 (.reg 30)) c d (1+N) := .alloc (show _ from readN)
  have boot : Exec w (.assign 633 (.const 0)) d init 2 := exec_setc (by omega)
  have run : Exec w ownerIndexProgram s t ((1+m)+((1+m)+((1+m)+((1+N)+(2+time))))) :=
    allocA.seq (allocB.seq (allocC.seq (allocD.seq (boot.seq loop))))
  have get (i : Fin m) : ∃ j : Fin p.output.length, p.output.get j = i := by
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (all.mem_iff.mpr (List.mem_finRange i))
    exact ⟨⟨j,hj⟩,eq⟩
  have cells (i : Fin m) :
      (t.arrs 625)[i.val]? = some (T.parent i).val ∧
      (t.arrs 626)[i.val]? = some (T.child i).val ∧
      (t.arrs 628)[(T.child i).val]? = some (i.val+1) := by
    obtain ⟨j,rfl⟩ := get i
    obtain ⟨p,c,_,h⟩ := filled j (j.isLt.trans_le outLen.le)
    exact ⟨p,c,h⟩
  change time ≤ 3+m*30 at cost
  refine ⟨t,_,run,by omega,⟨fun i => (cells i).1,fun i => (cells i).2.1,
    fun j => (filled j (j.isLt.trans_le outLen.le)).2.2.1, fun i => (cells i).2.2,
    fun x absent => zeros x (fun j _ => absent _)⟩,?_ ,?_⟩
  · intro j h₀ h₁ h₂ h₃
    apply run.arrs_eq_of_not_mem_writtenArrs
    simp [ownerIndexProgram,indexEdge,forUp,h₀,h₁,h₂,h₃]
  · intro j h
    have ne (k : ℕ) (lo : 633 ≤ k) (hi : k ≤ 636) : j ≠ k := by
      rcases h with h | h
      · exact (h.trans_le lo).ne
      · exact (hi.trans_lt h).ne.symm
    apply run.regs_eq_of_not_mem_writtenRegs
    simp [ownerIndexProgram,indexEdge,forUp,ne 633 le_rfl (by decide),
      ne 634 (by decide) (by decide),ne 635 (by decide) (by decide),ne 636 (by decide) le_rfl]

end DFlat.Ram.Peel
