import RamBucketCount

/-! Convert the counts to starts and initialize a separate write cursor
for each bucket. -/

namespace DFlat.Ram.Buckets
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

variable {w k N : Nat} {s : State} {key : Fin k → Fin N}

structure BucketStarts (key : Fin k → Fin N) (s : State) : Prop where
  startLength : (s.arrs 621).length = N
  cursorLength : (s.arrs 624).length = N
  starts : ∀ x : Fin N, (s.arrs 621)[x.val]? = some (start key x)
  cursors : ∀ x : Fin N, (s.arrs 624)[x.val]? = some (start key x)

private def offsetStep : Cmd :=
  .seq (.write 621 (.reg 622) (.reg 623)) (.seq (.write 624 (.reg 622) (.reg 623))
    (.assign 623 (.op .add (.reg 623) (.read 620 (.reg 622)))))

def bucketOffsets : Cmd :=
  .seq (.alloc 621 (.reg 30)) (.seq (.alloc 624 (.reg 30))
    (.seq (.assign 622 (.const 0)) (.seq (.assign 623 (.const 0)) (forUp 622 (.reg 30) offsetStep))))

private theorem offset_step_exec (x : Fin N) (width : N+k+100 < 2^w)
    (idx : s.regs 622 = x.val) (total : s.regs 623 = start key x)
    (count : (s.arrs 620)[x.val]? = some (bucket key x).length)
    (starts : (s.arrs 621).length = N) (cursors : (s.arrs 624).length = N) :
    Exec w offsetStep s
      (((s.writeArr 621 x.val (start key x)).writeArr 624 x.val (start key x)).setReg 623
        (offset (bucketWords key) (x.val+1))) 11 := by
  let a := s.writeArr 621 x.val (start key x)
  let b := a.writeArr 624 x.val (start key x)
  have room := bucket_room key x
  have xFit := x.isLt
  have pos : (Expr.reg 622).eval w s = some x.val := by simp [idx,show x.val < 2^w by omega]
  have sum : (Expr.reg 623).eval w s = some (start key x) := by
    simp [total,show start key x < 2^w by omega]
  have countWord : (Expr.read 620 (.reg 622)).eval w b = some (bucket key x).length :=
    eval_read pos (by simpa [a,b] using count) (by omega)
  have sumB : (Expr.reg 623).eval w b = some (start key x) := sum
  have inc : (Expr.op .add (.reg 623) (.read 620 (.reg 622))).eval w b =
      some (offset (bucketWords key) (x.val+1)) := by
    rw [← bucket_stop key x]
    exact (eval_op sumB countWord).trans (binop_add (by omega))
  have putStart : Exec w (.write 621 (.reg 622) (.reg 623)) s a 3 := .write pos sum (starts.symm ▸ x.isLt)
  have putCursor : Exec w (.write 624 (.reg 622) (.reg 623)) a b 3 :=
    .write pos sum (by simp [a,cursors])
  exact putStart.seq (putCursor.seq (.assign inc))

theorem ram_bucket_offsets (counts : BucketCounts key k s) (order : s.regs 30 = N)
    (width : N+k+100 < 2^w) :
    ∃ t time, Exec w bucketOffsets s t time ∧ time ≤ 20*(N+1) ∧ BucketStarts key t ∧
      (∀ a : Arr, a ≠ 621 → a ≠ 624 → t.arrs a = s.arrs a) ∧
      ∀ r : Reg, r ≠ 622 → r ≠ 623 → t.regs r = s.regs r := by
  let a := s.setArr 621 (List.replicate N 0)
  let b := a.setArr 624 (List.replicate N 0)
  let c := b.setReg 622 0
  let initial := c.setReg 623 0
  let Inv (i : Nat) (u : State) : Prop :=
    u.regs 622 = i ∧ u.regs 623 = offset (bucketWords key) i ∧
      (u.arrs 621).length = N ∧ (u.arrs 624).length = N ∧
      (∀ x : Fin N, x.val < i → (u.arrs 621)[x.val]? = some (start key x) ∧
        (u.arrs 624)[x.val]? = some (start key x)) ∧
      (∀ a : Arr, a ≠ 621 → a ≠ 624 → u.arrs a = s.arrs a) ∧
      ∀ r : Reg, r ≠ 622 → r ≠ 623 → u.regs r = s.regs r
  have ready : Inv 0 initial := by
    refine ⟨rfl,by simp [initial,offset_zero],by simp [initial,c,b,a],by simp [initial,c,b],?_,?_,?_⟩
    · intro x hx; omega
    · intro j h₁ h₂; simp [initial,c,b,a,h₁,h₂]
    · intro r h₁ h₂; simp [initial,c,b,a,h₁,h₂]
  have nFit : N < 2^w := by omega
  have test (i : Nat) (_ : i ≤ N) (u : State) (h : Inv i u) :
      u.regs 622 = i ∧ (Expr.reg 30).eval w u = some N := by
    exact ⟨h.1,by simp [(h.2.2.2.2.2.2 30 (by decide) (by decide)).trans order,nFit]⟩
  have body : ∀ i < N, ⦃Inv i⦄[w] offsetStep
      ⦃fun t => Inv (i+1) (t.setReg 622 (i+1)) ∧ t.regs 622 = i⦄ ≤ fun _ => 11 := by
    rintro i hi u ⟨cursor,total,loLen,ptrLen,before,arrays,regs⟩
    let x : Fin N := ⟨i,hi⟩
    let t := ((u.writeArr 621 i (start key x)).writeArr 624 i (start key x)).setReg 623
      (offset (bucketWords key) (i+1))
    have read : (u.arrs 620)[i]? = some (bucket key x).length := by
      rw [arrays 620 (by decide) (by decide)]
      simpa only [bucket_full] using counts.atCount x
    have go := offset_step_exec x width cursor total read loLen ptrLen
    refine ⟨t,11,go,le_rfl,⟨rfl,rfl,?_,?_,?_,?_,?_⟩,cursor⟩
    · simp [t,loLen]
    · simp [t,ptrLen]
    · intro y hy
      have atLo : (t.arrs 621)[y.val]? = ((u.arrs 621).set i (start key x))[y.val]? := by simp [t]
      have atPtr : (t.arrs 624)[y.val]? = ((u.arrs 624).set i (start key x))[y.val]? := by simp [t]
      change (t.arrs 621)[y.val]? = _ ∧ (t.arrs 624)[y.val]? = _
      rw [atLo,atPtr]
      by_cases same : y.val = i
      · have eq : y = x := Fin.ext same
        subst y
        exact ⟨List.getElem?_set_self (loLen.symm ▸ hi),List.getElem?_set_self (ptrLen.symm ▸ hi)⟩
      · rw [List.getElem?_set_ne (Ne.symm same),List.getElem?_set_ne (Ne.symm same)]
        exact before y (by omega)
    · intro j ne₁ ne₂; simpa [t,ne₁,ne₂] using arrays j ne₁ ne₂
    · intro r ne₁ ne₂; simpa [t,ne₁,ne₂] using regs r ne₁ ne₂
  obtain ⟨t,kTime,loop,time,_,_,loLen,ptrLen,reads,arrays,regs⟩ :=
    Triple.forUp_const Inv N 11 (by omega) nFit test body _ ready
  have size : (Expr.reg 30).eval w s = some N := by simp [order,nFit]
  have allocA : Exec w (.alloc 621 (.reg 30)) s a (1+N) := .alloc size
  have allocB : Exec w (.alloc 624 (.reg 30)) a b (1+N) := .alloc size
  have zero : 0 < 2^w := by omega
  have resetIdx : Exec w (.assign 622 (.const 0)) b c 2 := exec_setc zero
  have resetSum : Exec w (.assign 623 (.const 0)) c initial 2 := exec_setc zero
  refine ⟨t,_,allocA.seq (allocB.seq (resetIdx.seq (resetSum.seq loop))),?_,
    ⟨loLen,ptrLen,fun x => (reads x x.isLt).1,fun x => (reads x x.isLt).2⟩,arrays,regs⟩
  change kTime ≤ 3+N*18 at time
  omega

end DFlat.Ram.Buckets
