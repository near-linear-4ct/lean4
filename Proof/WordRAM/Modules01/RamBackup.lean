import RamProgress
import TransferRam

/-! Save and restore the live prefix of the fixed-width record list. -/
namespace DFlat.Ram.Batch
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

variable {α : Type} {N K w : Nat} {F : Format α N K} {xs : List α} {s : State}

structure Backup (F : Format α N K) (xs : List α) (s : State) : Prop where
  count : s.regs 499 = xs.length
  cap : 40*xs.length ≤ (s.arrs 404).length
  data : ∀ i : Fin xs.length, ∀ j : Fin 40,
    (s.arrs 404)[40*i.val+j.val]? = some (F.row (xs.get i) j)

private def recordSize (r : Reg) : Expr := .op .mul (.const 40) (.reg r)

private def copyRecords (r : Reg) (src dst : Arr) : Cmd :=
  .seq (.alloc dst (recordSize r)) (Parts.transfer (recordSize r) (.reg 94) (.read src (.reg 94)) dst)

def backup : Cmd := .seq (.assign 499 (.reg 455)) (copyRecords 455 403 404)
def restore : Cmd := .seq (copyRecords 499 404 403) (.assign 455 (.reg 499))

private theorem copy_rows {r : Reg} {src dst : Arr} (ne : src ≠ dst) (countReg : r ≠ 94)
    (size : s.regs r = xs.length)
    (records : ∀ i : Fin xs.length, ∀ j : Fin 40,
      (s.arrs src)[40*i.val+j.val]? = some (F.row (xs.get i) j))
    (fits : ∀ x ∈ xs, ∀ j, F.row x j < 2^w) (width : 40*xs.length+100 < 2^w) :
    ∃ t time, Exec w (copyRecords r src dst) s t time ∧ time ≤ 30*(40*xs.length)+20 ∧
      (t.arrs dst).length = 40*xs.length ∧
      (∀ i : Fin xs.length, ∀ j : Fin 40, (t.arrs dst)[40*i.val+j.val]? = some (F.row (xs.get i) j)) ∧
      (∀ a : Arr, a ≠ dst → t.arrs a = s.arrs a) ∧ ∀ r : Reg, r ≠ 94 → t.regs r = s.regs r := by
  let D := 40*xs.length
  let a := s.setArr dst (List.replicate D 0)
  let row (p : Fin D) : Fin xs.length := ⟨p.val/40,by have h : p.val < 40*xs.length := p.isLt; omega⟩
  let col (p : Fin D) : Fin 40 := ⟨p.val%40,Nat.mod_lt _ (by decide)⟩
  let word (p : Fin D) : Nat := F.row (xs.get (row p)) (col p)
  have lengthFit : D < 2^w := by dsimp [D]; omega
  have evalSize (u : State) (count : u.regs r = xs.length) : (recordSize r).eval w u = some D := by
    have read : (Expr.reg r).eval w u = some xs.length := by
      simp [count,show xs.length < 2^w by omega]
    exact (eval_op (eval_const (show 40 < 2^w by omega)) read).trans (checkWord_of_lt lengthFit)
  have alloc : Exec w (.alloc dst (recordSize r)) s a (3+D) := .alloc (evalSize s size)
  have loopSize (u : State) (keep : Parts.Frame dst a u) : (recordSize r).eval w u = some D :=
    evalSize u ((keep.2.2 r countReg).trans size)
  have args (p : Fin D) (u : State) (keep : Parts.Frame dst a u) (cursor : u.regs 94 = p.val) :
      (Expr.reg 94).eval w u = some p.val ∧ (Expr.read src (.reg 94)).eval w u = some (word p) := by
    have index : (Expr.reg 94).eval w u = some p.val := by simp [cursor,p.isLt.trans lengthFit]
    have atP : 40*(row p).val+(col p).val = p.val := by dsimp [row,col]; omega
    have value : (u.arrs src)[p.val]? = some (word p) := by
      rw [keep.1 src ne, State.setArr_arrs_ne _ _ ne, ← atP]
      exact records (row p) (col p)
    exact ⟨index,eval_read index value (fits _ (xs.get_mem _) _)⟩
  obtain ⟨t,k,run,cost,keep,cells,_⟩ := Parts.transfer_spec (target := dst) (a := a)
    (count := recordSize r) (index := .reg 94) (value := .read src (.reg 94)) Fin.val word
    lengthFit (by omega) (fun i => by simp [a]) Fin.val_injective
    (by change (3 : Nat) ≤ 8; decide) (by change (4 : Nat) ≤ 14; decide) loopSize args
  refine ⟨t,_,alloc.seq run,?_,by simpa [a,D] using keep.2.1,?_,?_,keep.2.2⟩
  · dsimp [D] at cost ⊢
    omega
  · intro i j
    let p : Fin D := ⟨40*i.val+j.val,by have := i.isLt; have := j.isLt; dsimp [D]; omega⟩
    have rowEq : row p = i := by
      apply Fin.ext
      change (40*i.val+j.val)/40 = i.val
      have := j.isLt
      omega
    have colEq : col p = j := by
      apply Fin.ext
      change (40*i.val+j.val)%40 = j.val
      have := j.isLt
      omega
    simpa only [p, word, rowEq, colEq] using cells p
  · intro j h
    exact (keep.1 j h).trans (State.setArr_arrs_ne _ _ h)

theorem ram_backup (stored : Stored F xs s) (fits : ∀ x ∈ xs, ∀ i, F.row x i < 2^w)
    (width : 40*xs.length+100 < 2^w) :
    ∃ t time, Exec w backup s t time ∧ time ≤ 1200*(xs.length+1) ∧ Backup F xs t ∧
      (∀ a : Arr, a ≠ 404 → t.arrs a = s.arrs a) ∧
      ∀ r : Reg, r ≠ 94 → r ≠ 499 → t.regs r = s.regs r := by
  let saved := s.setReg 499 xs.length
  have readCount : (Expr.reg 455).eval w s = some xs.length := by
    simp [stored.count,show xs.length < 2^w by omega]
  have saveCount : Exec w (.assign 499 (.reg 455)) s saved 2 := .assign readCount
  obtain ⟨t,time,run,cost,len,cells,arrs,regs⟩ := copy_rows (r := 455) (src := 403) (dst := 404) (s := saved)
    (by decide) (by decide) (show saved.regs 455 = xs.length from stored.count)
    (show ∀ i : Fin xs.length, ∀ j : Fin 40,
      (saved.arrs 403)[40*i.val+j.val]? = some (F.row (xs.get i) j) from stored.data) fits width
  refine ⟨t,_,saveCount.seq run,by omega,⟨regs 499 (by decide),len.ge,cells⟩,arrs,?_⟩
  intro r h94 h499
  exact (regs r h94).trans (State.setReg_regs_ne _ _ h499)

theorem ram_restore (saved : Backup F xs s) (fits : ∀ x ∈ xs, ∀ i, F.row x i < 2^w)
    (width : 40*xs.length+100 < 2^w) :
    ∃ t time, Exec w restore s t time ∧ time ≤ 1200*(xs.length+1) ∧ Stored F xs t ∧
      (∀ a : Arr, a ≠ 403 → t.arrs a = s.arrs a) ∧
      ∀ r : Reg, r ≠ 94 → r ≠ 455 → t.regs r = s.regs r := by
  obtain ⟨u,time,run,cost,len,cells,arrs,regs⟩ := copy_rows (r := 499) (src := 404) (dst := 403)
    (by decide) (by decide) saved.count saved.data fits width
  let t := u.setReg 455 xs.length
  have readCount : (Expr.reg 499).eval w u = some xs.length := by
    simp [(regs 499 (by decide)).trans saved.count,show xs.length < 2^w by omega]
  have restoreCount : Exec w (.assign 455 (.reg 499)) u t 2 := .assign readCount
  refine ⟨t,_,run.seq restoreCount,by omega,⟨rfl,len.ge,cells⟩,arrs,?_⟩
  intro r h94 h455
  exact (State.setReg_regs_ne _ _ h455).trans (regs r h94)

end DFlat.Ram.Batch
