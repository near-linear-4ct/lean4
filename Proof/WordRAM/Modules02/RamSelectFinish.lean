import RamPickPass

/-! Save the cycle pass and choose between the cycle and patch results. -/

namespace DFlat.Ram.Local
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

def save : Cmd := .seq (.assign 148 (.reg 136)) (.assign 149 (.reg 138))

theorem save_spec {w : Nat} {s : State} (words : s.regs 136 < 2^w) (count : s.regs 138 < 2^w) :
    ∃ t k, Exec w save s t k ∧ k ≤ 20 ∧ t.arrs = s.arrs ∧
      t.regs 30 = s.regs 30 ∧ t.regs 37 = s.regs 37 ∧
      t.regs 148 = s.regs 136 ∧ t.regs 149 = s.regs 138 := by
  let u := s.setReg 148 (s.regs 136)
  let t := u.setReg 149 (s.regs 138)
  have readCount : (Expr.reg 138).eval w u = some (s.regs 138) := by
    simp [u, checkWord_of_lt count]
  have run : Exec w save s t 4 := (exec_mov words).seq (.assign readCount)
  exact ⟨t,4,run,by decide,rfl,by simp [t,u],by simp [t,u],by simp [t,u],rfl⟩

private def selected (patch : Bool) : Cmd :=
  .seq (.assign 146 (.const patch.toNat))
    (.seq (.assign 147 (.reg (if patch then 136 else 148)))
      (.assign 145 (.reg (if patch then 138 else 149))))

/-- On a tie, use the saved cycle result. -/
def finish : Cmd := .ite (.op .lt (.reg 149) (.reg 138)) (selected true) (selected false)

private theorem selected_spec {w : Nat} {s : State} (patch : Bool) (wide : 1 < 2^w)
    (words : s.regs (if patch then 136 else 148) < 2^w)
    (count : s.regs (if patch then 138 else 149) < 2^w) :
    ∃ t, Exec w (selected patch) s t 6 ∧ t.arrs = s.arrs ∧
      t.regs 30 = s.regs 30 ∧ t.regs 37 = s.regs 37 ∧
      t.regs 145 = s.regs (if patch then 138 else 149) ∧ t.regs 146 = patch.toNat ∧
      t.regs 147 = s.regs (if patch then 136 else 148) := by
  let srcWords : Reg := if patch then 136 else 148
  let srcCount : Reg := if patch then 138 else 149
  let u := s.setReg 146 patch.toNat
  let v := u.setReg 147 (s.regs srcWords)
  let t := v.setReg 145 (s.regs srcCount)
  have readWords : (Expr.reg srcWords).eval w u = some (s.regs srcWords) := by
    have keep : srcWords ≠ 146 := by cases patch <;> decide
    simp [u, keep]
    exact words
  have readCount : (Expr.reg srcCount).eval w v = some (s.regs srcCount) := by
    have keepFlag : srcCount ≠ 146 := by cases patch <;> decide
    have keepWords : srcCount ≠ 147 := by cases patch <;> decide
    simp [v, u, keepFlag, keepWords]
    exact count
  have flag : Exec w (.assign 146 (.const patch.toNat)) s u 2 :=
    exec_setc (Nat.lt_of_le_of_lt (Bool.toNat_le _) wide)
  have run : Exec w (selected patch) s t 6 := flag.seq ((Exec.assign readWords).seq (.assign readCount))
  exact ⟨t,run,rfl,by simp [t,v,u],by simp [t,v,u],rfl,by simp [t,v,u],by simp [t,v,srcWords]⟩

theorem finish_spec {w : Nat} {s : State} (wide : 1 < 2^w)
    (cycleWords : s.regs 148 < 2^w) (cycleCount : s.regs 149 < 2^w)
    (patchWords : s.regs 136 < 2^w) (patchCount : s.regs 138 < 2^w) :
    ∃ t k, Exec w finish s t k ∧ k ≤ 20 ∧ t.arrs = s.arrs ∧
      t.regs 30 = s.regs 30 ∧ t.regs 37 = s.regs 37 ∧
      t.regs 145 = (if s.regs 149 < s.regs 138 then s.regs 138 else s.regs 149) ∧
      t.regs 146 = (if s.regs 149 < s.regs 138 then 1 else 0) ∧
      t.regs 147 = (if s.regs 149 < s.regs 138 then s.regs 136 else s.regs 148) := by
  have test : (Expr.op .lt (.reg 149) (.reg 138)).eval w s =
      some (if s.regs 149 < s.regs 138 then 1 else 0) :=
    (eval_op (eval_reg cycleCount) (eval_reg patchCount)).trans (binop_lt wide)
  by_cases better : s.regs 149 < s.regs 138
  · obtain ⟨t,run,values⟩ := selected_spec true wide patchWords patchCount
    rw [ite_eq_left better] at test
    refine ⟨t,9,Exec.ite_true test (by decide) run,by decide,?_⟩
    simpa [better] using values
  · obtain ⟨t,run,values⟩ := selected_spec false wide cycleWords cycleCount
    rw [ite_eq_right better] at test
    refine ⟨t,9,Exec.ite_false test run,by decide,?_⟩
    simpa [better] using values

end DFlat.Ram.Local
