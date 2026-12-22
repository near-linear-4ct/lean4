import RamKempeGraph

/-! Move an arbitrary fixed command's workspace away from a reserved
register while retaining all lower register numbers. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute KempeGraph

private def replacement (r : Reg) (cmd : Cmd) : Reg := cmd.writtenRegs.sup id+r+1
private def permutation (r : Reg) (cmd : Cmd) : Reg ≃ Reg := Equiv.swap r (replacement r cmd)

def protectReg (r : Reg) (cmd : Cmd) : Cmd := relocateCmd (permutation r cmd) (Equiv.refl _) cmd

def protectState (r : Reg) (cmd : Cmd) (s : State) : State :=
  relocateState (permutation r cmd) (Equiv.refl _) s

private theorem reg_written (a : Reg) (cmd : Cmd) (p : Reg ≃ Reg) :
    a ∈ (relocateCmd p (Equiv.refl _) cmd).writtenRegs ↔ p.symm a ∈ cmd.writtenRegs := by
  induction cmd <;>
    simp only [relocateCmd,Cmd.writtenRegs,Finset.notMem_empty,Finset.mem_singleton,
      Finset.mem_union,Equiv.symm_apply_eq] at * <;> simp_all

theorem protectReg_frame (r : Reg) (cmd : Cmd) : r ∉ (protectReg r cmd).writtenRegs := by
  unfold protectReg
  rw [reg_written r,show (permutation r cmd).symm r = replacement r cmd by simp [permutation]]
  intro mem
  have one : replacement r cmd ≤ cmd.writtenRegs.sup id := Finset.le_sup (f := id) mem
  exact (Nat.not_le_of_lt ((Nat.le_add_right _ r).trans_lt (Nat.lt_succ_self _))) one

@[simp] theorem protectState_arrs (r : Reg) (cmd : Cmd) (s : State) :
    (protectState r cmd s).arrs = s.arrs := rfl

theorem protectState_reg (r a : Reg) (cmd : Cmd) (s : State) (low : a < r) :
    (protectState r cmd s).regs a = s.regs a := by
  have bound : r < replacement r cmd := (Nat.le_add_left _ _).trans_lt (Nat.lt_succ_self _)
  exact congrArg s.regs (Equiv.swap_apply_of_ne_of_ne low.ne (low.trans bound).ne)

theorem protectReg_exec {w time : Nat} {s t : State} {r : Reg} {cmd : Cmd}
    (run : Exec w cmd (protectState r cmd s) t time) :
    Exec w (protectReg r cmd) s (protectState r cmd t) time := by
  let p := permutation r cmd
  have eq : relocateState p (Equiv.refl _) (protectState r cmd s) = s := by
    refine State.ext (funext fun i => ?_) rfl
    exact congrArg s.regs (p.apply_symm_apply i)
  have moved := relocate_exec p (Equiv.refl _) run
  rw [eq] at moved
  exact moved

end DFlat.Ram.Physical
