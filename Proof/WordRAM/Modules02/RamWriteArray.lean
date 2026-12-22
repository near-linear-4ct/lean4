import TransferRam

/-! Write an array from a read-only expression indexed by register 94. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

def writeArray (count : Reg) (dst : Arr) (value : Expr) : Cmd :=
  .seq (.alloc dst (.reg count)) (Parts.transfer (.reg count) (.reg 94) value dst)

theorem ram_write_array {w k : Nat} {s : State} {count : Reg} {dst : Arr} {value : Expr}
    (words : Fin k → Nat) (countNe : count ≠ 94) (size : s.regs count = k)
    (fit : k < 2^w) (wide : 1 < 2^w) (fuel : Expr.cost value + 2 ≤ 14)
    (evalValue : ∀ (i : Fin k) (u : State), u.regs 94 = i.val →
      (∀ a, a ≠ dst → u.arrs a = s.arrs a) →
      (∀ r, r ≠ 94 → u.regs r = s.regs r) → value.eval w u = some (words i)) :
    ∃ t time, Exec w (writeArray count dst value) s t time ∧ time ≤ 30*(k+1) ∧
      (t.arrs dst).length = k ∧ (∀ i : Fin k, (t.arrs dst)[i.val]? = some (words i)) ∧
      (∀ a, a ≠ dst → t.arrs a = s.arrs a) ∧ ∀ r, r ≠ 94 → t.regs r = s.regs r := by
  let a := s.setArr dst (List.replicate k 0)
  have readCount : (Expr.reg count).eval w s = some k := by simp [size,fit]
  have alloc : Exec w (.alloc dst (.reg count)) s a (1+k) := .alloc readCount
  have args (i : Fin k) (u : State) (frame : Parts.Frame dst a u) (cur : u.regs 94 = i.val) :
      (Expr.reg 94).eval w u = some i.val ∧ value.eval w u = some (words i) := by
    refine ⟨by simp [cur,i.isLt.trans fit], evalValue i u cur ?_ ?_⟩
    · intro j h
      exact (frame.1 j h).trans (State.setArr_arrs_ne _ _ h)
    · exact frame.2.2
  obtain ⟨t,time,run,cost,frame,cells,_⟩ := Parts.transfer_spec (target := dst) (a := a)
    (count := .reg count) (index := .reg 94) (value := value)
    Fin.val words fit wide (fun i => by simp [a])
    Fin.val_injective (by change (1 : Nat) ≤ 8; decide) (by change 1 + value.cost + 1 ≤ 14; omega)
    (fun u frame => by simp [frame.2.2 count countNe,a,size,fit]) args
  exact ⟨t,_,alloc.seq run,by omega,by simpa [a] using frame.2.1,cells,
    fun j h => (frame.1 j h).trans (State.setArr_arrs_ne _ _ h), frame.2.2⟩

end DFlat.Ram.Physical
