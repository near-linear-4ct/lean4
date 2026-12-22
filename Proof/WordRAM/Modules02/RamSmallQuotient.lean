import RamBoundedColor
import RamTrivialReply

/-! Color a quotient either by its labels or by bounded enumeration. -/

namespace DFlat.Ram.Board
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Physical

def solveBounded (limit : Nat) : Cmd :=
  .ite (.op .lt (.const 3) (.reg 30)) (BoundedColor.program limit) Disk.smallPaint

private theorem eval_large {N w : Nat} {s : State} (order : s.regs 30 = N)
    (fit : N+4 < 2^w) :
    (Expr.op .lt (.const 3) (.reg 30)).eval w s = some (if 3 < N then 1 else 0) :=
  (eval_op (eval_const (by omega : 3 < 2^w))
    (show (Expr.reg 30).eval w s = some N by simp [order,show N < 2^w by omega])).trans
      (binop_lt (by omega))

theorem ram_solve_tiny {N w limit : Nat} {s : State} (order : s.regs 30 = N)
    (tiny : N ≤ 3) (fit : N+5 < 2^w) :
    ∃ t k, Exec w (solveBounded limit) s t k ∧ k ≤ 123 ∧
      (∀ i : Fin N, (t.arrs outArr)[i.val]? = some i.val) ∧
      (∀ a, a ≠ outArr → t.arrs a = s.arrs a) ∧ ∀ r, r ≠ 94 → t.regs r = s.regs r := by
  have test : (Expr.op .lt (.const 3) (.reg 30)).eval w s = some 0 :=
    (eval_large order (by omega : N+4 < 2^w)).trans (by simp [Nat.not_lt_of_ge tiny])
  obtain ⟨t,k,run,fee,colors,arr,regs⟩ :=
    Disk.ram_small_paint (w := w) order (by omega : N < 4) (by omega : 4 < 2^w)
  exact ⟨t,3+k,.ite_false test run,by omega,colors,arr,regs⟩

theorem ram_solve_bounded {n e f w limit : Nat} {s : State} {R : Rotation n e f}
    (order : s.regs 30 = n+1) (large : 4 ≤ n+1) (bounded : n+1 ≤ limit)
    (ends : Endpoints s R) (existsColor : ∃ colors, Outside.Coloring R.H colors)
    (fit : limit+(n+1)+e+20 < 2^w) :
    ∃ t k, Exec w (solveBounded limit) s t k ∧
      k ≤ 30*(n+1+e+1)*4^limit+3*limit+4 ∧ BoundedColor.colored R (t.arrs outArr) ∧
      (∀ a, a ≠ outArr → t.arrs a = s.arrs a) ∧
      ∀ r, r ≠ 795 → r ≠ 796 → t.regs r = s.regs r := by
  have guard : (Expr.op .lt (.const 3) (.reg 30)).eval w s = some 1 :=
    (eval_large order (by omega : n+1+4 < 2^w)).trans (by simp [show 3 < n+1 from large])
  obtain ⟨t,k,run,fee,colors⟩ := BoundedColor.ram_bounded_color (w := w) limit order bounded ends existsColor fit
  refine ⟨t,3+k,.ite_true guard (by decide) run,by omega,colors,?_,?_⟩
  · intro a ne
    exact run.arrs_eq_of_not_mem_writtenArrs (fun h => ne (Finset.mem_singleton.mp (BoundedColor.program_arrays _ h)))
  · intro r a b
    apply run.regs_eq_of_not_mem_writtenRegs
    intro h
    have mem := BoundedColor.program_regs _ h
    simp [a,b] at mem

end DFlat.Ram.Board
