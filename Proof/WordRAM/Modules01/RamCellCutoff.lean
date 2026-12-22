import RamStackMeta
import DFlat.Plane.CellTime

/-! Read the recursion threshold from the actual compact order. The
parent order and number of rings stay available across each local step. -/

namespace DFlat.Ram.Dispatch
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane.Rotation.Laminar

def bigCell : Expr :=
  .op .lt (.op .mul (.const 100) (.op .add (.reg 797) (.op .mul (.const 7) (.reg 600))))
    (.op .mul (.reg 30) (.reg 600))

theorem cell_cutoff {w N rings size : Nat} {s : State} (parent : s.regs 797 = N)
    (count : s.regs 600 = rings) (child : s.regs 30 = size)
    (fit : 100*(N+7*rings)+size*rings+N+rings+size+110 < 2^w) :
    bigCell.eval w s = some (cellBig N rings size).toNat := by
  have nr : (Expr.reg 797).eval w s = some N := by simp [parent,show N < 2^w by omega]
  have rr : (Expr.reg 600).eval w s = some rings := by simp [count,show rings < 2^w by omega]
  have sr : (Expr.reg 30).eval w s = some size := by simp [child,show size < 2^w by omega]
  have ar := (eval_op (bop := .mul) (eval_const (show 7 < 2^w by omega)) rr).trans
    (binop_mul (show 7*rings < 2^w by omega))
  have sum := (eval_op (bop := .add) nr ar).trans (binop_add (show N+7*rings < 2^w by omega))
  have target := (eval_op (bop := .mul) (eval_const (show 100 < 2^w by omega)) sum).trans
    (binop_mul (show 100*(N+7*rings) < 2^w by omega))
  have actual := (eval_op (bop := .mul) sr rr).trans (binop_mul (show size*rings < 2^w by omega))
  have c := (eval_op (bop := .lt) target actual).trans (binop_lt (by omega : 1 < 2^w))
  by_cases b : 100*(N+7*rings) < size*rings <;> simpa [bigCell,cellBig,b] using c

theorem cell_cutoff_fit {w N rings size : Nat} (large : 4 ≤ N) (rs : rings ≤ N)
    (sz : size ≤ 8*N) (width : wordSize 6 N ≤ w) :
    100*(N+7*rings)+size*rings+N+rings+size+110 < 2^w := by
  have word := Nat.lt_of_lt_of_le (pow_lt_two_pow_wordSize (by decide : 1 ≤ 6) N)
    (Nat.pow_le_pow_right (by decide) width)
  have product : size*rings ≤ 8*(N*N) := by
    rw [Nat.mul_assoc 8 N N |>.symm]
    exact Nat.mul_le_mul sz rs
  have square : N*N ≤ (N+2)^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have linear : N ≤ (N+2)^2 := by
    rw [Nat.pow_two]
    exact (Nat.le_add_right N 2).trans (Nat.le_mul_of_pos_right _ (by omega))
  have constant : 110 ≤ 4*(N+2)^2 := by
    have enough : 36 ≤ (N+2)^2 := Nat.pow_le_pow_left (by omega : 6 ≤ N+2) 2
    omega
  have fourth : 1296 ≤ (N+2)^4 := Nat.pow_le_pow_left (by omega : 6 ≤ N+2) 4
  have expanded := Nat.mul_le_mul_right ((N+2)^2) fourth
  rw [show 6=4+2 from rfl,Nat.pow_add] at word
  omega

end DFlat.Ram.Dispatch
