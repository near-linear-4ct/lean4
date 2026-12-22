import DispatchRings
import RamCellPrepare
import RamCellCutoff
import RamCellFrame
import RamSmallQuotient
import RamRingBoot

/-! The local ring machine. Parent arrays are accessed through their
parked view. The quotient and its rim are saved for the current cell
only, including on the bounded-color path. -/

namespace DFlat.Ram.Recovery.DriverLoop
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Dispatch
open Peel Board Physical Local Structure

def smallLimit : Nat := 100*(factor+7)

structure CellCommands where
  rim : Cmd
  menu : Cmd
  save : Cmd
  paste : Cmd

def moreCells : Expr := .op .le (.reg 793) (.reg 600)

def advanceCell : Cmd :=
  .seq (.assign 793 (.op .add (.reg 793) (.const 1))) (.assign ringStatus (.const 0))

def CellCommands.accept (C : CellCommands) : Cmd :=
  .seq restoreCellCall (.seq C.menu (.seq (popMeta ringRegisters)
    (.seq (ringLayout.cmd selectCell) (.seq (ringLayout.cmd C.save) advanceCell))))

def suspendCell : Cmd :=
  .seq (pushTag true) (.seq (.assign Dispatch.phase (.const 0)) (.assign ringStatus (.const 1)))

def CellCommands.prefix (C : CellCommands) : Cmd :=
  .seq (.seq (pushMeta ringRegisters) (.seq (ringLayout.cmd prepareCell) (ringLayout.cmd C.rim)))
    (.seq boardChild saveCellCall)

def CellCommands.begin (C : CellCommands) : Cmd :=
  .seq C.prefix (.ite bigCell suspendCell (.seq (solveBounded smallLimit) C.accept))

def CellCommands.step (C : CellCommands) : Cmd :=
  .ite moreCells C.begin (.assign ringStatus (.const 2))

def CellCommands.finish (C : CellCommands) : Cmd :=
  .seq (ringLayout.cmd C.paste) (.seq (discard 798) markReturned)

def CellCommands.ring (C : CellCommands) : RingCommands :=
  ⟨ringBoot,C.step,C.accept,C.finish⟩

theorem more_cells {w j m : Nat} {s : State} (cursor : s.regs 793 = j) (rings : s.regs 600 = m)
    (fit : j+m+3 < 2^w) :
    moreCells.eval w s = some (if j ≤ m then 1 else 0) :=
  (eval_op (show (Expr.reg 793).eval w s = some j by simp [cursor,show j < 2^w by omega])
    (show (Expr.reg 600).eval w s = some m by simp [rings,show m < 2^w by omega])).trans
    (by
      have yes : checkWord w 1 = some 1 := checkWord_of_lt (by omega)
      have zero : checkWord w 0 = some 0 := checkWord_of_lt (by omega)
      by_cases h : j ≤ m <;> simp only [BinOp.eval,BinOp.raw,h,ite_true,ite_false,yes,zero])

theorem ram_advance_cell {w j : Nat} {s : State} (cursor : s.regs 793 = j) (fit : j+2 < 2^w) :
    Exec w advanceCell s ((s.setReg 793 (j+1)).setReg ringStatus 0) 6 := by
  have read : (Expr.reg 793).eval w s = some j := by simp [cursor,show j < 2^w by omega]
  have next := (eval_op (bop := .add) read (eval_const (by omega : 1 < 2^w))).trans
    (binop_add (by omega : j+1 < 2^w))
  exact (Exec.assign next).seq (exec_setc (by omega))

theorem ram_suspend_cell {w cap : Nat} {s : State} {tape : List Nat}
    (stack : held cap tape s) (room : tape.length < cap) (fit : cap+10 < 2^w) :
    ∃ t, Exec w suspendCell s t 11 ∧ held cap (tape++[1]) t ∧
      t.regs Dispatch.phase = 0 ∧ t.regs ringStatus = 1 ∧
      (∀ a, a ≠ buf → t.arrs a = s.arrs a) ∧
      ∀ r, r ≠ sp → r ≠ Dispatch.phase → r ≠ ringStatus → t.regs r = s.regs r := by
  obtain ⟨u,push,heldU,arr,regs⟩ := push_tag (w := w) true stack room fit
  let v := u.setReg Dispatch.phase 0
  let t := v.setReg ringStatus 1
  have phase : Exec w (.assign Dispatch.phase (.const 0)) u v 2 := exec_setc (by omega)
  have status : Exec w (.assign ringStatus (.const 1)) v t 2 := exec_setc (by omega)
  refine ⟨t,push.seq (phase.seq status),?_,rfl,rfl,arr,?_⟩
  · simpa [held,Stack.Holds,t,v,show sp ≠ Dispatch.phase by decide,show sp ≠ ringStatus by decide] using heldU
  · intro r ne phaseNe statusNe
    exact (State.setReg_regs_ne _ _ statusNe).trans ((State.setReg_regs_ne _ _ phaseNe).trans (regs r ne))

end DFlat.Ram.Recovery.DriverLoop
