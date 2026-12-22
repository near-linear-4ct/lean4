import RamChooser
import DFlat.Plane.SkipCost

/-! Start at an old dart and follow the recorded vertex rotation until
the edge-index table reports a surviving edge. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Plane.Rotation Plane.Restrict

/-- Array 226 contains a fitting word at each old edge. Zero denotes a
deleted edge. The search uses only whether the word is zero. -/
def SeekMap (w : Nat) {m : Nat} (keep : Fin m → Prop) (s : State) : Prop :=
  ∀ i : Fin m, ∃ x, (s.arrs 226)[i.val]? = some x ∧ x < 2^w ∧ (x ≠ 0 ↔ keep i)

private def seekGuard : Expr :=
  .op .eq (.read 226 (.op .div (.reg 150) (.const 2))) (.const 0)

private def seekAdvance : Cmd := .assign 150 (.read 220 (.reg 150))

def seekProgram : Cmd := .while seekGuard seekAdvance

variable {w n m f : Nat} {G : Rotation n m f} {keep : Fin m → Prop}
    {s : State} {a : Plane.Dart m}

private theorem seek_code_fits (word : 2*m+10 < 2^w) (d : Plane.Dart m) : idx d < 2^w :=
  (Add.bound d).trans (by omega)

private theorem seek_cursor (word : 2*m+10 < 2^w) (cursor : s.regs 150 = idx a) :
    (Expr.reg 150).eval w s = some (idx a) := by
  simp [cursor, seek_code_fits word a]

private theorem seek_guard (word : 2*m+10 < 2^w) (mapped : SeekMap w keep s)
    (cursor : s.regs 150 = idx a) :
    ∃ x, seekGuard.eval w s = some (if x = 0 then 1 else 0) ∧ (x ≠ 0 ↔ keep a.1) := by
  obtain ⟨x, entry, fits, survives⟩ := mapped a.1
  have two := eval_const (s := s) (show 2 < 2^w by omega)
  have edge : (Expr.op .div (.reg 150) (.const 2)).eval w s = some a.1.val := by
    rw [eval_op (seek_cursor word cursor) two]
    simp [BinOp.eval, BinOp.raw, Add.half, show a.1.val < 2^w by omega]
  have read := eval_read edge entry fits
  exact ⟨x,(eval_op read (eval_const (by omega))).trans (binop_eq (by omega)),survives⟩

private theorem seek_advance (word : 2*m+10 < 2^w) (arrays : Arrays s G)
    (cursor : s.regs 150 = idx a) :
    Exec w seekAdvance s (s.setReg 150 (idx (G.around a))) 3 :=
  .assign (eval_read (seek_cursor word cursor) (arrays a).1 (seek_code_fits word _))

/-- Each visited dart costs one guard evaluation, including the final
surviving dart. A rejected dart also costs one rotation-table step. -/
theorem ram_seek {start stop : Plane.Dart m} {steps : Nat} (word : 2*m+10 < 2^w)
    (arrays : Arrays s G) (mapped : SeekMap w keep s) (cursor : s.regs 150 = idx start)
    (walk : SeekCost G.around (fun d => keep d.1) start stop steps) :
    ∃ k, Exec w seekProgram s (s.setReg 150 (idx stop)) k ∧ k ≤ 9*steps := by
  induction walk generalizing s with
  | @found a good =>
    obtain ⟨x,test,survives⟩ := seek_guard word mapped cursor
    rw [ite_eq_right (survives.mpr good)] at test
    have same : s.setReg 150 (idx a) = s := by
      rw [← cursor]
      simp [State.setReg, Function.update_eq_self]
    refine ⟨6, ?_, by decide⟩
    rw [same]
    exact Exec.while_false test
  | @pass a b steps rejected _ ih =>
    obtain ⟨x,test,survives⟩ := seek_guard word mapped cursor
    have zero : x = 0 := by
      by_contra nz
      exact rejected (survives.mp nz)
    rw [ite_eq_left zero] at test
    let u := s.setReg 150 (idx (G.around a))
    have nextArrays : Arrays u G := arrays
    have nextMap : SeekMap w keep u := mapped
    obtain ⟨k,run,time⟩ := ih nextArrays nextMap rfl
    have final : u.setReg 150 (idx b) = s.setReg 150 (idx b) := State.setReg_setReg_same _ _ _ _
    rw [final] at run
    exact ⟨9+k,Exec.while_true test (by decide) (seek_advance word arrays cursor) run,by omega⟩

end DFlat.Ram.Physical
