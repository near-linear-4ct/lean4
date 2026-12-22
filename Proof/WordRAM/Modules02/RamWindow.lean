import TransferRam
import RamPieceLookupBase

/-! Transfer an initialized window into an existing array. Expose both
the written interval and the cells left available to other windows. -/
namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam DFlat.Ram.Peel

def countWindow (src dst : Arr) (n : Expr) (input output : Reg) : Cmd :=
  Parts.transfer n (.op .add (.reg output) (.reg 94))
    (.read src (.op .add (.reg input) (.reg 94))) dst

theorem ram_window {w n startIn startOut : ℕ} {s : State} {src dst : Arr} {cnt input output : Reg}
    (diff : src ≠ dst) (stable : cnt ≠ 94 ∧ input ≠ 94 ∧ output ≠ 94)
    (count : s.regs cnt = n) (source : s.regs input = startIn) (target : s.regs output = startOut)
    (fit : startIn+startOut+n+20 < 2^w) (bounds : startOut+n ≤ (s.arrs dst).length)
    (words : Fin n → ℕ) (read : ∀ i : Fin n, (s.arrs src)[startIn+i.val]? = some (words i))
    (fits : ∀ i : Fin n, words i < 2^w) :
    ∃ t k, Exec w (countWindow src dst (.reg cnt) input output) s t k ∧ k ≤ 28*n+12 ∧
      Parts.Frame dst s t ∧ (∀ i : Fin n, (t.arrs dst)[startOut+i.val]? = some (words i)) ∧
      ∀ j : ℕ, j < startOut ∨ startOut+n ≤ j → (t.arrs dst)[j]? = (s.arrs dst)[j]? := by
  have args (i : Fin n) (u : State) (h : Parts.Frame dst s u) (cur : u.regs 94 = i.val) :
      (Expr.op .add (.reg output) (.reg 94)).eval w u = some (startOut+i.val) ∧
      (Expr.read src (.op .add (.reg input) (.reg 94))).eval w u = some (words i) := by
    have idx := LookupEval.reg (w:=w) cur (i.isLt.trans (by omega))
    have srcAt := LookupEval.reg (w:=w) ((h.2.2 input stable.2.1).trans source) (by omega)
    have dstAt := LookupEval.reg (w:=w) ((h.2.2 output stable.2.2).trans target) (by omega)
    exact ⟨LookupEval.add dstAt idx (by omega),
      eval_read (LookupEval.add srcAt idx (by omega)) (by rw [h.1 src diff]; exact read i) (fits i)⟩
  obtain ⟨t,time,run,tm,frame,modified,other⟩ :=
    Parts.transfer_spec (count:=.reg cnt) (fun i : Fin n => startOut+i.val) words
      (by omega) (by omega) (fun i => by have hi := i.isLt; omega)
      (fun i j h => Fin.ext (Nat.add_left_cancel h)) (by change 1 ≤ 8; decide) (by change 8 ≤ 14; decide)
      (fun u f => LookupEval.reg ((f.2.2 cnt stable.1).trans count) (by omega)) args
  refine ⟨t,time,run,tm,frame,modified,?_⟩
  intro j h
  exact other j (fun i => by have hi := i.isLt; omega)

end DFlat.Ram.Physical
