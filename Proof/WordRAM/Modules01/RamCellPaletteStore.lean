import RamWindow
import RamCellOrder

/-! Save local colors in palette-major order. The per-palette bank has
one contiguous block of vertex buckets and one stride-five block of
copies of the incoming rings. -/
namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
  Plane.Rotation.Laminar Physical

def paletteStride (N rings : ℕ) := N+5*rings

def ownPaletteSlot (N rings palette absolute : ℕ) : ℕ :=
  palette*paletteStride N rings+absolute

def ringPaletteSlot (N rings palette ring pos : ℕ) : ℕ :=
  palette*paletteStride N rings+N+5*ring+pos

private def slotExpr (stride offset : Reg) : Expr :=
  .op .add (.op .mul (.reg 674) (.reg stride)) (.reg offset)

def storePaletteWindow (input output count : Reg) : Cmd :=
  .seq (.assign 678 (slotExpr 650 input)) (.seq (.assign 679 (slotExpr 690 output))
    (countWindow 695 690 (.reg count) 678 679))

theorem ram_store_palette_window {w size stride palette src dst count : ℕ} {s : State}
    {source target length : Reg}
    (registers : source ≠ 94 ∧ target ≠ 678 ∧ length ≠ 94 ∧ length ≠ 678 ∧ length ≠ 679)
    (index : s.regs 674 = palette) (piece : s.regs 650 = size) (bank : s.regs 690 = stride)
    (origin : s.regs source = src) (destination : s.regs target = dst)
    (len : s.regs length = count)
    (bounds : palette*stride+dst+count ≤ (s.arrs 690).length)
    (fit : palette*size+src+(palette*stride+dst)+count+20 < 2^w)
    (wide : size+stride+palette+20 < 2^w)
    (words : Fin count → ℕ) (read : ∀ j : Fin count, (s.arrs 695)[palette*size+src+j.val]? = some (words j))
    (color : ∀ j : Fin count, words j < 4) :
    ∃ t time, Exec w (storePaletteWindow source target length) s t time ∧ time ≤ 28*count+30 ∧
      (t.arrs 690).length = (s.arrs 690).length ∧
      (∀ j : Fin count, (t.arrs 690)[palette*stride+dst+j.val]? = some (words j)) ∧
      (∀ j, j < palette*stride+dst ∨ palette*stride+dst+count ≤ j →
        (t.arrs 690)[j]? = (s.arrs 690)[j]?) ∧
      (∀ j : Arr, j ≠ 690 → t.arrs j = s.arrs j) ∧
      ∀ j : ℕ, j ≠ 94 → j ≠ 678 → j ≠ 679 → t.regs j = s.regs j := by
  let a := s.setReg 678 (palette*size+src)
  let b := a.setReg 679 (palette*stride+dst)
  have address {u : State} {strideReg offset : Reg} {factor base : ℕ}
      (cur : u.regs 674 = palette) (st : u.regs strideReg = factor) (off : u.regs offset = base)
      (room : palette*factor+base < 2^w) (x : palette < 2^w) (y : factor < 2^w) :
      (slotExpr strideReg offset).eval w u = some (palette*factor+base) :=
    LookupEval.add (LookupEval.mul (LookupEval.reg cur x) (LookupEval.reg st y) (by omega))
      (LookupEval.reg off (by omega)) room
  have inputBoot : Exec w (.assign 678 (slotExpr 650 source)) s a 6 := by
    apply Exec.assign
    exact address index piece origin (by omega) (by omega) (by omega)
  have targetBoot : Exec w (.assign 679 (slotExpr 690 target)) a b 6 := by
    apply Exec.assign
    exact address (show a.regs 674 = palette from index) (show a.regs 690 = stride from bank)
      (by simpa [a,registers.2.1] using destination) (by omega) (by omega) (by omega)
  have lenB : b.regs length = count := by simpa [b,a,registers.2.2.2.1,registers.2.2.2.2] using len
  obtain ⟨t,time,run,tm,frame,cell,unchanged⟩ :=
    ram_window (src:=695) (dst:=690) (input:=678) (output:=679) (by decide)
      ⟨registers.2.2.1,by decide,by decide⟩ lenB (by simp [b,a]) (by simp [b])
      fit bounds words read (fun j => (color j).trans (by omega))
  refine ⟨t,6+(6+time),inputBoot.seq (targetBoot.seq run),by omega,frame.2.1,cell,unchanged,frame.1,?_⟩
  intro j n94 n678 n679
  simpa [b,a,n678,n679] using frame.2.2 j n94

end DFlat.Ram.Peel
