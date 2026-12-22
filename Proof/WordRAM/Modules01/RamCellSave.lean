import RamCellPaletteBlock

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

def saveCellPalettes : Cmd :=
  .seq (storePaletteBlock 680 681 682) (storePaletteBlock 682 683 684)

private theorem palette_before {p q stride x count : ℕ} (h : p < q) (room : x+count ≤ stride) :
    p*stride+x+count ≤ q*stride := by
  have b := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at b
  omega

private theorem window_disjoint {p q stride a b own ring : ℕ}
    (split : a+own ≤ b) (last : b+ring ≤ stride) {i : ℕ} (hi : i < own) :
    p*stride+a+i < q*stride+b ∨ q*stride+b+ring ≤ p*stride+a+i := by
  rcases lt_trichotomy p q with lt|rfl|gt
  · have first := palette_before lt (show a+own ≤ stride by omega)
    omega
  · omega
  · have last := palette_before gt last
    omega

theorem ram_save_cell_palettes {w size stride palettes own ring left tail : ℕ} {s : State}
    (zero : s.regs 680 = 0) (atOwn : s.regs 681 = left) (ownSize : s.regs 682 = own)
    (atRing : s.regs 683 = tail) (ringSize : s.regs 684 = ring)
    (piece : s.regs 650 = size) (bank : s.regs 690 = stride) (menu : s.regs 695 = palettes)
    (le : palettes ≤ 7) (split : own+ring = size) (separate : left+own ≤ tail)
    (last : tail+ring ≤ stride) (capacity : palettes*stride ≤ (s.arrs 690).length)
    (fit : 10*(size+stride)+100 < 2^w)
    (ownWords : Fin palettes → Fin own → ℕ) (ringWords : Fin palettes → Fin ring → ℕ)
    (readOwn : ∀ (j : Fin palettes) (i : Fin own), (s.arrs 695)[j.val*size+i.val]? = some (ownWords j i))
    (readRing : ∀ (j : Fin palettes) (i : Fin ring), (s.arrs 695)[j.val*size+own+i.val]? = some (ringWords j i))
    (colorOwn : ∀ j i, ownWords j i < 4) (colorRing : ∀ j i, ringWords j i < 4) :
    ∃ t time, Exec w saveCellPalettes s t time ∧ time ≤ 320*(size+2) ∧
      PaletteWindowAt t palettes stride left own ownWords ∧
      PaletteWindowAt t palettes stride tail ring ringWords ∧ windowFrame s t ∧
      ∀ x : ℕ, (∀ j : Fin palettes, (x < j.val*stride+left ∨ j.val*stride+left+own ≤ x) ∧
          (x < j.val*stride+tail ∨ j.val*stride+tail+ring ≤ x)) →
        (t.arrs 690)[x]? = (s.arrs 690)[x]? := by
  obtain ⟨a,x,run,tm,written,frame,other⟩ :=
    ram_store_palette_block (by decide) piece bank menu zero atOwn ownSize le (by omega) (by omega)
      capacity fit ownWords (fun j i => by simpa only [Nat.add_zero] using readOwn j i) colorOwn
  have known (j : ℕ) (h : j = 650 ∨ 682 ≤ j ∧ j ≤ 684 ∨ j = 690 ∨ j = 695) :
      a.regs j = s.regs j := frame.2.2 j (by omega) (by omega) (by omega) (by omega)
  have read (j : Fin palettes) (i : Fin ring) : (a.arrs 695)[j.val*size+own+i.val]? = some (ringWords j i) := by
    rw [frame.2.1 695 (by decide)]
    exact readRing j i
  obtain ⟨t,y,run',tm',more,after,unmodified⟩ :=
    ram_store_palette_block (by decide) ((known 650 (by decide)).trans piece)
      ((known 690 (by decide)).trans bank) ((known 695 (by decide)).trans menu)
      ((known 682 (by decide)).trans ownSize) ((known 683 (by decide)).trans atRing)
      ((known 684 (by decide)).trans ringSize) le split.le last (by rwa [frame.1]) fit ringWords read colorRing
  refine ⟨t,x+y,run.seq run',by omega,?_,more,⟨after.1.trans frame.1,?_,?_⟩,?_⟩
  · intro j i
    exact (unmodified _ (fun p => window_disjoint separate last i.isLt)).trans (written j i)
  · intro j h
    exact (after.2.1 j h).trans (frame.2.1 j h)
  · intro j h₁ h₂ h₃ h₄
    exact (after.2.2 j h₁ h₂ h₃ h₄).trans (frame.2.2 j h₁ h₂ h₃ h₄)
  · intro j outside
    exact (unmodified j (fun p => (outside p).2)).trans (other j (fun p => (outside p).1))

end DFlat.Ram.Peel
