import RamCellPaletteStore

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical

def storePaletteBlock (input output count : Reg) : Cmd :=
  .seq (.assign 674 (.const 0))
    (forUp 674 (.reg 695) (storePaletteWindow input output count))

def windowFrame (s t : State) : Prop :=
  (t.arrs 690).length = (s.arrs 690).length ∧ (∀ j : Arr, j ≠ 690 → t.arrs j = s.arrs j) ∧
    ∀ j : ℕ, j ≠ 94 → j ≠ 674 → j ≠ 678 → j ≠ 679 → t.regs j = s.regs j

def PaletteWindowAt (s : State) (palettes stride dst count : ℕ) (words : Fin palettes → Fin count → ℕ) : Prop :=
  ∀ j i, (s.arrs 690)[j.val*stride+dst+i.val]? = some (words j i)

theorem ram_store_palette_block {w size stride palettes src dst count : ℕ} {s : State}
    {source target length : Reg}
    (registers : ∀ j ∈ [source,target,length], j ≠ 94 ∧ j ≠ 674 ∧ j ≠ 678 ∧ j ≠ 679)
    (piece : s.regs 650 = size) (bank : s.regs 690 = stride) (many : s.regs 695 = palettes)
    (origin : s.regs source = src) (destination : s.regs target = dst) (len : s.regs length = count)
    (le : palettes ≤ 7) (srcRoom : src+count ≤ size) (dstRoom : dst+count ≤ stride)
    (bounds : palettes*stride ≤ (s.arrs 690).length) (fit : 10*(size+stride)+100 < 2^w)
    (words : Fin palettes → Fin count → ℕ)
    (read : ∀ (j : Fin palettes) (i : Fin count), (s.arrs 695)[j.val*size+src+i.val]? = some (words j i))
    (color : ∀ j i, words j i < 4) :
    ∃ t time, Exec w (storePaletteBlock source target length) s t time ∧ time ≤ 320*(count+1) ∧
      PaletteWindowAt t palettes stride dst count words ∧ windowFrame s t ∧
      (∀ x : ℕ, (∀ j : Fin palettes, x < j.val*stride+dst ∨ j.val*stride+dst+count ≤ x) →
        (t.arrs 690)[x]? = (s.arrs 690)[x]?) := by
  let I (p : ℕ) (u : State) :=
    u.regs 674 = p ∧ windowFrame s u ∧
    (∀ j : Fin palettes, j.val < p → ∀ i : Fin count,
      (u.arrs 690)[j.val*stride+dst+i.val]? = some (words j i)) ∧
    ∀ x, (∀ j : Fin palettes, j.val < p → x < j.val*stride+dst ∨ j.val*stride+dst+count ≤ x) →
      (u.arrs 690)[x]? = (s.arrs 690)[x]?
  have start : I 0 (s.setReg 674 0) :=
    ⟨by simp,⟨rfl,fun _ _ => rfl,fun j _ ne _ _ => State.setReg_regs_ne _ _ ne⟩,
      fun _ h => by omega,fun _ _ => rfl⟩
  have test (p : ℕ) (_ : p ≤ palettes) (u : State) (h : I p u) :
      u.regs 674 = p ∧ (Expr.reg 695).eval w u = some palettes :=
    ⟨h.1,LookupEval.reg ((h.2.1.2.2 695 (by decide) (by decide) (by decide) (by decide)).trans many) (by omega)⟩
  have regS := registers source (by simp)
  have regT := registers target (by simp)
  have regL := registers length (by simp)
  have step : ∀ p < palettes, ⦃I p⦄[w] (storePaletteWindow source target length)
      ⦃fun t => I (p+1) (t.setReg 674 (p+1)) ∧ t.regs 674 = p⦄ ≤ fun _ => 28*count+30 := by
    rintro p hp u ⟨pos,⟨cap,arrs,regs⟩,done,untouched⟩
    let j : Fin palettes := ⟨p,hp⟩
    have readU (i : Fin count) : (u.arrs 695)[p*size+src+i.val]? = some (words j i) := by
      rw [arrs 695 (by decide)]
      exact read j i
    have bound : p*stride+dst+count ≤ (u.arrs 690).length := by
      have next := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hp)
      rw [Nat.succ_mul] at next
      omega
    have pay : p*size+src+(p*stride+dst)+count+20 < 2^w := by
      have p7 : p ≤ 7 := by omega
      have l1 := Nat.mul_le_mul_right size p7
      have l2 := Nat.mul_le_mul_right stride p7
      omega
    obtain ⟨t,time,run,tm,capacity,cell,other,otherArrs,otherRegs⟩ :=
      ram_store_palette_window ⟨regS.1,regT.2.2.1,regL.1,regL.2.2.1,regL.2.2.2⟩ pos
        ((regs 650 (by decide) (by decide) (by decide) (by decide)).trans piece)
        ((regs 690 (by decide) (by decide) (by decide) (by decide)).trans bank)
        ((regs source regS.1 regS.2.1 regS.2.2.1 regS.2.2.2).trans origin)
        ((regs target regT.1 regT.2.1 regT.2.2.1 regT.2.2.2).trans destination)
        ((regs length regL.1 regL.2.1 regL.2.2.1 regL.2.2.2).trans len)
        bound pay (show size+stride+p+20 < 2^w by omega) (words j) readU (color j)
    refine ⟨t,time,run,tm,⟨by simp,⟨capacity.trans cap,?_,?_⟩,?_,?_⟩,
      (otherRegs 674 (by decide) (by decide) (by decide)).trans pos⟩
    · exact fun a h => (otherArrs a h).trans (arrs a h)
    · intro q n94 n674 n678 n679
      exact (State.setReg_regs_ne _ _ n674).trans ((otherRegs q n94 n678 n679).trans (regs q n94 n674 n678 n679))
    · intro a ha b
      by_cases prev : a.val < p
      · have pstep := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt prev)
        rw [Nat.succ_mul] at pstep
        rw [State.setReg_arrs,other _ (.inl (by have := b.isLt; omega))]
        exact done a prev b
      · have eq : a = j := Fin.ext (by dsimp [j]; omega)
        subst a
        exact cell b
    · intro x h
      rw [State.setReg_arrs,other x (h j (by simp [j])),untouched x (fun a ha => h a (by omega))]
  obtain ⟨t,time,run,tm,_,frame,done,same⟩ :=
    Triple.forUp_const I palettes (28*count+30) (by omega) (by omega) test step _ start
  have init : Exec w (.assign 674 (.const 0)) s (s.setReg 674 0) 2 := exec_setc (by omega)
  have sum := Nat.mul_le_mul_right (7+(28*count+30)) le
  change time ≤ 3+palettes*(7+(28*count+30)) at tm
  exact ⟨t,2+time,init.seq run,by omega,fun j => done j j.isLt,frame,fun x h => same x (fun j _ => h j)⟩

end DFlat.Ram.Peel
