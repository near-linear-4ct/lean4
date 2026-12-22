import RamCompact
import RamKempeGraph

/-! Reuse the stable compactor on the mask of old edges. The mask is
read from 650, and the two edge index maps are written to 226 and 230. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute

private def registers : Reg ≃ Reg :=
  (Equiv.swap 30 37).trans ((Equiv.swap 151 153).trans (Equiv.swap 152 154))

private def arrays : Arr ≃ Arr :=
  (Equiv.swap 227 650).trans ((Equiv.swap 228 226).trans (Equiv.swap 229 230))

def maskedCompact : Cmd := KempeGraph.relocateCmd registers arrays compact

theorem ram_masked_compact {e w : Nat} {s : State} (flags : Fin e → Bool)
    (count : s.regs 37 = e) (mask : ∀ i : Fin e, (s.arrs 650)[i.val]? = some (flags i).toNat)
    (fit : e+10 < 2^w) :
    ∃ t time, Exec w maskedCompact s t time ∧ time ≤ 21*e+9 ∧
      t.regs 153 = (survivors flags).length ∧
      (∀ j : Fin (survivors flags).length,
        let i := (survivors flags)[j.val]
        (t.arrs 230)[j.val]? = some i.val ∧ (t.arrs 226)[i.val]? = some (j.val+1)) ∧
      (∀ i, flags i = false → (t.arrs 226)[i.val]? = some 0) ∧
      (t.arrs 226).length = e ∧ (t.arrs 230).length = e ∧
      (∀ a : Arr, a ≠ 226 → a ≠ 230 → t.arrs a = s.arrs a) ∧
      ∀ r : Reg, r ≠ 153 → r ≠ 154 → t.regs r = s.regs r := by
  let base := KempeGraph.relocateState registers.symm arrays.symm s
  have oldCount : base.regs 30 = e := by
    change s.regs (registers 30) = e
    rw [show registers 30 = 37 by decide]
    exact count
  have oldMask (i : Fin e) : (base.arrs 227)[i.val]? = some (flags i).toNat := by
    change (s.arrs (arrays 227))[i.val]? = _
    rw [show arrays 227 = 650 by decide]
    exact mask i
  obtain ⟨u,time,run,cost,size,maps,zero,forwardLength,inverseLength,_,_⟩ :=
    ram_compact (w := w) flags oldCount oldMask fit
  let t := KempeGraph.relocateState registers arrays u
  have roundTrip : KempeGraph.relocateState registers arrays base = s := by
    apply State.ext
    · funext r
      exact congrArg s.regs (registers.apply_symm_apply r)
    · funext a
      exact congrArg s.arrs (arrays.apply_symm_apply a)
  have runT : Exec w maskedCompact s t time := by
    rw [← roundTrip]
    exact KempeGraph.relocate_exec registers arrays run
  have regSize : t.regs 153 = (survivors flags).length := by
    change u.regs (registers.symm 153) = _
    rw [show registers.symm 153 = 151 by decide]
    exact size
  have forwardEq : t.arrs 226 = u.arrs 228 := congrArg u.arrs (show arrays.symm 226 = 228 by decide)
  have inverseEq : t.arrs 230 = u.arrs 229 := congrArg u.arrs (show arrays.symm 230 = 229 by decide)
  refine ⟨t,time,runT,cost,regSize,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simpa only [forwardEq,inverseEq] using maps i
  · intro i hi
    rw [forwardEq]
    exact zero i hi
  · rw [forwardEq]; exact forwardLength
  · rw [inverseEq]; exact inverseLength
  · intro a h226 h230
    apply runT.arrs_eq_of_not_mem_writtenArrs
    rw [show maskedCompact.writtenArrs = {226,230} by decide]
    simp [h226,h230]
  · intro r h153 h154
    apply runT.regs_eq_of_not_mem_writtenRegs
    rw [show maskedCompact.writtenRegs = {153,154} by decide]
    simp [h153,h154]

end DFlat.Ram.Physical
