import DispatchFrame
import RamKempeGraph

/-! Move the discovery and configuration return workspaces away from
the dispatcher registers and the shared arena. -/

namespace DFlat.Ram.Recovery.DriverLoop
open Dispatch Local Physical Plane Structure GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Physical.KempeGraph
set_option maxRecDepth 2000

private theorem arr_written (regs arrs : Nat ≃ Nat) (c : Cmd) (a : Arr) :
    a ∈ (relocateCmd regs arrs c).writtenArrs ↔ arrs.symm a ∈ c.writtenArrs := by
  induction c <;>
    simp only [relocateCmd,Cmd.writtenArrs,Finset.notMem_empty,Finset.mem_singleton,
      Finset.mem_union,Equiv.symm_apply_eq] at * <;> simp_all

private theorem reg_written (regs arrs : Nat ≃ Nat) (c : Cmd) (r : Reg) :
    r ∈ (relocateCmd regs arrs c).writtenRegs ↔ regs.symm r ∈ c.writtenRegs := by
  induction c <;>
    simp only [relocateCmd,Cmd.writtenRegs,Finset.notMem_empty,Finset.mem_singleton,
      Finset.mem_union,Equiv.symm_apply_eq] at * <;> simp_all

private structure Transfer (s t : State) : Prop where
  regs : ∀ i : Reg, i ≤ 800 → t.regs i = s.regs i
  arrs : ∀ i : Arr, i ≤ 800 → t.arrs i = s.arrs i

private theorem Transfer.ends {n e f : Nat} {G : Rotation n e f} {s t : State}
    (h : Transfer s t) (p : Endpoints s G) : Endpoints t G := by
  refine ⟨(h.regs 37 (by decide)).trans p.1,?_⟩
  intro a
  rw [h.arrs _ (by split <;> decide)]
  exact p.2 a

private theorem Transfer.arrays {n e f : Nat} {G : Rotation n e f} {s t : State}
    (h : Transfer s t) (p : Arrays s G) : Arrays t G := by
  intro a
  rw [h.arrs 220 (by decide),h.arrs 221 (by decide)]
  exact p a

private theorem Transfer.degrees {n e f : Nat} {G : Rotation n e f} {s t : State}
    (h : Transfer s t) (p : Degrees s G) : Degrees t G := by
  intro x
  rw [h.arrs 223 (by decide)]
  exact p x

private theorem Transfer.saved {n e f : Nat} {G : Rotation n e f}
    {xs : List (PlacementData n)} {s t : State}
    (h : Transfer s t) (p : SavedParent G xs s) : SavedParent G xs t :=
  ⟨(h.regs 30 (by decide)).trans p.order,h.ends p.ends,
    p.rows.keep ((h.regs 455 (by decide)).trans p.rows.count) (h.arrs 403 (by decide)),
    fun i => by rw [h.arrs 227 (by decide)]; exact p.mask i⟩

private theorem Transfer.solution {N : Nat} {G : Fin N → Fin N → Prop} {s t : State}
    (h : Transfer s t) (p : Solution G s) : Solution G t := by
  unfold Solution at *
  rw [h.arrs outArr (by decide)]
  exact p

private theorem Transfer.front {n e f w : Nat} {G : Rotation n e f} {tri : G.Triangulated}
    {s t : State} {b d : Arr} (h : Transfer s t) (he : t.arrs d = s.arrs b)
    (p : Front tri s b w) : Front tri t d w := by
  obtain ⟨order,br⟩ := p
  refine ⟨(h.regs 30 (by decide)).trans order,?_⟩
  rcases br with ⟨flag,r,layout,fit,ds,wire,count,many,apart,good⟩|⟨flag,xs,good,save,arr⟩
  · have same (i : Arr) (le : i ≤ 224) : t.arrs i = s.arrs i :=
      h.arrs i (le.trans (by decide : 224 ≤ 800))
    refine .inl ⟨(h.regs 146 (by decide)).trans flag, r,
      layout.keep (h.regs 37 (by decide)) same,?_,ds,?_,?_,many,apart,good⟩
    · rwa [h.regs 147 (by decide)]
    · unfold Written at *
      rwa [he,h.regs 145 (by decide),h.regs 147 (by decide)]
    · rwa [h.regs 145 (by decide)]
  · exact .inr ⟨(h.regs 146 (by decide)).trans flag,xs,good,h.saved save,h.arrays arr⟩

theorem choose_front (slots minWidth : Nat) (space : 51 ≤ slots)
    (ringStart : Arr → Cmd) (ringReturn : Cmd) :
    ∃ D : FrontEnd, D.ringStart = ringStart D.rings ∧ D.ringReturn = ringReturn ∧
      D.slots = slots ∧ minWidth ≤ D.width := by
  obtain ⟨inspect,b,C,c,high,_,runInspect⟩ := decide_frame
  obtain ⟨replay,A,d,_,runReplay⟩ := resume_program
  let arrs := inspect.writtenArrs ∪ replay.writtenArrs
  let regs := inspect.writtenRegs ∪ replay.writtenRegs
  let fa := arrs.sup id+900
  let fp := regs.sup id+900
  let fs := fp+1
  let EA : Arr ≃ Arr := Equiv.swap buf fa
  let ER : Reg ≃ Reg := (Equiv.swap Dispatch.phase fp).trans (Equiv.swap sp fs)
  have faHigh : 830 < fa := Nat.lt_of_lt_of_le (by decide : 830 < 900) (Nat.le_add_left _ _)
  have fpHigh : 831 < fp := Nat.lt_of_lt_of_le (by decide : 831 < 900) (Nat.le_add_left _ _)
  have fsHigh : 831 < fs := fpHigh.trans (Nat.lt_succ_self _)
  have swaps (i : Reg) (le : i ≤ 800) : ER i = i := by
    have ip : i ≠ Dispatch.phase := (le.trans_lt (by decide : 800 < Dispatch.phase)).ne
    have isp : i ≠ sp := (le.trans_lt (by decide : 800 < sp)).ne
    have f0 : i ≠ fp := (le.trans_lt ((by decide : 800 < 831).trans fpHigh)).ne
    have f1 : i ≠ fs := (le.trans_lt ((by decide : 800 < 831).trans fsHigh)).ne
    simp [ER,Equiv.swap_apply_of_ne_of_ne,ip,isp,f0,f1]
  have swapA (i : Arr) (le : i ≤ 800) : EA i = i := by
    have ib : i ≠ buf := (le.trans_lt (by decide : 800 < buf)).ne
    have f0 : i ≠ fa := (le.trans_lt ((by decide : 800 < 830).trans faHigh)).ne
    exact Equiv.swap_apply_of_ne_of_ne ib f0
  have awayA : EA.symm buf = fa := by simp [EA]
  have awayP : ER.symm Dispatch.phase = fp := by
    change Equiv.swap Dispatch.phase fp (Equiv.swap sp fs Dispatch.phase) = fp
    have ne : Dispatch.phase ≠ fs := ((by decide : Dispatch.phase < 831).trans fsHigh).ne
    exact (congrArg (Equiv.swap Dispatch.phase fp)
      (Equiv.swap_apply_of_ne_of_ne (show Dispatch.phase ≠ sp by decide) ne)).trans
      (Equiv.swap_apply_left _ _)
  have awayS : ER.symm sp = fs := by
    change Equiv.swap Dispatch.phase fp (Equiv.swap sp fs sp) = fs
    have spNe : fs ≠ Dispatch.phase := ((by decide : Dispatch.phase < 831).trans fsHigh).ne.symm
    have fpNe : fs ≠ fp := (Nat.lt_succ_self _).ne.symm
    exact (congrArg (Equiv.swap Dispatch.phase fp) (Equiv.swap_apply_left sp fs)).trans
      (Equiv.swap_apply_of_ne_of_ne spNe fpNe)
  have newA : fa ∉ arrs := by
    intro m
    exact (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 900))) (Finset.le_sup (f := id) m)
  have newP : fp ∉ regs := by
    intro m
    exact (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 900))) (Finset.le_sup (f := id) m)
  have newS : fs ∉ regs := by
    intro m
    have le := Finset.le_sup (f := id) m
    exact (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 900)))
      ((Nat.le_succ fp).trans le)
  have separate (cmd : Cmd) (a : cmd.writtenArrs ⊆ arrs) (r : cmd.writtenRegs ⊆ regs) :
      Disjoint (relocateCmd ER EA cmd) buf sp ∧
        Dispatch.phase ∉ (relocateCmd ER EA cmd).writtenRegs := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [arr_written,awayA]; exact fun m => newA (a m)
    · rw [reg_written,awayS]; exact fun m => newS (r m)
    · rw [reg_written,awayP]; exact fun m => newP (r m)
  have safeInspect := separate inspect Finset.subset_union_left Finset.subset_union_left
  have safeReplay := separate replay Finset.subset_union_right Finset.subset_union_right
  have safeRings : 800 < EA b := by
    by_cases hb : b = buf
    · subst b
      exact (show 800 < 830 by decide).trans (by simpa [EA] using faHigh)
    by_cases hf : b = fa
    · rw [hf]
      simpa [EA] using (show 800 < buf by decide)
    simpa [EA,Equiv.swap_apply_of_ne_of_ne hb hf] using high
  have virtual (s : State) : Transfer s (relocateState ER.symm EA.symm s) :=
    ⟨fun i le => congrArg s.regs (swaps i le),fun i le => congrArg s.arrs (swapA i le)⟩
  have physical (s : State) : Transfer s (relocateState ER EA s) := by
    exact ⟨fun i le => congrArg s.regs (ER.symm_apply_eq.mpr (swaps i le).symm),
      fun i le => congrArg s.arrs (EA.symm_apply_eq.mpr (swapA i le).symm)⟩
  have changeExec {cmd : Cmd} {s t : State} {w k : Nat}
      (he : Exec w cmd (relocateState ER.symm EA.symm s) t k) :
      Exec w (relocateCmd ER EA cmd) s (relocateState ER EA t) k := by
    have eq : relocateState ER EA (relocateState ER.symm EA.symm s) = s :=
      State.ext (funext fun i => congrArg s.regs (ER.apply_symm_apply i))
        (funext fun i => congrArg s.arrs (EA.apply_symm_apply i))
    simpa only [eq] using relocate_exec ER EA he
  let width := 22+c+d+minWidth
  have specI : ∀ {n e f w : Nat} {G : Rotation n e f} (tri : G.Triangulated) {s : State},
      wordSize width (n+1) ≤ w → s.regs 30 = n+1 → Endpoints s G → Arrays s G → Degrees s G →
      ∃ t k, Exec w (relocateCmd ER EA inspect) s t k ∧ k ≤ C*(n+1+1) ∧ Front tri t (EA b) w := by
    intro n e f w G tri s wide ord ends arrays degrees
    have h := virtual s
    have small := (wordSize_mono_left (show c ≤ width by unfold width; omega) _).trans wide
    obtain ⟨t,k,run,fee,info⟩ := runInspect tri small ((h.regs 30 (by decide)).trans ord)
      (h.ends ends) (h.arrays arrays) (h.degrees degrees)
    exact ⟨relocateState ER EA t,k,changeExec run,fee,
      (physical t).front (congrArg t.arrs (EA.symm_apply_apply b)) info⟩
  have specR : ∀ {n e f w : Nat} {G : Rotation n e f} (tri : G.Triangulated)
      {xs : List (PlacementData n)} {s : State},
      wordSize width (n+1) ≤ w → Good tri xs → SavedParent G xs s →
      Solution (Restore.residual G xs) s →
      ∃ t k, Exec w (relocateCmd ER EA replay) s t k ∧ k ≤ Recurrence.frame A (n+1) ∧ Solution G.H t := by
    intro n e f w G tri xs s wide good parent child
    have h := virtual s
    have small := (wordSize_mono_left (show d ≤ width by unfold width; omega) _).trans wide
    obtain ⟨t,k,run,fee,answer⟩ := runReplay tri small good.ok good.apart (h.saved parent) (h.solution child)
    exact ⟨relocateState ER EA t,k,changeExec run,fee,(physical t).solution answer⟩
  let D : FrontEnd := ⟨relocateCmd ER EA inspect,relocateCmd ER EA replay,ringStart (EA b),ringReturn,EA b,
    safeRings,C,A,width,slots,space,by unfold width; omega,safeInspect,safeReplay.1,specI,specR⟩
  exact ⟨D,rfl,rfl,rfl,by change minWidth ≤ width; unfold width; omega⟩

end DFlat.Ram.Recovery.DriverLoop
