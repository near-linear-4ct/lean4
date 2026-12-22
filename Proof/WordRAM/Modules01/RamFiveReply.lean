import RamFiveChoice
import RamDiskInit

/-! Execute the five-ring schedule, select a covered request, and leave
the compact palettes ready to be gathered into the cell's vertex order. -/
namespace DFlat.Ram.Disk
open GraphMinor.Compute Physical Outside DFlat.Cycles DFlat.Cycles.Five DFlat.Ram.Probe

theorem ram_five_reply :
    ∃ cmd : Cmd, ∃ C : Nat, ∀ (c : Context) (s : State) (paint : Fin (c.n+1) → Color)
      (name : Fin 5 → Nat), Memory c s → Coloring c.graph paint →
      (∀ x : Fin (c.n+1), (s.arrs 1)[x.val]? = some (paint x).val) →
      Names ⟨c,s,initialValues paint⟩ name →
      (ringMap c.ring indices).Disk c.graph → Three (paint ∘ (ringMap c.ring indices).atPos) →
      ∃ t time vals, Exec c.w cmd s t time ∧ time ≤ C*(c.n+1) ∧
        Stored c t vals ∧ t.regs 695 ≤ 7 ∧
        Saved c.graph paint ((List.range (t.regs 695)).reverse.map vals.bank) ∧
        (∃ offset mode, Covers (ringMap c.ring (rotateTo offset))
            ((List.range (t.regs 695)).reverse.map vals.bank) mode ∧
          t.regs 696 = requestKind mode ∧ t.regs 697 = name (rotateTo offset).a ∧
          t.regs 698 = (requestDrop offset mode).elim 0 (fun x => name x+1)) ∧
        LayoutRegs s t ∧
        ∀ a, a ∉ replayScratch → t.arrs a = s.arrs a := by
  obtain ⟨scheduleCmd,K,scheduleRun⟩ := ram_five_schedule
  obtain ⟨choiceCmd,J,choiceRun⟩ := ram_five_choice
  refine ⟨.seq prepare (.seq scheduleCmd choiceCmd),550+K+J,?_⟩
  intro c s paint name mem proper start names disk three
  obtain ⟨a,i,init,initFee,inData,inLayout,inFrame⟩ := ram_prepare mem paint proper start
  let input : Instance := ⟨c,a,initialValues paint⟩
  obtain ⟨b,j,go,runFee,v,out,short,evaluated,midLayout,frame⟩ := scheduleRun input inData
  let chosen : Instance := ⟨c,b,v⟩
  have nameB : Names chosen name := ⟨fun x => by
    change (b.arrs 728)[x.val]? = some (name x)
    rw [frame _ (by decide),inFrame _ (by decide) (by decide)]
    exact names.read x, names.fits⟩
  have scheduleSpec := Five.schedule_ok (r:=ringMap c.ring indices) (exact_correct c.graph) disk proper three
  have result : Result (ringMap c.ring indices) (saved chosen) := by
    change Result (ringMap c.ring indices) ((List.range (b.regs 695)).reverse.map v.bank)
    rw [evaluated]
    exact scheduleSpec.2.2.2
  obtain ⟨t,k,emit,emitFee,request⟩ :=
    choiceRun chosen ⟨out,short,result,name,nameB⟩
  have keepCount : t.regs 695 = b.regs 695 := request.registers _ (by decide) (by decide) (by decide)
  have keepArr : t.arrs = b.arrs := request.arrays
  obtain ⟨off,mode,cover,fields⟩ := request.choice
  have store : Stored c t v := by
    have m := out.mem.of_frame (congrFun keepArr _) (congrFun keepArr _) (congrFun keepArr _)
      (congrFun keepArr _) (request.registers _ (by decide) (by decide) (by decide))
      (request.registers _ (by decide) (by decide) (by decide))
    refine ⟨m,?_,?_,?_,out.proper,out.altProper⟩
    · intro slot h x; rw [keepArr]; exact out.palettes slot h x
    · intro x; rw [keepArr]; exact out.mask x
    · intro x; rw [keepArr]; exact out.alt x
  refine ⟨t,i+(j+k),v,init.seq (go.seq emit),?_,store,keepCount.symm ▸ short,?_,?_,?_,?_⟩
  · have runBudget : j ≤ K*(c.n+1) := runFee
    have emitBudget : k ≤ J*(c.n+1) := emitFee.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    calc i+(j+k) ≤ 550*(c.n+1)+(K*(c.n+1)+J*(c.n+1)) :=
           Nat.add_le_add initFee (Nat.add_le_add runBudget emitBudget)
         _ = _ := by simp only [Nat.add_mul]; ac_rfl
  · rw [keepCount,evaluated]
    exact scheduleSpec.2.1
  · refine ⟨off,mode,?_,fields name nameB⟩
    rw [keepCount]
    exact cover
  · have after : LayoutRegs b t := by
      intro r h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> exact request.registers _ (by decide) (by decide) (by decide)
    exact inLayout.trans (midLayout.trans after)
  · intro j outside
    have mem (x : Arr) (h : x ∈ initialCopies) : x ∈ replayScratch := by
      simp only [initialCopies,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [keepArr,frame j outside]
    exact inFrame _ (fun h => outside (mem j h)) (fun eq => outside (eq ▸ (by decide : 414 ∈ replayScratch)))

end DFlat.Ram.Disk
