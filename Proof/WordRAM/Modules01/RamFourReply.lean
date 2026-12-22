import RamFourChoice
import RamDiskInit

/-! Execute the square reply in the quotient with its outer apex masked. -/
namespace DFlat.Ram.Disk
open GraphMinor.Compute Physical Outside DFlat.Cycles DFlat.Cycles.Five DFlat.Ram.Probe

theorem ram_four_reply :
    ∃ cmd : Cmd, ∃ C : Nat, ∀ (c : Context) (s : State) (paint : Fin (c.n+1) → Color)
      (name : Fin 5 → Nat), Memory c s → Coloring c.graph paint →
      (∀ x : Fin (c.n+1), (s.arrs 1)[x.val]? = some (paint x).val) →
      Names ⟨c,s,initialValues paint⟩ name → Edges c.graph (squareArcs c) → DiskOrder c.graph (squareArcs c) →
      ∃ t time vals, Exec c.w cmd s t time ∧ time ≤ C*(c.n+1) ∧
        Stored c t vals ∧ t.regs 695 = 2 ∧ vals.bank 0 = paint ∧
        (∃ j m, Four.covers (c.ring 0) (c.ring 1) (c.ring 2) (c.ring 3) (vals.bank 0) (vals.bank 1) j m ∧
          t.regs 696 = 1 ∧ t.regs 697 = name (squareStart j) ∧
          t.regs 698 = (squareDrop j m).elim 0 (fun x => name x+1)) ∧
        LayoutRegs s t ∧
        ∀ a, a ∉ replayScratch → t.arrs a = s.arrs a := by
  obtain ⟨scheduleCmd,K,scheduleRun⟩ := ram_square_schedule
  obtain ⟨choiceCmd,J,choiceRun⟩ := ram_square_choice
  refine ⟨.seq prepare (.seq scheduleCmd choiceCmd),550+K+J,?_⟩
  intro c s paint name mem proper start names edges disk
  obtain ⟨a,i,init,initFee,inData,inLayout,inFrame⟩ := ram_prepare mem paint proper start
  let input : Instance := ⟨c,a,initialValues paint⟩
  obtain ⟨b,j,go,runFee,output⟩ := scheduleRun input ⟨inData,edges,disk⟩
  obtain ⟨v,out,first,cover⟩ := output.stored
  let chosen : Instance := ⟨c,b,v⟩
  have nameB : Names chosen name := ⟨fun x => by
    change (b.arrs 728)[x.val]? = some (name x)
    rw [output.frame _ (by decide),inFrame _ (by decide) (by decide)]
    exact names.read x, names.fits⟩
  obtain ⟨t,k,emit,emitFee,keepArr,keepReg,fields⟩ := choiceRun chosen ⟨out,name,nameB⟩
  have keepCount : t.regs 695 = b.regs 695 := keepReg _ (by decide) (by decide) (by decide)
  have store : Stored c t v := by
    have m := out.mem.of_frame (congrFun keepArr _) (congrFun keepArr _) (congrFun keepArr _)
      (congrFun keepArr _) (keepReg _ (by decide) (by decide) (by decide))
      (keepReg _ (by decide) (by decide) (by decide))
    refine ⟨m,?_,?_,?_,out.proper,out.altProper⟩
    · intro slot h x; rw [keepArr]; exact out.palettes slot h x
    · intro x; rw [keepArr]; exact out.mask x
    · intro x; rw [keepArr]; exact out.alt x
  refine ⟨t,i+(j+k),v,init.seq (go.seq emit),?_,store,keepCount.trans output.count,first,?_,?_,?_⟩
  · have runBudget : j ≤ K*(c.n+1) := runFee
    have emitBudget : k ≤ J*(c.n+1) := emitFee.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    calc i+(j+k) ≤ 550*(c.n+1)+(K*(c.n+1)+J*(c.n+1)) :=
           Nat.add_le_add initFee (Nat.add_le_add runBudget emitBudget)
         _ = _ := by simp only [Nat.add_mul]; ac_rfl
  · exact ⟨(squareChoice chosen).1,(squareChoice chosen).2,cover,fields name nameB⟩
  · have after : LayoutRegs b t := by
      intro r h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> exact keepReg _ (by decide) (by decide) (by decide)
    exact inLayout.trans (output.layout.trans after)
  · intro x outside
    have mem (y : Arr) (h : y ∈ initialCopies) : y ∈ replayScratch := by
      simp only [initialCopies,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [keepArr,output.frame x outside]
    exact inFrame _ (fun h => outside (mem x h)) (fun eq => outside (eq ▸ (by decide : 414 ∈ replayScratch)))

end DFlat.Ram.Disk
