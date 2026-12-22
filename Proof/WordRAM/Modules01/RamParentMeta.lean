import RamRingBoot

/-! Restore the parent's window metadata after a cell's solution. -/
namespace DFlat.Ram.Peel
open GraphMinor.Compute Physical Dispatch
variable {w floor cap : Nat} {s prior v t : State} {tape left right : List Nat}

def ringResumeState (v t : State) : State :=
  ⟨t.regs,fun a => if a ∈ ringTables then v.arrs a else t.arrs a⟩

theorem ring_resume_view (h : Rebase.View ringLayout w floor v s)
    (previous : held cap (tape++left) s) (returned : held cap (tape++right) t)
    (restore : ∀ r ∈ ringLayout.reserved, t.regs r = s.regs r)
    (inside : ∀ a p, ringLayout.slot a = some p → s.regs p.1+s.regs p.2 ≤ tape.length) :
    Rebase.View ringLayout w floor (ringResumeState v t) t := by
  refine h.resume_append rfl previous returned restore inside ?_ ?_ rfl
  · intro a p occupied
    have mem : a ∈ ringTables := by
      by_contra gone
      simp [ringLayout,parkedLayout,gone] at occupied
    simp [ringResumeState,mem]
  · intro a _ outside
    have gone : a ∉ ringTables := by
      intro mem
      simp [ringLayout,parkedLayout,mem] at outside
    simp [ringResumeState,gone]

theorem ring_reserved_mem (r : Reg) (h : r ∈ ringLayout.reserved) : r ∈ ringRegisters := by
  have mem : r ∈ slotRegs ringTables := List.mem_toFinset.mp h
  exact List.mem_append_right _ mem

theorem ram_pop_parent_meta (before : State) (stack : held cap (tape ++ ringRegisters.map before.regs) s)
    (fits : ∀ r ∈ ringRegisters, before.regs r < 2^w) (fit : cap+10 < 2^w) :
    ∃ t time, Exec w (popMeta ringRegisters) s t time ∧ time ≤ 9*ringRegisters.length+1 ∧
      held cap tape t ∧ t.arrs = s.arrs ∧
      (∀ r ∈ ringRegisters, t.regs r = before.regs r) ∧
      ∀ r, r ≠ sp → r ∉ ringRegisters → t.regs r = s.regs r := by
  let entries := ringRegisters.map fun r => (r,before.regs r)
  have regs : entries.map Prod.fst = ringRegisters := by simp [entries,List.map_map,Function.comp_def]
  have values : entries.map Prod.snd = ringRegisters.map before.regs := by
    simp [entries,List.map_map,Function.comp_def]
  have read (p : Reg × Nat) (h : p ∈ entries) : p.1 ≠ sp ∧ p.2 < 2^w := by
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp h
    have exclude : sp ∉ ringRegisters := by decide
    exact ⟨fun eq => exclude (eq ▸ mem),fits r mem⟩
  obtain ⟨t,time,run,fee,heldT,loaded,arrs,other⟩ :=
    ram_pop_meta entries (values.symm ▸ stack) fit (regs.symm ▸ ring_registers_distinct) read
  refine ⟨t,time,regs ▸ run,?_,heldT,arrs,?_,?_⟩
  · simpa [entries] using fee
  · exact fun r h => loaded (r,before.regs r) (List.mem_map.mpr ⟨r,h,rfl⟩)
  · exact fun r ne h => other r ne (regs.symm ▸ h)

end DFlat.Ram.Peel
