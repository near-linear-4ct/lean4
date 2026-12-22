import RamKempeCsr
import RamSwitch

namespace DFlat.Ram.Physical.KempeGraph
open GraphMinor.Compute Plane Simultaneous

def classifyProgram := Cmd.seq csrProgram program

theorem classify {n e f w : ℕ} {G : Rotation n e f} {s : State}
    (tri : G.Triangulated) (active : Fin (n+1) → Bool)
    (paint : Fin (n+1) → Outside.Color) (size : s.regs 30 = n+1) (ends : Endpoints s G)
    (stored : PaintAt s active paint) (width : wordSize 4 (n+1) ≤ w) :
    ∃ u k, Exec w classifyProgram s u k ∧ k ≤ 13800*(n+1) ∧
      u.regs 30 = n+1 ∧ Endpoints u G ∧ PaintAt u active paint ∧
      (∀ a : ℕ, 220 ≤ a → a ≤ 300 ∨ (303 ≤ a ∧ a ≤ 409) ∨ 424 < a → u.arrs a = s.arrs a) ∧
      ∃ T : Tags (activeAdj G active) paint,
        ∀ t x, (u.arrs (tagArray t))[x.val]? = some (T.label t x) ∧ T.label t x < n+1 := by
  obtain ⟨v,j,prepare,tm,csrs,frame,nv,ev⟩ := ram_kempe_csrs tri active paint size ends stored width
  obtain ⟨u,k,scan,cost,T,exactTags⟩ := ram_tags G tri active paint csrs width
  have kept (a : ℕ) (ok : a = 36 ∨ a = 37 ∨ (220 ≤ a ∧ a ≤ 300) ∨ (303 ≤ a ∧ a ≤ 409) ∨ 424 < a) :
      u.arrs a = s.arrs a := by
    have h : a ∉ scratchArrays := by
      simp only [scratchArrays,Finset.mem_insert,Finset.mem_singleton]
      omega
    have other (t : Fin 3) : a ≠ tagArray t := by unfold tagArray;omega
    exact (program_frame scan h other).trans (frame a (by omega : a < 410 ∨ 412 < a) (by omega : a < 420 ∨ 424 < a))
  refine ⟨_,_,prepare.seq scan,by omega,
    (program_regs scan (by decide : 30 < 512)).trans (nv.trans size),
    ⟨(program_regs scan (by decide : 37 < 512)).trans (ev.trans ends.1),?_⟩,
    ⟨?_,?_⟩,fun a le h => kept a (by omega),T,exactTags⟩
  · intro a
    rw [kept _ (by split <;> omega)]
    exact ends.2 _
  · intro x;rw [kept 400 (by decide)];exact stored.mask _
  · intro x;rw [kept 401 (by decide)];exact stored.colors _

#print axioms classify
end DFlat.Ram.Physical.KempeGraph
