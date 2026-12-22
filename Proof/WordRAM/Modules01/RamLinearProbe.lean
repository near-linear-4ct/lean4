import RamProbe

/-! Compile a finite collection of tests whose branches run linear
programs. The measured size is fixed by the input instance. -/
namespace DFlat.Ram.Probe
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
variable {ι α : Type} {M : Model ι} {P : ι → Prop} {R : ι → α → Prop}

def RealizesLinear (M : Model ι) (P : ι → Prop) (size : ι → Nat)
    (post : ι → State → Prop) :=
  ∃ program : Cmd, ∃ bound : Nat, ∀ i, P i →
    ∃ t k, Exec (M.w i) program (M.s i) t k ∧ k ≤ bound*(size i+1) ∧ post i t

theorem Plan.compileLinear (p : Plan M R P) {size : ι → Nat} {post : ι → State → Prop}
    (leaf : ∀ a, RealizesLinear M (fun i => P i ∧ R i a) size post) :
    RealizesLinear M P size post := by
  induction p with
  | leaf a ok =>
    obtain ⟨cmd,bound,run⟩ := leaf a
    exact ⟨cmd,bound,fun i hp => run i ⟨hp,ok i hp⟩⟩
  | test e u ok _ _ left right =>
    obtain ⟨c,b,h⟩ := left (fun a => by
      obtain ⟨cmd,bound,run⟩ := leaf a
      exact ⟨cmd,bound,fun i p => run i ⟨p.1.1,p.2⟩⟩)
    obtain ⟨d,f,g⟩ := right (fun a => by
      obtain ⟨cmd,bound,run⟩ := leaf a
      exact ⟨cmd,bound,fun i p => run i ⟨p.1.1,p.2⟩⟩)
    refine ⟨.ite e d c,e.cost+max b f,?_⟩
    intro i hi
    have fee : e.cost ≤ e.cost*(size i+1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    by_cases z : u i = 0
    · obtain ⟨t,k,run,time,out⟩ := h i ⟨hi,z⟩
      have ev := ok i hi
      rw [z] at ev
      refine ⟨t,_,Exec.ite_false ev run,?_,out⟩
      rw [Nat.add_mul]
      exact Nat.add_le_add fee (time.trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)))
    · obtain ⟨t,k,run,time,out⟩ := g i ⟨hi,z⟩
      refine ⟨t,_,Exec.ite_true (ok i hi) z run,?_,out⟩
      rw [Nat.add_mul]
      exact Nat.add_le_add fee (time.trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))

end DFlat.Ram.Probe
