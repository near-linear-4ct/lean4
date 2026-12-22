import RamFold
import DFlat.Simultaneous.Round

/-! A RAM while loop for reinsertion. A batch costs at most C steps
and inserts at least a fraction 1/D of the remaining records. This
argument does not require an instruction storing the large constant D. -/
namespace DFlat.Ram.Repeat
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
variable {w D C : ℕ} {I : ℕ → State → Prop} {cmd : Cmd}
  {s u t : State} {x y a b : ℕ}

def loop (cmd : Cmd) := Cmd.while (.reg 455) cmd

structure Progress (w D C : ℕ) (I : ℕ → State → Prop) (cmd : Cmd) : Prop where
  pos : 0 < D
  count : ∀ x s, I x s → s.regs 455 = x ∧ x < 2^w
  step : ∀ x s, I x s → 0 < x → ∃ t k y,
    Exec w cmd s t k ∧ k ≤ C ∧ I y t ∧ y ≤ x ∧ x ≤ D*(x-y)

def Segment (w : ℕ) (cmd : Cmd) (s t : State) (cost : ℕ) :=
  ∀ z k, Exec w (loop cmd) t z k → ∃ j, Exec w (loop cmd) s z j ∧ j ≤ cost+k

theorem Segment.join (p : Segment w cmd s u a) (q : Segment w cmd u t b) :
    Segment w cmd s t (a+b) := by
  intro z k ex
  obtain ⟨l,run,bound⟩ := q z k ex
  obtain ⟨j,go,time⟩ := p z l run
  exact ⟨_,go,by omega⟩

theorem batch (h : Progress w D C I cmd) (valid : I x s) (n : ℕ) :
    ∃ t y, I y t ∧ y ≤ x ∧ n*y ≤ D*(x-y) ∧ Segment w cmd s t ((C+1)*n) := by
  induction n generalizing x s with
  | zero => exact ⟨s,x,valid,le_rfl,by simp,fun z k ex => ⟨k,ex,by omega⟩⟩
  | succ n ih =>
    by_cases pos : 0 < x
    · obtain ⟨u,k,m,step,tm,rest,le,amount⟩ := h.step x s valid pos
      obtain ⟨t,y,out,small,cost,path⟩ := ih rest
      have test : (Expr.reg 455).eval w s = some x := by
        obtain ⟨count,fit⟩ := h.count x s valid
        simp [count,fit]
      have first : Segment w cmd s u (C+1) := by
        intro z j go
        exact ⟨_,Exec.while_true test (by omega) step go,by rw [Expr.cost_reg];omega⟩
      refine ⟨t,y,out,small.trans le,?_,?_⟩
      · rw [Nat.succ_mul,show x-y = (m-y)+(x-m) by omega,Nat.mul_add D]
        exact Nat.add_le_add cost (small.trans (le.trans amount))
      · rw [Nat.mul_succ,Nat.add_comm]
        exact first.join path
    · have z : x = 0 := by omega
      subst x
      exact ⟨s,0,valid,le_rfl,by simp,fun _ k ex => ⟨k,ex,by omega⟩⟩

theorem done (h : Progress w D C I cmd) (valid : I x s) (d : ℕ) (size : x < 2^d) :
    ∃ t k, Exec w (loop cmd) s t k ∧ k ≤ (C+1)*D*d + 1 ∧ I 0 t := by
  induction d generalizing x s with
  | zero =>
    have z : x = 0 := by simpa using size
    subst x
    have stop : (Expr.reg 455).eval w s = some 0 := by simp [(h.count _ _ valid).1]
    exact ⟨_,_,Exec.while_false stop,by simp,valid⟩
  | succ d ih =>
    obtain ⟨u,y,inv,le,cost,path⟩ := batch h valid D
    have half : y ≤ x-y := Nat.le_of_mul_le_mul_left cost h.pos
    rw [Nat.pow_succ] at size
    obtain ⟨z,k,go,time,final⟩ := ih inv (by omega)
    obtain ⟨j,run,total⟩ := path _ _ go
    exact ⟨z,j,run,by rw [Nat.mul_succ _ d];omega,final⟩

theorem logarithmic (h : Progress w D C I cmd) (valid : I x s) :
    ∃ t k, Exec w (loop cmd) s t k ∧ k ≤ (C+1)*D*(x.log2+1) + 1 ∧ I 0 t :=
  done h valid _ Nat.lt_log2_self

#print axioms logarithmic
end DFlat.Ram.Repeat
