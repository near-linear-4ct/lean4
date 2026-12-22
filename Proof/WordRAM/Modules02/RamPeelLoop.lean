import RamPeel
import GraphMinor.Compute.Logic
import GraphMinor.Compute.PlanarityRamSolveList

/-! The outer peeling loop follows the FIFO until it is empty. Its proof
only needs the queue cursors and one verified transition. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

def peelLoop (step : Cmd) : Cmd :=
  .while (.op .lt (.reg 618) (.reg 619)) step

variable {N m w C : ℕ}

theorem ram_peel_loop (T : Tree N m) (step : Cmd) (Rep : Status N m → State → Prop)
    (word : N+1 < 2^w)
    (cursors : ∀ p s, Rep p s → s.regs 618 = p.output.length ∧
      s.regs 619 = p.output.length+p.pending.length)
    (advance : ∀ {p : Status N m} {s : State} {v : Fin N} {rest : List (Fin N)} {i : Fin m},
      Valid T p → Rep p s → p.pending = v :: rest → i ∈ p.remaining → T.child i = v →
        ∃ t time, Exec w step s t time ∧ time ≤ C ∧ Rep (pop T p i rest) t)
    {s : State} (p : Status N m) (valid : Valid T p) (rep : Rep p s) :
    ∃ q t time, Exec w (peelLoop step) s t time ∧ time ≤ 3+p.remaining.card*(C+3) ∧
      Relation.ReflTransGen (Step T) p q ∧ q.remaining = ∅ ∧ Valid T q ∧ Rep q t := by
  obtain ⟨head,tail⟩ := cursors p s rep
  have cap := valid.queue_capacity T
  have readHead : (Expr.reg 618).eval w s = some p.output.length :=
    by simp [head, show p.output.length < 2^w by omega]
  have readTail : (Expr.reg 619).eval w s = some (p.output.length+p.pending.length) :=
    by simp [tail, show p.output.length+p.pending.length < 2^w by omega]
  have compare := (eval_op (bop := .lt) readHead readTail).trans (binop_lt (show 1 < 2^w by omega))
  cases front : p.pending with
  | nil =>
    have stop := (valid.pending_empty_iff T).mp front
    rw [front] at compare
    simp only [List.length_nil, Nat.add_zero, lt_irrefl, ↓reduceIte] at compare
    exact ⟨p,s,3,Exec.while_false compare,by simp [stop],.refl,stop,valid,rep⟩
  | cons v rest =>
    obtain ⟨i, live, child, _, _⟩ := valid.head_edge T front
    rw [front] at compare
    simp only [List.length_cons, Nat.lt_add_of_pos_right (Nat.succ_pos _), ↓reduceIte] at compare
    obtain ⟨u,k,one,oneCost,next⟩ := advance valid rep front live child
    have nextValid := valid.pop T front live child
    obtain ⟨q,t,k',go,restCost,path,finish,done,layout⟩ :=
      ram_peel_loop T step Rep word cursors advance (s := u) (pop T p i rest) nextValid next
    have less : (pop T p i rest).remaining.card + 1 = p.remaining.card :=
      Finset.card_erase_add_one live
    refine ⟨q,t,3+k+k',Exec.while_true compare (by decide) one go,?_,
      (Relation.ReflTransGen.single (.leaf front live child)).trans path,finish,done,layout⟩
    rw [← less,Nat.succ_mul]
    omega
termination_by p.remaining.card
decreasing_by
  exact Finset.card_erase_lt_of_mem live

end DFlat.Ram.Peel
