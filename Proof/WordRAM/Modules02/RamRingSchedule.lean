import RamSchedule

/-! A frame's local loop stops either at a recursive request or at the
end of its cells. Its continuation can depend on the returned palette. -/

namespace DFlat.Ram.Dispatch
open GraphMinor.Compute Recurrence

/-- Charge only the local iterations actually executed before yielding.
The unused potential is returned with the cursor. -/
theorem while_until_pause {w : Nat} {test : Expr} {step : Cmd} {s : State}
    (I : State → Prop) (remaining credit : State → Nat)
    (value : ∀ u, I u → ∃ x, test.eval w u = some x)
    (advance : ∀ u x, I u → test.eval w u = some x → x ≠ 0 →
      ∃ t time, Exec w step u t time ∧ I t ∧ remaining t < remaining u ∧
        test.cost+time+credit t ≤ credit u)
    (start : I s) :
    ∃ t time, Exec w (.while test step) s t time ∧ I t ∧ test.eval w t = some 0 ∧
      time+credit t ≤ credit s+test.cost := by
  generalize hs : remaining s = fuel
  induction fuel using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    obtain ⟨x,read⟩ := value s start
    by_cases stop : x = 0
    · subst x
      exact ⟨s,test.cost,.while_false read,start,read,by omega⟩
    · obtain ⟨u,ku,run,active,short,bill⟩ := advance s x start read stop
      obtain ⟨t,kt,rest,last,halt,fee⟩ := ih (remaining u) (short.trans_le hs.le) active rfl
      exact ⟨t,test.cost+ku+kt,.while_true read stop run rest,last,halt,by omega⟩

def Prefix (h : Handlers) (w : Nat) (drive : Cmd) (s u : State) (preparation : Nat) : Prop :=
  ∀ t k, Exec w drive u t k → Walk w h s t (preparation+k)

structure RingPass {Request : Type} (I : Protocol Request) (h : Handlers) (w K n : Nat)
    (drive : Cmd) (answer : State → Prop) (Cursor : Type) where
  atCursor : Cursor → State → Prop
  remaining : Cursor → Nat
  past : Cursor → List Nat
  credit : Cursor → Nat
  run : ∀ q u, atCursor q u → ∃ t k, Exec w drive u t k ∧ k ≤ credit q ∧
    ((answer t ∧ ∃ order, (past q).reverse.Perm order ∧ Branch K n order) ∨
      ∃ child : Request, I.size child < n ∧ I.ready w child t ∧
        ∀ result, I.answer w child result →
          ∃ q' after prep, Prefix h w drive result after prep ∧ atCursor q' after ∧
            remaining q' < remaining q ∧ past q' = I.size child :: past q ∧
            prep+credit q'+k ≤ credit q)

theorem RingPass.schedule {Request Cursor : Type} {I : Protocol Request} {h : Handlers}
    {w K n : Nat} {drive : Cmd} {answer : State → Prop}
    (pass : RingPass I h w K n drive answer Cursor) (q : Cursor)
    {s u : State} {prep room : Nat} (prefixRun : Prefix h w drive s u prep)
    (active : pass.atCursor q u) (budget : prep+pass.credit q ≤ room) :
    Work I h w K n answer s (pass.past q) room := by
  generalize depth : pass.remaining q = fuel
  induction fuel using Nat.strongRecOn generalizing q s u prep room with
  | ind fuel ih =>
    obtain ⟨t,k,run,fee,endOrCall⟩ := pass.run q u active
    have walk := prefixRun t k run
    have paid : prep+k ≤ room := by omega
    rcases endOrCall with ⟨done,order,perm,branch⟩|⟨child,strict,ready,resume⟩
    · exact .finish_permuted walk done paid perm branch
    · refine .child walk paid strict ready ?_
      intro result out
      obtain ⟨next,after,more,prefixNext,readyNext,short,pastNext,timeNext⟩ := resume result out
      have less := short.trans_le depth.le
      have charge : more+pass.credit next ≤ room-(prep+k) := by omega
      have go := ih (pass.remaining next) less next prefixNext readyNext charge rfl
      simpa only [pastNext] using go

theorem ring_resume_prefix {h : Handlers} {drive resume : Cmd} {w cap prep : Nat}
    {s u : State} {xs : List Nat}
    (layout : h.ring = .seq resume drive) (atP : s.regs phase = 1)
    (hold : held cap (xs ++ [1]) s) (fit : cap+10 < 2^w)
    (run : Exec w resume (s.setReg sp xs.length) u prep) :
    Prefix h w drive s u (13+prep) := by
  intro t time tail
  have both : Exec w (if true then h.ring else h.config) (s.setReg sp xs.length) t (prep+time) := by
    simp only [ite_true,layout]
    exact run.seq tail
  simpa only [Nat.add_assoc] using return_step true atP hold fit both

end DFlat.Ram.Dispatch
