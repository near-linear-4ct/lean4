import RamPieceLookupRuntime

/-! First-return seek driven by a local membership test. Its running
time depends on the actual number of examined original darts. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane.Restrict

def seekPiece (probe move : Cmd) : Cmd :=
  .seq probe (.while (.op .eq (.reg 642) (.reg 653)) (.seq move probe))

variable {α : Type} {w C D : ℕ} {x y : α} {keep : α → Prop} {next : α → α}

private theorem seek_tested (probe move : Cmd) (Rep : α → State → Prop)
    (code : α → ℕ) (sentinel : ℕ) (one : 1 < 2^w)
    (codeFit : ∀ a, code a < 2^w) (sentinelFit : sentinel < 2^w)
    (sentinelAt : ∀ a u, Rep a u → u.regs 653 = sentinel)
    (correct : ∀ a, code a ≠ sentinel ↔ keep a)
    (probeExec : ∀ a u, Rep a u → ∃ t k, Exec w probe u t k ∧ k ≤ C ∧
      Rep a t ∧ t.regs 642 = code a)
    (moveExec : ∀ a u, ¬ keep a → Rep a u → ∃ t k, Exec w move u t k ∧ k ≤ D ∧ Rep (next a) t)
    {steps : ℕ} (cost : SeekCost next keep x y steps)
    {u : State} (rep : Rep x u) (tested : u.regs 642 = code x) :
    ∃ t k, Exec w (.while (.op .eq (.reg 642) (.reg 653)) (.seq move probe)) u t k ∧
      k ≤ steps*(C+D+3) ∧ Rep y t ∧ t.regs 642 = code y := by
  induction cost generalizing u with
  | @found a yes =>
    have check := (eval_op (bop := .eq) (LookupEval.reg tested (codeFit a))
      (LookupEval.reg (sentinelAt a u rep) sentinelFit)).trans (binop_eq one)
    rw [ite_eq_right ((correct a).mpr yes)] at check
    exact ⟨u,3,.while_false check,by omega,rep,tested⟩
  | @pass a b n notKept _ ih =>
    have same : code a = sentinel := Classical.byContradiction fun ne => notKept ((correct a).mp ne)
    have check := (eval_op (bop := .eq) (LookupEval.reg tested (codeFit a))
      (LookupEval.reg (sentinelAt a u rep) sentinelFit)).trans (binop_eq one)
    rw [ite_eq_left same] at check
    obtain ⟨v,k,moveRun,moveCost,rv⟩ := moveExec a u notKept rep
    obtain ⟨s,l,probeRun,probeCost,rs,read⟩ := probeExec (next a) v rv
    obtain ⟨t,time,run,remainder,out,result⟩ := ih rs read
    refine ⟨t,3+(k+l)+time,Exec.while_true check (by decide) (moveRun.seq probeRun) run,
      ?_,out,result⟩
    rw [Nat.succ_mul]
    omega

theorem ram_seek_piece_when (probe move : Cmd) (Rep : α → State → Prop)
    (code : α → ℕ) (sentinel : ℕ) (one : 1 < 2^w)
    (codeFit : ∀ a, code a < 2^w) (sentinelFit : sentinel < 2^w)
    (sentinelAt : ∀ a u, Rep a u → u.regs 653 = sentinel)
    (correct : ∀ a, code a ≠ sentinel ↔ keep a)
    (probeExec : ∀ a u, Rep a u → ∃ t k, Exec w probe u t k ∧ k ≤ C ∧
      Rep a t ∧ t.regs 642 = code a)
    (moveExec : ∀ a u, ¬ keep a → Rep a u → ∃ t k, Exec w move u t k ∧ k ≤ D ∧ Rep (next a) t)
    {steps : ℕ} (cost : SeekCost next keep x y steps) {s : State} (start : Rep x s) :
    ∃ t k, Exec w (seekPiece probe move) s t k ∧ k ≤ C+steps*(C+D+3) ∧
      Rep y t ∧ t.regs 642 = code y := by
  obtain ⟨u,k,probeRun,probeCost,rep,read⟩ := probeExec x s start
  obtain ⟨t,time,run,cost',out,result⟩ :=
    seek_tested probe move Rep code sentinel one codeFit sentinelFit sentinelAt correct
      probeExec moveExec cost rep read
  exact ⟨t,_,probeRun.seq run,by omega,out,result⟩

theorem ram_seek_piece (probe move : Cmd) (Rep : α → State → Prop)
    (code : α → ℕ) (sentinel : ℕ) (one : 1 < 2^w)
    (codeFit : ∀ a, code a < 2^w) (sentinelFit : sentinel < 2^w)
    (sentinelAt : ∀ a u, Rep a u → u.regs 653 = sentinel)
    (correct : ∀ a, code a ≠ sentinel ↔ keep a)
    (probeExec : ∀ a u, Rep a u → ∃ t k, Exec w probe u t k ∧ k ≤ C ∧
      Rep a t ∧ t.regs 642 = code a)
    (moveExec : ∀ a u, Rep a u → ∃ t k, Exec w move u t k ∧ k ≤ D ∧ Rep (next a) t)
    {steps : ℕ} (cost : SeekCost next keep x y steps) {s : State} (start : Rep x s) :
    ∃ t k, Exec w (seekPiece probe move) s t k ∧ k ≤ C+steps*(C+D+3) ∧
      Rep y t ∧ t.regs 642 = code y :=
  ram_seek_piece_when probe move Rep code sentinel one codeFit sentinelFit sentinelAt correct probeExec
    (fun a u _ => moveExec a u) cost start

end DFlat.Ram.Peel
