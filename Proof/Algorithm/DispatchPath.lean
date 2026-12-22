import DispatchBeforeCell
import DFlat.Plane.CellWorkBound

/-! Extend the still-open local loop segment. -/
namespace DFlat.Ram.Recovery.DriverLoop
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Dispatch Recurrence Recurrence.Tree
open Plane.Rotation.Laminar

theorem RingCommands.after_step (C : RingCommands) {h : Handlers} {w prep fee : Nat}
    {s u v : State} (prefixRun : Prefix h w C.drive s u prep)
    (test : localPending.eval w u = some 1) (step : Exec w C.step u v fee) :
    Prefix h w C.drive s v (prep+(3+fee)) := by
  intro t k run
  cases run with
  | seq loop finish =>
    have append := Exec.while_true test (by decide : 1 ≠ 0) step loop
    simpa only [show localPending.cost = 3 from rfl,Nat.add_assoc] using prefixRun _ _ (append.seq finish)

theorem RingCommands.paused (C : RingCommands) {w : Nat} {s : State} (atP : s.regs ringStatus = 1)
    (wide : 2 < 2^w) : Exec w C.drive s s 7 := by
  have r : (Expr.reg ringStatus).eval w s = some 1 := by simp [atP,show 1 < 2^w by omega]
  have stop : localPending.eval w s = some 0 :=
    (eval_op r (eval_const (by omega : 0 < 2^w))).trans ((binop_eq (by omega : 1 < 2^w)).trans rfl)
  have next : localFinished.eval w s = some 0 :=
    (eval_op r (eval_const wide)).trans ((binop_eq (by omega : 1 < 2^w)).trans rfl)
  exact (Exec.while_false stop).seq (.ite_false next (.skip _))

theorem RingCommands.finished (C : RingCommands) {w fee : Nat} {s t : State}
    (atP : s.regs ringStatus = 2) (wide : 2 < 2^w) (done : Exec w C.finish s t fee) :
    Exec w C.drive s t (3+(3+fee)) := by
  have r : (Expr.reg ringStatus).eval w s = some 2 := by simp [atP,wide]
  have stop : localPending.eval w s = some 0 :=
    (eval_op r (eval_const (by omega : 0 < 2^w))).trans ((binop_eq (by omega : 1 < 2^w)).trans rfl)
  have next : localFinished.eval w s = some 1 :=
    (eval_op r (eval_const wide)).trans ((binop_eq (by omega : 1 < 2^w)).trans rfl)
  exact (Exec.while_false stop).seq (.ite_true next (by decide) done)

theorem local_pending_one {w : Nat} {s : State} (reg : s.regs ringStatus = 0) (wide : 1 < 2^w) :
    localPending.eval w s = some 1 :=
  (eval_op (by simp [reg] : (Expr.reg ringStatus).eval w s = some 0)
    (eval_const (by omega : 0 < 2^w))).trans ((binop_eq wide).trans rfl)

section History
open Plane
variable {n e f K : Nat} {L : List (List (Plane.Dart e))} {D : Domains n L}
  {steps : List (Part n L)} {sizes : List Nat}

def SeenSizes (n rings : Nat) (sizes : List Nat) := (sizes.filter (cellBig n rings)).reverse

theorem seen_small {m : Nat} (small : cellBig (n+1) L.length m = false) :
    SeenSizes (n+1) L.length (sizes++[m]) = SeenSizes (n+1) L.length sizes := by
  simp [SeenSizes,List.filter_append,small]

theorem seen_big {m : Nat} (big : cellBig (n+1) L.length m = true) :
    SeenSizes (n+1) L.length (sizes++[m]) = m :: SeenSizes (n+1) L.length sizes := by
  simp [SeenSizes,List.filter_append,big]

private theorem witness_sizes {α : Type} (bf : α → Nat) {cs : List α} {ns : List Nat}
    (trace : List.Forall₂ (fun c n => n ≤ bf c) cs ns) (unique : cs.Nodup) :
    ∃ size : α → Nat, cs.map size = ns ∧ ∀ c ∈ cs, size c ≤ bf c := by
  classical
  induction trace with
  | nil => exact ⟨fun _ => 0,rfl,by simp⟩
  | @cons c n cs ns le _ ih =>
    have spec := List.nodup_cons.mp unique
    obtain ⟨g,eq,bounded⟩ := ih spec.2
    let size (x : α) := if x=c then n else g x
    have keep (x : α) (h : x ∈ cs) : size x = g x := by
      have ne : x ≠ c := fun e => spec.1 (e ▸ h)
      simp [size,ne]
    have map : cs.map size = cs.map g := List.map_congr_left keep
    refine ⟨size,by simp only [List.map_cons,show size c = n by simp [size],map,eq],?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|later
    · simpa [size] using le
    · rw [keep x later]; exact bounded x later

theorem witnessed_branch {G : Rotation n e f} {root : Fin (n+1)} {cs : List (Part n L)}
    (decomp : Decomposition G L root D cs) (many : n+1 ≤ K*L.length)
    (perm : steps.Perm cs) (unique : steps.Nodup)
    (trace : List.Forall₂ (fun c n => n ≤ ceiling D.rim c) steps sizes) :
    ∃ order, (SeenSizes (n+1) L.length sizes).reverse.Perm order ∧ Branch K (n+1) order := by
  obtain ⟨size,eq,bounds⟩ := witness_sizes (ceiling D.rim) trace unique
  have fits (c : Part n L) (mem : c ∈ cs) := bounds c (perm.mem_iff.mpr mem)
  have time := decomp.cell_time many size (fun _ => 0) fits perm
  refine ⟨_,?_,time.branch⟩
  rw [cellCalls_sizes]
  change ((sizes.filter fun m => decide (100*(n+1+7*L.length) < m*L.length)).reverse.reverse).Perm _
  simpa only [List.reverse_reverse,recursive,eq] using time.recursive_perm

end History
end DFlat.Ram.Recovery.DriverLoop
