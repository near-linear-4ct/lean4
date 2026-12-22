import RamProbe

/-! Boolean composition and word comparisons for finite RAM tests. -/

namespace DFlat.Ram.Probe
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

variable {ι α : Type} {M : Model ι} {P : ι → Prop}
    {b d : ι → Bool} {u v : ι → Nat}

theorem Known.not (p : Known M P b) : Known M P (fun i => !b i) :=
  Plan.map p (fun x => !x) (fun _ _ _ h => congrArg Bool.not h)

/-- Evaluate the second test only on the branch where the first succeeds. -/
theorem Known.andThen (p : Known M P b) (q : Known M (fun i => P i ∧ b i = true) d) :
    Known M P (fun i => b i && d i) := by
  apply p.branch
  · exact q.congr (fun i h => by simp [h.2])
  · exact .leaf false (fun i h => by simp [h.2])

/-- Evaluate the second test only on the branch where the first fails. -/
theorem Known.orElse (p : Known M P b) (q : Known M (fun i => P i ∧ b i = false) d) :
    Known M P (fun i => b i || d i) := by
  apply p.branch
  · exact .leaf true (fun i h => by simp [h.2])
  · exact q.congr (fun i h => by simp [h.2])

theorem Known.and (p : Known M P b) (q : Known M P d) : Known M P (fun i => b i && d i) :=
  p.andThen (q.mono fun _ h => h.1)

theorem Known.or (p : Known M P b) (q : Known M P d) : Known M P (fun i => b i || d i) :=
  p.orElse (q.mono fun _ h => h.1)

theorem Known.all (xs : List α) {f : ι → α → Bool}
    (tests : ∀ a ∈ xs, Known M P (fun i => f i a)) : Known M P (fun i => xs.all (f i)) := by
  induction xs with
  | nil => exact Known.fixed M P true
  | cons a xs ih =>
    exact (tests a List.mem_cons_self).and (ih fun x hx => tests x (List.mem_cons_of_mem _ hx))

theorem Known.any (xs : List α) {f : ι → α → Bool}
    (tests : ∀ a ∈ xs, Known M P (fun i => f i a)) : Known M P (fun i => xs.any (f i)) := by
  induction xs with
  | nil => exact Known.fixed M P false
  | cons a xs ih =>
    exact (tests a List.mem_cons_self).or (ih fun x hx => tests x (List.mem_cons_of_mem _ hx))

private theorem bool_fits (x : Bool) {w : Nat} (wide : 1 < 2^w) : x.toNat < 2^w :=
  Nat.lt_of_le_of_lt (by cases x <;> decide) wide

private theorem Word.compare (p : Word M P u) (q : Word M P v) (op : BinOp)
    (f : Nat → Nat → Bool) (raw : ∀ a z, op.raw a z = some (f a z).toNat) :
    Known M P (fun i => f (u i) (v i)) := by
  refine Plan.bind p fun a => Plan.bind (q.mono fun _ h => h.1) fun z => ?_
  refine .test (.op op a z) (fun i => (f (u i) (v i)).toNat) ?_ (.leaf false ?_) (.leaf true ?_)
  · intro i h
    rw [Has, eval_op h.1.2 h.2, BinOp.eval, raw]
    exact checkWord_of_lt (bool_fits _ (M.wide i))
  · intro i h
    cases e : f (u i) (v i) <;> simp_all
  · intro i h
    cases e : f (u i) (v i) <;> simp_all

theorem Word.lt (p : Word M P u) (q : Word M P v) : Known M P (fun i => decide (u i < v i)) := by
  apply p.compare q .lt (fun a z => decide (a < z))
  intro a z
  by_cases h : a < z <;> simp [BinOp.raw, h]

theorem Word.le (p : Word M P u) (q : Word M P v) : Known M P (fun i => decide (u i ≤ v i)) := by
  apply p.compare q .le (fun a z => decide (a ≤ z))
  intro a z
  by_cases h : a ≤ z <;> simp [BinOp.raw, h]

theorem Word.const (value : Nat) (fits : ∀ i, P i → value < 2^(M.w i)) :
    Word M P (fun _ => value) :=
  .leaf (.const value) fun i h => eval_const (fits i h)

/-- Store the Boolean as a word while preserving every array and other register. -/
theorem Known.store (p : Known M P b) (r : Reg) :
    Realizes M P (fun i t => t = (M.s i).setReg r (b i).toNat) := by
  have value : Word M P (fun i => (b i).toNat) :=
    Plan.map p (fun x => Expr.const x.toNat) fun i x _ h => by
      change Has M i (.const x.toNat) (b i).toNat
      rw [h]
      exact eval_const (bool_fits x (M.wide i))
  exact value.store r

end DFlat.Ram.Probe
