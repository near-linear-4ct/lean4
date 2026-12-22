import TransferRam

/-! A RAM allocation pays for its full length. Arrays initialized in a
bounded execution therefore occupy bounded space, and their words fit. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

def ArrayFit (w : Nat) (a : Arr) (s : State) : Prop :=
  (s.arrs a).length < 2^w ∧ ∀ x ∈ s.arrs a, x < 2^w

theorem Exec.array_length {w : Nat} {cmd : Cmd} {s t : State} {time : Nat}
    (run : Exec w cmd s t time) (a : Arr) :
    (t.arrs a).length ≤ (s.arrs a).length + time := by
  induction run with
  | skip => omega
  | assign => simp
  | @write b i e s j x _ _ _ =>
    by_cases eq : a = b <;> simp [eq]
  | @alloc b e s N _ =>
    by_cases eq : a = b
    · simp [eq]; omega
    · simp [eq]
  | seq _ _ ih jh => omega
  | ite_true _ _ _ ih => omega
  | ite_false _ _ ih => omega
  | while_false => omega
  | while_true _ _ _ _ ih jh => omega

theorem Exec.array_fit {w : Nat} {cmd : Cmd} {s t : State} {time : Nat}
    (run : Exec w cmd s t time) (a : Arr) (initial : ArrayFit w a s) :
    ArrayFit w a t := by
  induction run with
  | skip => exact initial
  | assign => exact initial
  | @write b i e s j x _ value valid =>
    by_cases eq : a = b
    · subst a
      refine ⟨by simpa using initial.1,?_⟩
      intro y mem
      rw [State.writeArr_arrs_self] at mem
      obtain ⟨k,hk,atY⟩ := List.mem_iff_getElem.mp mem
      by_cases same : j = k
      · subst k
        rw [List.getElem_set_self] at atY
        exact atY ▸ Expr.eval_lt value
      · rw [List.getElem_set_ne same] at atY
        exact atY ▸ initial.2 _ (List.getElem_mem (by simpa using hk))
    · simpa only [ArrayFit,State.writeArr_arrs_ne _ _ _ eq] using initial
  | @alloc b e s N size =>
    by_cases eq : a = b
    · subst a
      refine ⟨by simpa using Expr.eval_lt size,?_⟩
      intro x mem
      have h : x = 0 := List.eq_of_mem_replicate (by simpa using mem)
      exact h ▸ Nat.two_pow_pos w
    · simpa only [ArrayFit,State.setArr_arrs_ne _ _ eq] using initial
  | seq _ _ ih jh => exact jh (ih initial)
  | ite_true _ _ _ ih => exact ih initial
  | ite_false _ _ ih => exact ih initial
  | while_false => exact initial
  | while_true _ _ _ _ ih jh => exact jh (ih initial)

end DFlat.Ram.Physical
