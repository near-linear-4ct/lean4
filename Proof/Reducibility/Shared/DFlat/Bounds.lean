import DFlat.Half
open Probe
namespace DFlat
variable {b i j d n x : Nat}

theorem shift_bound {h k : Nat} (hx : x < 2^h) (hk : k ≤ n) :
    (x <<< k) < 2^(h+n) := by
  rw [Nat.shiftLeft_eq, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hk) (Nat.two_pow_pos _)

theorem top_bound (hi : 0 < i) (hid : i ≤ d) (hx : x < 2^(b <<< d)) :
    top b d i x < 2^(b <<< d) := by
  by_cases e : i = d
  · subst i; simpa [top]
  cases d with
  | zero => omega
  | succ d =>
    simp only [top, beq_iff_eq, ite_eq_right e, Nat.add_sub_cancel]
    have hm := upper_bound b hi (show i ≤ d by omega)
    apply Nat.xor_lt_two_pow
    · apply Nat.xor_lt_two_pow hx
      apply Nat.and_lt_two_pow
      rw [double]
      exact Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    · rw [double]
      exact shift_bound (Nat.and_lt_two_pow _ hm) (Nat.sub_le _ _)

theorem flip_bound (hid : i ≤ d) (hx : x < 2^(b <<< d)) :
    Probe.flip b d i x < 2^(b <<< d) := by
  by_cases e : i = 0
  · subst i; simpa [Probe.flip]
  simp only [Probe.flip, beq_iff_eq, ite_eq_right e]
  apply Nat.or_lt_two_pow
  · apply Nat.lt_of_le_of_lt _ (upper_bound b (show 0 < i by omega) hid)
    simp only [selector, Nat.shiftLeft_eq]
    exact Nat.mul_le_mul_right _ Nat.and_le_right
  · exact Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx)

theorem small_upper {h : Nat} (hx : x < 2^(h+h)) : x >>> h < 2^h := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  exact hx

theorem halve_bound (hj : j < i) (hi : i ≤ d+1) (hx : x < 2^(b <<< (d+1))) :
    halve b d i j x < 2^(b <<< d) := by
  apply Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (low_bound _))
  apply flip_bound (by omega)
  apply small_upper
  have ht := top_bound (by omega : 0 < i) hi hx
  rwa [double] at ht

theorem mask_fixed (hx : x < 2^n) : x &&& low n = x := by
  simp only [low, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow hx

theorem fold_le (f : Nat → Nat → Nat) (hf : ∀ a t, f a t ≤ a) (L : List Nat) (x : Nat) :
    L.foldl f x ≤ x := by
  induction L generalizing x with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (ih _) (hf _ _)

theorem replicate_bound {lanes : Nat} (hb : lanes ≤ b) (d : Nat) :
    Feasible.replicateBits b lanes d < 2^(b <<< d) := by
  have hz : low lanes < 2^(b <<< 0) := by
    simpa using Nat.lt_of_lt_of_le (low_bound lanes) (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  rw [active_tile]
  simpa using tile_bound hz d

end DFlat
