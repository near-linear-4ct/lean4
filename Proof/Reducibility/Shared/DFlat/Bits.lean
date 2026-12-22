import DFlat.Row
import Feasible

open Probe

namespace DFlat
variable {b l i d : Nat}

@[simp] theorem bit_low (w p : Nat) :
    (low w).testBit p = decide (p < w) := by
  simp [low, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

/-- Repeat a block of b·2^p bits on the next n axes. -/
def tile (b p x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => let v := tile b p x n
           v ||| (v <<< (b <<< (p+n)))

theorem tile_bound {p x : Nat} (hx : x < 2^(b <<< p)) (n : Nat) :
    tile b p x n < 2^(b <<< (p+n)) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [tile, Nat.add_succ, double]
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    · rw [Nat.shiftLeft_eq, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (by exact Nat.two_pow_pos _)

theorem tile_read {p x : Nat} (hl : l < b) (hx : x < 2^(b <<< p)) (n : Nat) (s : Row) :
    (tile b p x n).testBit (addr b l (p+n) s) = x.testBit (addr b l p s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lt := addr_lt hl (p+n) s
    rw [tile, Nat.add_succ, addr, Nat.testBit_or, Nat.testBit_shiftLeft]
    split
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (tile_bound hx n)
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))), Nat.add_sub_cancel]
      simp [ih]
    · simp [Nat.not_le.mpr lt, ih]

theorem shift_twice (x i j : Nat) : (x <<< i) <<< j = x <<< (i+j) := by
  simp [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_assoc]

theorem tile_shift (b p x n a : Nat) :
    tile b p x n <<< a = tile b p (x <<< a) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tile, tile, Nat.shiftLeft_or_distrib, shift_twice,
      Nat.add_comm _ a, ← shift_twice, ih]

theorem low_bound (w : Nat) : low w < 2^w := by
  simp only [low, Nat.shiftLeft_eq, Nat.one_mul]
  have := Nat.two_pow_pos w
  omega

theorem active_tile (b lanes d : Nat) :
    Feasible.replicateBits b lanes d = tile b 0 (low lanes) d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [Feasible.replicateBits, tile, ih]

theorem selector_tile (b d i : Nat) (hi : 0 < i) :
    repeatRows (b <<< (i-1)) (d-i) = tile b i (low (b <<< (i-1))) (d-i) := by
  generalize d-i = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeatRows, tile, ih, shift_twice, show i-1+(n+1) = i+n by omega]

theorem active_read {lanes : Nat} (hl : l < lanes) (hb : lanes ≤ b) (d : Nat) (s : Row) :
    (Feasible.replicateBits b lanes d).testBit (addr b l d s) = true := by
  have hx : low lanes < 2^(b <<< 0) := by
    simpa using Nat.lt_of_lt_of_le (low_bound lanes) (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  rw [active_tile]
  simpa [addr, hl] using tile_read (Nat.lt_of_lt_of_le hl hb) hx d s

abbrev selector (b d i : Nat) := repeatRows (b <<< (i-1)) (d-i)

theorem mask_read (hl : l < b) (hi : 0 < i) (h : i ≤ d) (s : Row) :
    (selector b d i).testBit (addr b l d s) = !(s i) := by
  unfold selector
  rw [selector_tile b d i hi]
  cases i with
  | zero => omega
  | succ j =>
    have e : j+1 + (d-(j+1)) = d := by omega
    have hx : low (b <<< j) < 2^(b <<< (j+1)) := by
      rw [double]
      exact Nat.lt_of_lt_of_le (low_bound _) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    have t := tile_read hl hx (d-(j+1)) s
    rw [e, addr.eq_2 b l s j, bit_low] at t
    change (tile b (j+1) (low (b <<< j)) _).testBit _ = _
    rw [t]
    have := addr_lt hl j s
    cases s (j+1) <;> simp <;> omega

theorem mask_high (hl : l < b) (hi : 0 < i) (h : i ≤ d) (s : Row) :
    (selector b d i <<< (b <<< (i-1))).testBit (addr b l d s) = s i := by
  unfold selector
  rw [selector_tile b d i hi]
  cases i with
  | zero => omega
  | succ j =>
    have e : j+1 + (d-(j+1)) = d := by omega
    have hx : (low (b <<< j) <<< (b <<< j)) < 2^(b <<< (j+1)) := by
      rw [double, Nat.shiftLeft_eq (low _), Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right (low_bound _) (Nat.two_pow_pos _)
    have t := tile_read hl hx (d-(j+1)) s
    rw [e, addr.eq_2 b l s j] at t
    rw [tile_shift]
    simp only [Nat.add_sub_cancel, t, Nat.testBit_shiftLeft, bit_low]
    have := addr_lt hl j s
    cases s (j+1) <;> simp <;> omega

end DFlat
