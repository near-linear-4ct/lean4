import DFlat.Bits

open Probe
namespace DFlat
variable {b l i d : Nat}

-- Within a row each lane is untouched. Axis zero is the parity bit.
theorem flip_read (hl : l < b) (h : i ≤ d) (s : Row) (x : Nat) :
    (Probe.flip b d i x).testBit (addr b l d s) = x.testBit (addr b l d (toggle i s)) := by
  by_cases e : i = 0
  · subst i; simp [Probe.flip]
  have hi : 0 < i := by omega
  have m := mask_high hl hi h s
  rw [Nat.testBit_shiftLeft] at m
  unfold selector at m
  simp only [Probe.flip, beq_iff_eq, ite_eq_right e, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_and, Nat.testBit_shiftRight]
  have hh := mask_read hl hi h s
  unfold selector at hh
  rw [hh]
  cases hs : s i with
  | false =>
    rw [addr_toggle b l s hi h hs, Nat.add_comm (addr _ _ _ s)]
    rw [hs] at m
    simp only [Bool.not_false, Bool.and_true]
    generalize (addr b l d s) = q at *
    cases hx : x.testBit (q - (b <<< (i-1))) <;> simp_all
  | true =>
    have hp : (toggle i s) i = false := by simp [toggle, e, hs]
    have p := addr_toggle b l (toggle i s) hi h hp
    rw [toggle_twice] at p
    rw [hs, Bool.and_eq_true] at m
    simp only [m.1, m.2, Bool.true_and, Bool.and_true, Bool.not_true, Bool.and_false, Bool.or_false]
    rw [p, Nat.add_sub_cancel]

/-- Swap bit pairs at a fixed displacement. The mask selects the lower index. -/
theorem exchange_read (x mask gap q : Nat)
    (disjoint : (mask.testBit q && (mask <<< gap).testBit q) = false) :
    (exchange x (gap,mask)).testBit q =
      (if mask.testBit q then x.testBit (gap+q)
       else if (mask <<< gap).testBit q then x.testBit (q-gap)
       else x.testBit q) := by
  simp only [exchange, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight] at disjoint ⊢
  by_cases hg : gap ≤ q
  · simp only [show decide (q ≥ gap) = true by simp [hg], Bool.true_and,
      Nat.add_sub_of_le hg] at disjoint ⊢
    cases a : mask.testBit q <;> cases b : mask.testBit (q-gap) <;> simp_all <;> grind
  · simp only [show decide (q ≥ gap) = false by simp [hg], Bool.false_and]
    cases mask.testBit q <;> simp

private theorem swap_addr {d : Nat} (b l : Nat) (h : i ≤ d) (hi : 0 < i)
    (s : Row) (hd : s (d+1) = false) (hc : s i = true) :
    addr b l (d+1) (swap (d+1) i s) =
      (b <<< d) - (b <<< (i-1)) + addr b l (d+1) s := by
  have q : addr b l d (swap (d+1) i s) = addr b l d (toggle i s) := by
    apply addr_congr; intro k hk hkd
    simp [swap, toggle, show k ≠ d+1 by omega]
    grind
  have hh := addr_toggle b l (toggle i s) hi h (by simp [toggle, hc, Nat.ne_of_gt hi])
  rw [toggle_twice] at hh
  have hz : b <<< (i-1) ≤ b <<< d := by
    simp only [Nat.shiftLeft_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [addr, addr.eq_2 b l s d, q, swap_high, hc, hd]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  omega

theorem upper_bound (b : Nat) (hi : 0 < i) (h : i ≤ d) :
    (selector b d i <<< (b <<< (i-1))) < 2^(b <<< d) := by
  let u := b <<< (i-1)
  have hu : b <<< i = u+u := by
    have k := double b (i-1)
    rw [Nat.sub_add_cancel hi] at k
    exact k
  have hz : (low u <<< u) < 2^(b <<< i) := by
    rw [hu, Nat.shiftLeft_eq (low u), Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (low_bound _) (Nat.two_pow_pos _)
  have z := tile_bound hz (d-i)
  rw [show i+(d-i)=d by omega] at z
  unfold selector
  rwa [selector_tile b d i hi, tile_shift]

theorem top_read (hl : l < b) (hi : 0 < i) (h : i ≤ d) (s : Row) (x : Nat) :
    (top b d i x).testBit (addr b l d s) = x.testBit (addr b l d (swap d i s)) := by
  by_cases e : i = d
  · subst i; simp [top]
  cases d with
  | zero => omega
  | succ d =>
    have h' : i ≤ d := by omega
    let m := selector b d i
    let u := b <<< (i-1)
    let v := b <<< d
    have uv : u ≤ v := by
      simp only [u, v, Nat.shiftLeft_eq]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have hm' : (m <<< u) < 2^v := upper_bound b hi h'
    have lt : addr b l d s < v := addr_lt hl _ _
    have left : (m <<< u).testBit (addr b l (d+1) s) = (s i && !(s (d+1))) := by
      rw [addr]
      cases s (d+1) with
      | false => simpa using mask_high hl hi h' s
      | true =>
        apply Eq.trans (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm'
          (Nat.pow_le_pow_right (by decide) (by simp [v]))))
        simp
    have right : ((m <<< u) <<< (v-u)).testBit (addr b l (d+1) s) = (!s i && s (d+1)) := by
      rw [shift_twice, Nat.add_sub_of_le uv, addr, Nat.testBit_shiftLeft]
      cases s (d+1) with
      | false => simp [Nat.not_le.mpr lt]
      | true => simp [v, m, mask_read hl hi h']
    simp only [top, beq_iff_eq, ite_eq_right e, Nat.add_sub_cancel]
    change (exchange x (v-u,m <<< u)).testBit _ = _
    rw [exchange_read x (m <<< u) (v-u) (addr b l (d+1) s) (by rw [left, right]; cases s i <;> cases s (d+1) <;> rfl), left, right]
    cases hc : s i <;> cases hd : s (d+1) <;> simp
    · have q : swap (d+1) i s = s := by funext j; simp [swap]; grind
      rw [q]
    · have z := swap_addr b l h' hi (swap (d+1) i s) (by simp [hc]) (by simp [swap, e, hd])
      rw [swap_twice] at z
      change x.testBit (addr b l (d+1) s - ((b <<< d) - (b <<< (i-1)))) = _
      rw [z, Nat.add_sub_cancel_left]
    · rw [swap_addr b l h' hi s hd hc]
    · have q : swap (d+1) i s = s := by funext j; simp [swap]; grind
      rw [q]

end DFlat
