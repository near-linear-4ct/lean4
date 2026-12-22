/-! A row specifies the binary choices at the non-fixed boundary differences.
Axis zero is implicit, since a valid boundary has XOR zero.  A lane selects a
particular set of positions and a particular configuration in the batch. -/
namespace DFlat

abbrev Row := Nat → Bool

/-- Flip a single explicit axis. Axis zero has no stored bit. -/
def toggle (i : Nat) (s : Row) : Row :=
  fun k => if k = i ∧ i ≠ 0 then !(s k) else s k

@[simp] theorem toggle_zero (s : Row) : toggle 0 s = s := by
  funext k; simp [toggle]

@[simp] theorem toggle_twice (i : Nat) (s : Row) : toggle i (toggle i s) = s := by
  funext k; simp [toggle]; split <;> simp

theorem toggle_comm (i j : Nat) (s : Row) :
    toggle i (toggle j s) = toggle j (toggle i s) := by
  funext k; simp [toggle]; split <;> split <;> simp

def swap (d i : Nat) (s : Row) : Row :=
  fun k => if k = d then s i else if k = i then s d else s k

@[simp] theorem swap_self (d : Nat) (s : Row) : swap d d s = s := by
  funext k; simp [swap]; split <;> grind

@[simp] theorem swap_twice (d i : Nat) (s : Row) : swap d i (swap d i s) = s := by
  funext k; simp [swap]; grind

@[simp] theorem swap_high (d i : Nat) (s : Row) : swap d i s d = s i := by simp [swap]

theorem swap_toggle {d i j : Nat} (h : i ≤ d) (hj : j < i) (s : Row) :
    swap d i (toggle j s) = toggle j (swap d i s) := by
  funext k; simp [swap, toggle]; grind

theorem swap_pivot {d i : Nat} (hi : 0 < i) (h : i ≤ d) (s : Row) :
    swap d i (toggle i s) = toggle d (swap d i s) := by
  funext k; simp [swap, toggle]; grind

/-- Position of lane l in row s. The top axis d separates the two halves. -/
def addr (b l : Nat) : Nat → Row → Nat
  | 0, _ => l
  | d+1, s => addr b l d s + if s (d+1) then b <<< d else 0

theorem double (b d : Nat) : b <<< (d+1) = (b <<< d) + (b <<< d) := by
  simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_add, Nat.mul_two]

theorem addr_lt {b l : Nat} (hl : l < b) (d : Nat) (s : Row) :
    addr b l d s < b <<< d := by
  induction d with
  | zero => simpa [addr]
  | succ d ih => rw [addr, double]; split <;> omega

theorem addr_congr {s t : Row} {d : Nat} (b l : Nat)
    (h : ∀ k, 0 < k → k ≤ d → s k = t k) :
    addr b l d s = addr b l d t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [addr, addr, h (d+1) (by omega) (by omega), ih (fun k a c => h k a (by omega))]

theorem addr_low_toggle {i d : Nat} (b l : Nat) (s : Row) (h : d < i) :
    addr b l d (toggle i s) = addr b l d s :=
  addr_congr b l (by intro k hk hd; simp [toggle, show k ≠ i by omega])

theorem addr_toggle {i d : Nat} (b l : Nat) (s : Row) (hi : 0 < i) (hid : i ≤ d)
    (hs : s i = false) :
    addr b l d (toggle i s) = addr b l d s + (b <<< (i-1)) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases e : i = d+1
    · subst i
      rw [addr, addr, addr_low_toggle b l s (by omega)]
      simp [toggle, hs]
    · rw [addr, addr, ih (by omega)]
      simp [toggle, show d+1 ≠ i by omega, Nat.add_right_comm]

end DFlat
