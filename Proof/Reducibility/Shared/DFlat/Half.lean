import DFlat.Permute

open Probe
namespace DFlat

variable {b l i j d : Nat}

/-- A feasible table at a single lane. -/
def reads (b l d x : Nat) (s : Row) : Prop := x.testBit (addr b l d s) = true

/-- The two choices for one chord. -/
def allow (i j : Nat) (X : Row → Prop) (s : Row) : Prop :=
  X s ∨ X (toggle j (toggle i s))

/-- Relabel row s with i moved to the top. If i was set, flip both ends
to choose the representative with i cleared. The old top is ignored below d. -/
def project (d i j : Nat) (s : Row) : Row :=
  let t := swap d i s
  if s i then toggle j t else t

theorem project_toggle (hi : i ≤ d) {k : Nat} (hk : k < i) (s : Row) :
    project d i j (toggle k s) = toggle k (project d i j s) := by
  have q : toggle k s i = s i := by simp [toggle, show i ≠ k by omega]
  simp only [project, swap_toggle hi hk, q]
  cases s i <;> simp [toggle_comm j k]

def halve (b d i j x : Nat) :=
  let h := b <<< d
  let z := top b (d+1) i x
  (z &&& low h) ||| flip b d j (z >>> h)

def liftTable (b d i j y : Nat) :=
  let h := b <<< d
  top b (d+1) i ((y &&& low h) ||| (flip b d j y <<< h))

theorem liftTable_read (hl : l < b) (hj : j < i) (hi : i ≤ d+1)
    (s : Row) (y : Nat) :
    reads b l (d+1) (liftTable b d i j y) s ↔ reads b l d y (project (d+1) i j s) := by
  have lt := addr_lt hl d (swap (d+1) i s)
  unfold reads liftTable project
  rw [top_read hl (by omega) hi, addr, swap_high, Nat.testBit_or, Nat.testBit_and,
    bit_low, Nat.testBit_shiftLeft]
  cases s i with
  | false => simp [lt, Nat.not_le.mpr lt]
  | true => simp [flip_read hl (show j ≤ d by omega)] <;> omega

theorem read_top_half (hl : l < b) (hi : i ≤ d+1) (hip : 0 < i)
    (s : Row) (x : Nat) :
    x.testBit (addr b l (d+1) s) =
      (top b (d+1) i x).testBit (addr b l d (swap (d+1) i s) +
        if s i then b <<< d else 0) := by
  have h := top_read hl hip hi (swap (d+1) i s) x
  rw [swap_twice, addr, swap_high] at h
  exact h.symm

/-- Exact one-chord reduction. The statement quantifies over arbitrary
lane counts, indices, rows and input tables, including empty or full sets. -/
theorem halve_read (hl : l < b) (hj : j < i) (hi : i ≤ d+1)
    (s : Row) (x : Nat) :
    reads b l d (halve b d i j x) (project (d+1) i j s) ↔
      allow i j (reads b l (d+1) x) s := by
  have hip : 0 < i := by omega
  have hd : j < d+1 := by omega
  have q : toggle j (toggle i s) i = !(s i) := by
    simp [toggle, show i ≠ j by omega, Nat.ne_of_gt hip]
  have q' : addr b l d (swap (d+1) i (toggle j (toggle i s))) =
      addr b l d (toggle j (swap (d+1) i s)) := by
    rw [swap_toggle hi hj, swap_pivot hip hi, toggle_comm j, addr_low_toggle _ _ _ (by omega)]
  have lt := addr_lt hl d (project (d+1) i j s)
  unfold allow reads halve
  rw [Nat.testBit_or, Nat.testBit_and, bit_low, show decide (addr b l d (project (d+1) i j s) < b <<< d) = true by simp [lt],
    flip_read hl (show j ≤ d by omega), Nat.testBit_shiftRight,
    read_top_half hl hi hip s x, read_top_half hl hi hip (toggle j (toggle i s)) x,
    q, q']
  unfold project
  cases s i <;> simp [Nat.add_comm (b <<< d), or_comm]

theorem lift_halve (hl : l < b) (hj : j < i) (hi : i ≤ d+1)
    (s : Row) (x : Nat) :
    reads b l (d+1) (liftTable b d i j (halve b d i j x)) s ↔
      allow i j (reads b l (d+1) x) s :=
  (liftTable_read hl hj hi s _).trans (halve_read hl hj hi s x)

end DFlat
