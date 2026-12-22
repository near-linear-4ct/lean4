import MatrixEvents
import BatchCharge
namespace DFlat.Cartwheel.Tree.Packet
open Minor

private theorem below_trailingZeros {n j : Nat} (hn : n ≠ 0) (hj : j < n.trailingZeros) :
    n.testBit j = false := by
  induction n using Nat.div2Induction generalizing j with
  | ind n ih =>
    rw [Nat.trailingZeros_def,ite_eq_right hn] at hj
    by_cases he : n % 2 = 0
    · rw [ite_eq_left he] at hj
      cases j with
      | zero => exact Nat.mod_two_eq_zero_iff_testBit_zero.mp he
      | succ j =>
        rw [Nat.testBit_succ]
        exact ih (by omega) (by omega) (by omega)
    · rw [ite_eq_right he] at hj
      omega

def bits (base mask : Nat) : List Nat :=
  if mask = 0 then []
  else
    let low := mask.trailingZeros
    (base+low) :: bits (base+low+1) (mask >>> (low+1))
termination_by mask
decreasing_by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹mask ≠ 0›) (Nat.one_lt_two_pow (by omega))

theorem mem_bits (base mask p : Nat) :
    p ∈ bits base mask ↔ base ≤ p ∧ mask.testBit (p-base) = true := by
  induction mask using Nat.strongRecOn generalizing base p with
  | ind mask ih =>
    rw [bits.eq_def]
    by_cases hm : mask = 0
    · simp [hm]
    · have small : mask >>> (mask.trailingZeros+1) < mask := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_self (Nat.pos_of_ne_zero hm) (Nat.one_lt_two_pow (by omega))
      simp only [hm,↓reduceIte,List.mem_cons,ih _ small]
      rcases Nat.lt_trichotomy p (base+mask.trailingZeros) with l | eq | r
      · have skip : ¬ base+mask.trailingZeros+1 ≤ p := by omega
        have d : p ≠ base+mask.trailingZeros := by omega
        simp [d,skip]
        intro h
        exact below_trailingZeros hm (by omega)
      · subst p
        simp [Nat.testBit_trailingZeros hm]
      · have hbase : base ≤ p := by omega
        have hset : base+mask.trailingZeros+1 ≤ p := by omega
        have d : p ≠ base+mask.trailingZeros := by omega
        simp only [d,hbase,hset,false_or,true_and,Nat.testBit_shiftRight]
        rw [show mask.trailingZeros+1 + (p - (base+mask.trailingZeros+1)) = p-base by omega]

def widthMask (tree : Shape) := (1 <<< tree.count) - 1

theorem widthMask_lane (tree : Shape) (lane : Nat) (h : lane < tree.count) :
    (widthMask tree).testBit lane = true := by
  simp [widthMask,Nat.one_shiftLeft,h]

def treeColumn (tree : Shape) (matrix : Nat) (seed atom : Nat) :=
  if seed.testBit atom then widthMask tree else matrixColumn matrix tree.count atom

theorem treeColumn_lane (tree : Shape) (seed atom lane : Nat) (h : lane < tree.count) :
    (treeColumn tree (tree.emitMatrix tree.count 0 0).2 seed atom).testBit lane =
      (tree.state seed lane).testBit atom := by
  have eq := tree.state_or seed 0 lane
  rw [Nat.or_zero] at eq
  rw [eq,Nat.testBit_or,treeColumn]
  by_cases b : seed.testBit atom
  · simp [b,widthMask_lane tree lane h]
  · rw [ite_eq_right b,matrixColumn_lane tree atom lane h]
    simp [b]

def canPay (width : Nat) (cols : Nat → Nat) (mask : Nat) :=
  (bits 0 mask).foldr (fun i acc => cols i &&& acc) width

def stillLive (width : Nat) (cols : Nat → Nat) (mask : Nat) :=
  width ^^^ (bits 0 mask).foldr (fun i acc => cols i ||| acc) 0

private theorem all_bits_pay (f : Nat → Nat) (xs : List Nat) (w lane : Nat)
    (hw : w.testBit lane = true) :
    ((xs.foldr (fun i acc => f i &&& acc) w).testBit lane = true) ↔
      ∀ i ∈ xs, (f i).testBit lane = true := by
  induction xs with
  | nil => simp [hw]
  | cons x xs ih => simp [Nat.testBit_and,Bool.and_eq_true,ih]

private theorem no_bits_block (f : Nat → Nat) (xs : List Nat) (lane : Nat) :
    ((xs.foldr (fun i acc => f i ||| acc) 0).testBit lane = false) ↔
      ∀ i ∈ xs, (f i).testBit lane = false := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.testBit_or,Bool.or_eq_false_iff,ih]

theorem pay_lane (w lane s mask : Nat) (cols : Nat → Nat) (hw : w.testBit lane = true)
    (h : ∀ i, (cols i).testBit lane = s.testBit i) :
    (canPay w cols mask).testBit lane = (mask &&& s == mask) := by
  apply Bool.eq_iff_iff.mpr
  rw [canPay,all_bits_pay _ _ _ _ hw,beq_iff_eq]
  simp only [mem_bits,Nat.zero_le,Nat.sub_zero,true_and,h]
  exact ⟨fun a => Nat.eq_of_testBit_eq (fun i => by
    rw [Nat.testBit_and]
    cases hi : mask.testBit i <;> simp [hi,a i]),
    fun e i hi => by
      have eq := congrArg (fun k : Nat => k.testBit i) e
      simpa [Nat.testBit_and,hi] using eq⟩

theorem live_lane (w lane s mask : Nat) (cols : Nat → Nat) (hw : w.testBit lane = true)
    (h : ∀ i, (cols i).testBit lane = s.testBit i) :
    (stillLive w cols mask).testBit lane = (mask &&& s == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [stillLive,Nat.testBit_xor,hw,Bool.true_xor, beq_iff_eq]
  rw [Bool.not_eq_true',no_bits_block]
  simp only [mem_bits,Nat.zero_le,Nat.sub_zero,true_and,h]
  exact ⟨fun a => Nat.eq_of_testBit_eq (fun i => by
    rw [Nat.testBit_and]
    cases hi : mask.testBit i <;> simp [hi,a i]),
    fun e i hi => by
      have eq := congrArg (fun k : Nat => k.testBit i) e
      simpa [Nat.testBit_and,hi] using eq⟩

end DFlat.Cartwheel.Tree.Packet
