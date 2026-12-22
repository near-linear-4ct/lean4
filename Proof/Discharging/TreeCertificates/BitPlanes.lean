import DFlat.Cartwheel.TenPay

namespace DFlat.Cartwheel.Tree.Packet

/-- Read a binary number down one lane. Each plane carries one bit of every lane. -/
def atLane (lane : Nat) : List Nat → Nat
  | [] => 0
  | p::ps => (if p.testBit lane then 1 else 0) + 2 * atLane lane ps

/-- Ripple-carry addition on independent lanes. -/
def addCarry (carry : Nat) : List Nat → List Nat → List Nat
  | [], [] => [carry]
  | p::ps, [] => (p ^^^ carry) :: addCarry (p &&& carry) ps []
  | [], q::qs => (q ^^^ carry) :: addCarry (q &&& carry) [] qs
  | p::ps, q::qs =>
      let both := p ^^^ q
      (both ^^^ carry) :: addCarry ((p &&& q) ||| (both &&& carry)) ps qs
termination_by ps qs => ps.length + qs.length

def add (ps qs : List Nat) := addCarry 0 ps qs

private theorem atLane_addCarry (lane carry : Nat) (ps qs : List Nat) :
    atLane lane (addCarry carry ps qs) = atLane lane ps + atLane lane qs +
      (if carry.testBit lane then 1 else 0) := by
  rw [addCarry.eq_def]
  cases ps <;> cases qs
  · simp [atLane]
  · rename_i q qs
    simp only [atLane, atLane_addCarry lane (q &&& carry) [] qs,
      Nat.testBit_xor,Nat.testBit_and]
    cases q.testBit lane <;> cases carry.testBit lane <;> simp <;> omega
  · rename_i p ps
    simp only [atLane, atLane_addCarry lane (p &&& carry) ps [],
      Nat.testBit_xor,Nat.testBit_and]
    cases p.testBit lane <;> cases carry.testBit lane <;> simp <;> omega
  · rename_i p ps q qs
    simp only [atLane,atLane_addCarry lane ((p &&& q) ||| ((p ^^^ q) &&& carry)) ps qs,
      Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
    cases p.testBit lane <;> cases q.testBit lane <;> cases carry.testBit lane <;> simp <;> omega
termination_by ps.length + qs.length

theorem atLane_add (lane : Nat) (ps qs : List Nat) :
    atLane lane (add ps qs) = atLane lane ps + atLane lane qs := by
  simp [add,atLane_addCarry]

/-- Extend a comparison from less significant planes to the current plane. -/
def compareBit (width p q prev : Nat) :=
  ((p &&& q) ^^^ q) ||| ((width ^^^ p ^^^ q) &&& prev)

private theorem compareBit_lane (width p q prev lane : Nat) (w : width.testBit lane = true) :
    (compareBit width p q prev).testBit lane =
      ((!p.testBit lane && q.testBit lane) ||
      ((p.testBit lane == q.testBit lane) && prev.testBit lane)) := by
  simp only [compareBit,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,w]
  cases p.testBit lane <;> cases q.testBit lane <;> rfl

/-- Compare all lanes in a group in parallel. Lanes outside the group
are masked off by the caller's width. -/
def less (width prev : Nat) : List Nat → List Nat → Nat
  | [], [] => prev
  | p::ps, [] => less width (compareBit width p 0 prev) ps []
  | [], q::qs => less width (compareBit width 0 q prev) [] qs
  | p::ps, q::qs => less width (compareBit width p q prev) ps qs
termination_by ps qs => ps.length + qs.length

private theorem less_lane (width prev lane : Nat) (ps qs : List Nat)
    (w : width.testBit lane = true) :
    (less width prev ps qs).testBit lane =
      (decide (atLane lane ps < atLane lane qs) ||
        (decide (atLane lane ps = atLane lane qs) && prev.testBit lane)) := by
  rw [less.eq_def]
  cases ps <;> cases qs
  · simp [atLane]
  · rename_i q qs
    rw [less_lane width (compareBit width 0 q prev) lane [] qs w, compareBit_lane _ _ _ _ _ w]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    simp only [atLane, Nat.zero_testBit]
    by_cases hq : q.testBit lane = true <;> by_cases hr : prev.testBit lane = true <;> simp_all <;> omega
  · rename_i p ps
    rw [less_lane width (compareBit width p 0 prev) lane ps [] w, compareBit_lane _ _ _ _ _ w]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    simp only [atLane, Nat.zero_testBit]
    by_cases hp : p.testBit lane = true <;> by_cases hr : prev.testBit lane = true <;> simp_all <;> omega
  · rename_i p ps q qs
    rw [less_lane width (compareBit width p q prev) lane ps qs w, compareBit_lane _ _ _ _ _ w]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    simp only [atLane]
    by_cases hp : p.testBit lane = true <;> by_cases hq : q.testBit lane = true <;> by_cases hr : prev.testBit lane = true <;> simp_all <;> omega
termination_by ps.length + qs.length

theorem atLane_less (width lane : Nat) (ps qs : List Nat)
    (w : width.testBit lane = true) :
    (less width 0 ps qs).testBit lane = decide (atLane lane ps < atLane lane qs) := by
  simp [less_lane width 0 lane ps qs w]

end DFlat.Cartwheel.Tree.Packet
