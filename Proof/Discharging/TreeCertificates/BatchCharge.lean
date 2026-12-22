import BitPlanes

namespace DFlat.Cartwheel.Tree.Packet

/-- Masks for the five thresholds of the capped incoming charge. -/
structure Thresholds where
  one : Nat
  two : Nat
  three : Nat
  four : Nat
  five : Nat

def Thresholds.get (t : Thresholds) (full : Nat) : Nat → Nat
  | 0 => full
  | 1 => t.one
  | 2 => t.two
  | 3 => t.three
  | 4 => t.four
  | 5 => t.five
  | _ => 0

def Thresholds.insert (t : Thresholds) (full present weight : Nat) : Thresholds :=
  ⟨t.one ||| (present &&& t.get full (1-weight)),
   t.two ||| (present &&& t.get full (2-weight)),
   t.three ||| (present &&& t.get full (3-weight)),
   t.four ||| (present &&& t.get full (4-weight)),
   t.five ||| (present &&& t.get full (5-weight))⟩

private theorem insert_eq (t : Thresholds) (full present weight k : Nat) (hk : k < 5) :
    (t.insert full present weight).get full (k+1) =
      t.get full (k+1) ||| (present &&& t.get full (k+1-weight)) := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | omega

def thresholds (full : Nat) (present : Nat → Nat) (r : Row) : Thresholds :=
  r.foldr (fun (mask,weight) t => t.insert full (present mask) weight) ⟨0,0,0,0,0⟩

private theorem thresholds_lane (full lane s : Nat) (present : Nat → Nat) (r : Row) (k : Nat)
    (hk : k ≤ 5) (hf : full.testBit lane = true)
    (h : ∀ mask, (present mask).testBit lane = (mask &&& s == 0)) :
    ((thresholds full present r).get full k).testBit lane = decide (k ≤ sum s r) := by
  induction r generalizing k with
  | nil =>
    have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [thresholds, Thresholds.get, sum, hf]
  | cons x r ih =>
    cases k with
    | zero => simp [Thresholds.get,hf]
    | succ k =>
      change (((thresholds full present r).insert full (present x.1) x.2).get full (k+1)).testBit lane = _
      rw [insert_eq _ _ _ _ _ (by omega), Nat.testBit_or, Nat.testBit_and, h, 
        ih (k+1) hk, ih (k+1-x.2) (by omega)]
      by_cases e : x.1 &&& s == 0 <;> apply Bool.eq_iff_iff.mpr <;>
        simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq, sum, e, ite_true] <;> simp <;> omega

-- Capped charges are at most five, so they fit in three binary planes.
def Thresholds.planes (t : Thresholds) : List Nat :=
  [t.one ^^^ t.two ^^^ t.three ^^^ t.four ^^^ t.five, t.two ^^^ t.four, t.four]

theorem incoming_lane (full lane s : Nat) (present : Nat → Nat) (r : Row)
    (hf : full.testBit lane = true)
    (h : ∀ mask, (present mask).testBit lane = (mask &&& s == 0)) :
    atLane lane (thresholds full present r).planes = min 5 (sum s r) := by
  have p1 := thresholds_lane full lane s present r 1 (by decide) hf h
  have p2 := thresholds_lane full lane s present r 2 (by decide) hf h
  have p3 := thresholds_lane full lane s present r 3 (by decide) hf h
  have p4 := thresholds_lane full lane s present r 4 (by decide) hf h
  have p5 := thresholds_lane full lane s present r 5 (by decide) hf h
  simp only [Thresholds.get] at p1 p2 p3 p4 p5
  simp only [Thresholds.planes,atLane,Nat.testBit_xor,p1,p2,p3,p4,p5]
  by_cases ex : 5 ≤ sum s r
  · have h1 : 1 ≤ sum s r := by omega
    have h2 : 2 ≤ sum s r := by omega
    have h3 : 3 ≤ sum s r := by omega
    have h4 : 4 ≤ sum s r := by omega
    simp [ex,h1,h2,h3,h4,Nat.min_eq_left]
  · have cases : sum s r = 0 ∨ sum s r = 1 ∨ sum s r = 2 ∨ sum s r = 3 ∨ sum s r = 4 := by omega
    rcases cases with p|p|p|p|p <;> simp [p]

def weightPlanes (present weight : Nat) : List Nat :=
  if weight = 0 then [] else (if weight % 2 = 0 then 0 else present) :: weightPlanes present (weight / 2)
termination_by weight

private theorem weight_lane (lane present weight : Nat) :
    atLane lane (weightPlanes present weight) = if present.testBit lane then weight else 0 := by
  rw [weightPlanes.eq_def]
  by_cases e : weight = 0
  · simp [e,atLane]
  · simp only [e, ↓reduceIte, atLane, weight_lane lane present (weight/2)]
    by_cases odd : weight % 2 = 0 <;> cases h : present.testBit lane <;> simp [odd,h] <;> omega
termination_by weight

def outgoing (present : Nat → Nat) (r : Row) : List Nat :=
  r.foldr (fun (mask,weight) acc => add (weightPlanes (present mask) weight) acc) []

theorem outgoing_lane (lane s : Nat) (present : Nat → Nat) (r : Row)
    (h : ∀ mask, (present mask).testBit lane = (mask &&& s == mask)) :
    atLane lane (outgoing present r) = paid s r := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    simp [outgoing, atLane_add, weight_lane, h, paid, ← ih]

def totals (full : Nat) (live payable : Nat → Nat) (rs : Ledger) : List Nat × List Nat :=
  rs.foldr (fun (pos,neg) (i,o) =>
    (add (thresholds full live pos).planes i, add (outgoing payable neg) o)) ([],[])

theorem totals_lane (full lane s : Nat) (live payable : Nat → Nat) (rs : Ledger)
    (hf : full.testBit lane = true)
    (hl : ∀ mask, (live mask).testBit lane = (mask &&& s == 0))
    (hp : ∀ mask, (payable mask).testBit lane = (mask &&& s == mask)) :
    (atLane lane (totals full live payable rs).1 : Int) -
    (atLane lane (totals full live payable rs).2 : Int) = net s rs := by
  induction rs with
  | nil => rfl
  | cons x rs ih =>
    rcases x with ⟨pos,neg⟩
    change (atLane lane (add (thresholds full live pos).planes (totals full live payable rs).1) : Int) -
      (atLane lane (add (outgoing payable neg) (totals full live payable rs).2) : Int) = net s ((pos,neg)::rs)
    rw [atLane_add,atLane_add,incoming_lane full lane s live pos hf hl,outgoing_lane lane s payable neg hp]
    simp only [net, Int.natCast_add]
    omega

def limit (full : Nat) (goal : Int) (scores : List Nat × List Nat) :=
  match goal with
  | .ofNat n => less full 0 scores.1 (add scores.2 (weightPlanes full n))
  | .negSucc n => less full 0 (add scores.1 (weightPlanes full (n+1))) scores.2

theorem limit_lane (full lane : Nat) (goal : Int) (scores : List Nat × List Nat)
    (hf : full.testBit lane = true) :
    (limit full goal scores).testBit lane =
      decide ((atLane lane scores.1 : Int) - (atLane lane scores.2 : Int) < goal) := by
  cases goal <;> simp only [limit,atLane_less _ _ _ _ hf,atLane_add,weight_lane,hf,↓reduceIte] <;>
    apply Bool.eq_iff_iff.mpr <;> simp only [decide_eq_true_eq,Int.ofNat_eq_natCast] <;> omega

end DFlat.Cartwheel.Tree.Packet
