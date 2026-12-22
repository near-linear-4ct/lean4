import DFlat.Cartwheel.TenTree

/-!
A negative term is deducted only after every one of its hypotheses
has been proved. The bit at 20*i + 2*k records value i ≤ k. The next
bit records k < value i. A branch also sets the weaker inequalities.
-/
namespace DFlat.Cartwheel.Tree
open Flow
variable {s : Nat} {f : Nat → Nat}

def below (i k : Nat) := union ((List.range 10).map fun j =>
  if k ≤ j then 2^(20*i+2*j) else 0)

def above (i k : Nat) := union ((List.range 10).map fun j =>
  if j ≤ k then 2^(20*i+2*j+1) else 0)

private theorem extend {x : Nat} (a : obey f s) (b : obey f x) : obey f (s ||| x) := by
  intro i hi
  rw [Nat.testBit_or] at hi
  exact (Bool.or_eq_true_iff.mp hi).elim (a _) (b _)

private theorem all_bits {xs : List Nat} (valid : ∀ x ∈ xs, obey f x) :
    obey f (union xs) := by
  induction xs with
  | nil => simp [obey,union]
  | cons x xs ih =>
    exact extend (valid x (.head _)) (ih (fun y m => valid y (.tail _ m)))

theorem below_sound (a : obey f s) {i k : Nat} (h : f i ≤ k) :
    obey f (s ||| below i k) := by
  refine extend a (all_bits ?_)
  intro x hx p hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  have lt := List.mem_range.mp hj
  split at hp
  · simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hp
    subst p
    exact (yes lt).mpr (by omega : f i ≤ j)
  simp at hp

theorem above_sound (a : obey f s) {i k : Nat} (h : k < f i) :
    obey f (s ||| above i k) := by
  refine extend a (all_bits ?_)
  intro x hx p hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  have lt := List.mem_range.mp hj
  split at hp
  · simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hp
    subst p
    exact (no lt).mpr (by omega : j < f i)
  simp at hp

def demand (r : Requirement) :=
  (if r.lo ≤ 5 then 0 else 2^(20*r.label+2*min (r.lo-1) 9+1)) |||
  (if 9 ≤ r.hi then 0 else 2^(20*r.label+2*r.hi))

theorem demand_met (lo : ∀ i, 5 ≤ f i) (hi : ∀ i, f i ≤ 9)
    {r : Requirement} (p : obey f (demand r)) : accepts f r := by
  unfold demand at p
  constructor
  · by_cases e : r.lo ≤ 5
    · exact Nat.le_trans e (lo _)
    have k : min (r.lo-1) 9 < f r.label :=
      (no (by omega : min (r.lo-1) 9 < 10)).mp (p _ (by
        rw [Nat.testBit_or,ite_eq_right e,Nat.testBit_two_pow]
        simp))
    have := hi r.label
    omega
  · by_cases e : 9 ≤ r.hi
    · exact Nat.le_trans (hi _) e
    exact (yes (by omega : r.hi < 10)).mp (p _ (by
      rw [Nat.testBit_or,ite_eq_right e,Nat.testBit_two_pow];simp))

private theorem part {m : List Nat} {x : Nat} (mem : x ∈ m) (all : obey f (union m)) :
    obey f x := by
  induction m with
  | nil => contradiction
  | cons a m ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · intro i hi
      apply all
      simp [union,Nat.testBit_or,hi]
    · refine ih h ?_
      intro i hi
      apply all
      exact (Nat.testBit_or _ _ _).trans (Bool.or_eq_true_iff.mpr (.inr hi))

def demands (c : Charge) := union (c.req.map demand)
def payment (cs : List Charge) : Row := cs.map fun c => (demands c,c.weight)
def paid (s : Nat) : Row → Nat
  | [] => 0
  | x::xs => (if x.1 &&& s == x.1 then x.2 else 0) + paid s xs

theorem paid_le (lo : ∀ i, 5 ≤ f i) (hi : ∀ i, f i ≤ 9) (ok : obey f s)
    (cs : List Charge) : paid s (payment cs) ≤ score f cs := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [payment,List.map_cons,paid,score]
    apply Nat.add_le_add _ ih
    split
    · next h =>
      have valid : obey f (demands x) := by
        intro i hi
        have eq := congrArg (fun z : Nat => z.testBit i) (beq_iff_eq.mp h)
        simp only [Nat.testBit_and,hi,Bool.true_and] at eq
        exact ok i eq
      have sat : ∀ p ∈ x.req, accepts f p := fun p hp =>
        demand_met lo hi (part (List.mem_map_of_mem hp) valid)
      rw [ite_eq_left sat]
      exact Nat.le_refl _
    · exact Nat.zero_le _

abbrev Ledger := List (Row × Row)

def net (s : Nat) : Ledger → Int
  | [] => 0
  | x::xs => ((min 5 (sum s x.1) : Nat) : Int) - (paid s x.2 : Int) + net s xs

theorem net_le {α : Type} {xs : List α} (plus minus : α → Int)
    (ip op : α → List Charge) (lo : ∀ i, 5 ≤ f i) (hi : ∀ i, f i ≤ 9) (ok : obey f s)
    (u : ∀ i ∈ xs, plus i ≤ (score f (ip i) : Int)) (cap : ∀ i ∈ xs, plus i ≤ 5)
    (l : ∀ i ∈ xs, (score f (op i) : Int) ≤ minus i) :
    (xs.map plus).sum - (xs.map minus).sum ≤
      net s (xs.map fun i => (compileRow (ip i),payment (op i))) := by
  induction xs with
  | nil => simp [net]
  | cons x xs ih =>
    specialize ih (fun i h => u i (.tail _ h)) (fun i h => cap i (.tail _ h))
      (fun i h => l i (.tail _ h))
    have a := Int.le_trans (u x (.head _)) (Int.ofNat_le.mpr (upper ok _))
    have b := Int.le_trans (Int.ofNat_le.mpr (paid_le lo hi ok _)) (l x (.head _))
    have c := cap x (.head _)
    simp only [List.map_cons,List.sum_cons,net]
    omega

end DFlat.Cartwheel.Tree
