import DFlat.Plane.CellTime

/-! Pay for the two local sweeps in physical order, including bounded
small-piece solves. -/

namespace DFlat.Plane.Rotation.Laminar
open Recurrence Recurrence.Tree

variable {n e K A B : Nat} {L : List (List (Dart e))}
  {D : Domains n L} {cs order : List (Part n L)} {size cost fee : Part n L → Nat}

private theorem pointwise_sum {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y m => h y (List.mem_cons_of_mem _ m))

private theorem mixed_sum {α : Type} (xs : List α) (f g : α → Nat) (a b : Nat) :
    (xs.map (fun x => a*f x+b*g x)).sum = a*(xs.map f).sum + b*(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
    omega

private theorem one_per_cell {α : Type} (xs : List α) (f : α → Nat) :
    (xs.map (fun x => f x+1)).sum = (xs.map f).sum+xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
    omega

def smallSquare (N rings : Nat) (m : Nat) : Nat :=
  if cellBig N rings m then 0 else m*m

theorem CellTime.small_squares (h : CellTime D K cs order size cost) (rings : L.length ≤ n+1) :
    (order.map (fun c => smallSquare (n+1) L.length (size c))).sum ≤
      (800*(K+7))*(n+1) := by
  have point (c : Part n L) (mem : c ∈ order) :
      smallSquare (n+1) L.length (size c) ≤ (100*(K+7))*size c := by
    unfold smallSquare
    cases big : cellBig (n+1) L.length (size c)
    · exact Nat.mul_le_mul_right _ (h.small_size c mem big)
    · exact Nat.zero_le _
  have sum := pointwise_sum order _ _ point
  have mul := mixed_sum order size (fun _ => 0) (100*(K+7)) 0
  simp only [Nat.zero_mul,Nat.add_zero] at mul
  rw [mul] at sum
  have total : (order.map size).sum ≤ 8*(n+1) := Nat.le_trans h.size_sum (by omega)
  calc
    _ ≤ 100*(K+7)*(order.map size).sum := sum
    _ ≤ 100*(K+7)*(8*(n+1)) := Nat.mul_le_mul_left _ total
    _ = (800*(K+7))*(n+1) := by
      rw [← Nat.mul_assoc, Nat.mul_right_comm 100 (K+7) 8, show 100*8=800 from rfl]

theorem CellTime.local_bound (h : CellTime D K cs order size cost) (rings : L.length ≤ n+1)
    (len : order.length ≤ L.length+1)
    (bound : ∀ c ∈ order, fee c ≤ A*(ceiling D.rim c+1)*((n+1).log2+1) +
      B*smallSquare (n+1) L.length (size c)) :
    (order.map fee).sum ≤ frame (10*A+B*(800*(K+7))) (n+1) := by
  let log := (n+1).log2+1
  have line (c : Part n L) (mem : c ∈ order) :
      fee c ≤ (A*log)*(ceiling D.rim c+1) + B*smallSquare (n+1) L.length (size c) := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bound c mem
  have fees := pointwise_sum order _ _ line
  rw [mixed_sum,one_per_cell] at fees
  have base : (order.map (ceiling D.rim)).sum+order.length ≤ 10*(n+1) := by
    have := h.ceiling_sum
    omega
  have ordinary := Nat.mul_le_mul_left (A*log) base
  have small := Nat.mul_le_mul_left B (h.small_squares rings)
  have grow := Nat.le_mul_of_pos_right (B*(800*(K+7))*(n+1)) (show 0 < log by unfold log; omega)
  calc
    _ ≤ (A*log)*(10*(n+1)) + B*((800*(K+7))*(n+1)) :=
      Nat.le_trans fees (Nat.add_le_add ordinary small)
    _ = (10*A*(n+1))*log + (B*(800*(K+7))*(n+1)) := by ac_rfl
    _ ≤ (10*A*(n+1))*log + (B*(800*(K+7))*(n+1))*log := Nat.add_le_add_left grow _
    _ = _ := by unfold frame log; rw [Nat.add_mul,Nat.add_mul]

theorem CellTime.recursive_perm (h : CellTime D K cs order size cost) :
    (recursive (n+1) L.length size order).Perm (recursive (n+1) L.length size cs) := by
  simpa only [cellCalls_sizes] using h.calls_perm.map Prod.fst

end DFlat.Plane.Rotation.Laminar
