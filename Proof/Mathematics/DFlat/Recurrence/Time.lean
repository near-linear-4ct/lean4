import DFlat.Recurrence.CutBudget

/-! Cost accounting for §13.3 and the recurrence for Theorem 1.1.
The assumptions are bounds on one frame and its list of direct subproblems.
The list may have many entries. Costs of the children are added separately. -/

namespace DFlat.Recurrence

def quadratic (n c : Nat) (ps : List Piece) :=
  total (fun p => if big n c p then 0 else p.size * p.size) ps

theorem small_size {K n c : Nat} (many : n ≤ K*c) (pos : 0 < c)
    {p : Piece} (h : big n c p = false) : p.size ≤ 100 * (K+7) := by
  simp [big] at h
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc,Nat.add_mul]
  exact Nat.le_trans h (Nat.mul_le_mul_left 100 (Nat.add_le_add_right many _))

private theorem quadratic_le {K n c : Nat} (many : n ≤ K*c) (pos : 0 < c)
    (ps : List Piece) :
    quadratic n c ps ≤ 100 * (K+7) * total Piece.size ps := by
  induction ps with
  | nil => simp [quadratic,total]
  | cons p ps ih =>
    change (if big n c p then 0 else p.size*p.size) + quadratic n c ps ≤
      100 * (K+7) * (p.size + total Piece.size ps)
    rw [Nat.mul_add]
    apply Nat.add_le_add _ ih
    cases e : big n c p
    · exact Nat.mul_le_mul_right p.size (small_size many pos e)
    · exact Nat.zero_le _

/-- A quadratic routine run on all small pieces has linear total cost.
The constant depends only on the lower bound on the density of cycles. -/
theorem small_total {K : Nat} {ps : List Piece} (h : Forest [.root] ps)
    (pos : 0 < cycles ps) (many : total Piece.own ps ≤ K * cycles ps) :
    let n := total Piece.own ps
    quadratic n (cycles ps) ps ≤ (100 * (K+7) * 8) * n := by
  intro n
  have all := (budget h pos).1
  have few := owned ps
  rw [Nat.mul_assoc (100 * _)]
  exact Nat.le_trans (quadratic_le many pos ps)
    (Nat.mul_le_mul_left _ (by unfold n; omega))

/-- The terminal case includes small inputs and direct solutions.
In the configuration branch c disjoint nonempty interiors are removed.
A zero-size residual can be handled directly, with no call. -/
inductive Branch (K : Nat) : Nat → List Nat → Prop where
  | terminal (n) : Branch K n []
  | configs {n c m} (many : n ≤ K*c) (nonempty : 0 < m) (deleted : m+c ≤ n) :
      Branch K n [m]
  | cut {ps} (tree : Forest [.root] ps) (pos : 0 < cycles ps)
      (many : total Piece.own ps ≤ K * cycles ps) :
      Branch K (total Piece.own ps) (large (total Piece.own ps) (cycles ps) ps)

variable {K A n : Nat} {cs : List Nat}

theorem Branch.shrink (h : Branch K n cs) (hk : 0 < K) :
    2*K * cs.sum + n ≤ 2*K * n := by
  cases h with
  | terminal n =>
    rw [List.sum_nil,Nat.mul_zero,Nat.zero_add]
    exact Nat.le_mul_of_pos_left n (by omega)
  | configs many _ deleted =>
    rw [List.sum_singleton]
    have h := Nat.mul_le_mul_left (2*K) deleted
    rw [Nat.mul_add,Nat.mul_assoc 2 K] at h
    rw [Nat.mul_assoc 2 K]
    rw [Nat.mul_assoc 2 K] at h
    omega
  | cut tree pos many =>
    have h := Nat.mul_le_mul_left K (budget tree pos).2.2.2
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc K 2 (total _ _),Nat.mul_comm K 2] at h
    exact Nat.le_trans (Nat.add_le_add_left many _) h

theorem Branch.child (h : Branch K n cs) (hk : 0 < K) (hn : 0 < n)
    {m : Nat} (hm : m ∈ cs) : 0 < m ∧ m < n := by
  have pos : 0 < m := by
    cases h with
    | terminal => simp at hm
    | configs _ pos _ => simpa [List.mem_singleton.mp hm] using pos
    | cut tree pos many =>
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
      have h := (List.mem_filter.mp hp).2
      simp [big] at h
      apply Classical.byContradiction; intro he
      rw [show p.size = 0 by omega,Nat.zero_mul] at h
      omega
  have le : m ≤ cs.sum := by
    clear h
    induction cs with
    | nil => simp at hm
    | cons a as ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hm with rfl|h
      · omega
      · have := ih h; omega
  have small : cs.sum < n := by
    apply Classical.byContradiction; intro h'
    have e := h.shrink hk
    have t := Nat.mul_le_mul_left (2*K) (show n ≤ cs.sum by omega)
    omega
  exact ⟨pos,Nat.lt_of_le_of_lt le small⟩

def frame (A n : Nat) := A * n * (n.log2 + 1)

theorem log_mono {m n : Nat} (pos : 0 < m) (le : m ≤ n) : m.log2 ≤ n.log2 :=
  (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) le)

private theorem charge_sum {T : Nat → Nat} (cs : List Nat)
    (bound : ∀ m ∈ cs, T m ≤ A*m*(n.log2+1)) :
    (cs.map T).sum ≤ A*cs.sum*(n.log2+1) := by
  induction cs with
  | nil => simp
  | cons m ms ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add A m,Nat.add_mul]
    exact Nat.add_le_add (bound _ (by simp)) (ih (by grind))

/-- Explicit O(n log n) bound for positive input sizes. No monotonicity
or convexity assumption on the actual running time T is necessary. -/
theorem time_bound (T : Nat → Nat) (hk : 0 < K)
    (step : ∀ n, 0 < n → ∃ cs, Branch K n cs ∧ T n ≤ frame A n + (cs.map T).sum)
    (n : Nat) (hn : 0 < n) : T n ≤ frame (A*(2*K)) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨cs,b,cost⟩ := step n hn
    have sub : (cs.map T).sum ≤ (A*(2*K))*cs.sum*(n.log2+1) := by
      apply charge_sum
      intro m hm
      obtain ⟨pos,lt⟩ := b.child hk hn hm
      exact Nat.le_trans (ih m lt pos)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (log_mono pos (Nat.le_of_lt lt)) _))
    apply Nat.le_trans cost
    apply Nat.le_trans (Nat.add_le_add_left sub _)
    unfold frame
    rw [← Nat.add_mul,Nat.add_comm,Nat.mul_assoc A (2*K),← Nat.mul_add,
        Nat.mul_assoc A (2*K)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A (b.shrink hk))

end DFlat.Recurrence
