import DFlat.Simultaneous.Trials

/-! Amplification for §3.1. We use binary logarithms and integer
counts instead of exp and real-valued rounding. The number of trials
is logarithmic in the number of configurations. -/
namespace DFlat.Simultaneous.Chance.State
open Outside Classical
noncomputable section
variable {α : Type} {k : Nat} {H : List α → Graph k} {r : α → Ring k}
  {s : State H r} {f g : State H r → Nat}

theorem trials_local (n : Nat) (h : ∀ t : State H r, t.pending.Sublist s.pending → f t ≤ g t) :
    trials n s f ≤ trials n s g := by
  induction n generalizing s with
  | zero => exact h _ (List.Sublist.refl _)
  | succ n ih =>
    have part (j) : s.weighted (fun t => trials n t f) j ≤
        s.weighted (fun t => trials n t g) j :=
      coins_mono _ _ fun p => ih (fun t m => h t (m.trans (s.sub j p)))
    exact Nat.add_le_add (Nat.add_le_add (part _) (part _)) (part _)

theorem gone {a : α} (n : Nat) (no : a ∉ s.pending) : trials n s (failure a) = 0 := by
  have b : trials n s (failure a) ≤ trials n s (fun _ => 0) := by
    apply trials_local
    intro t sub
    have mt : a ∉ t.pending := fun m => no (sub.subset m)
    simp [failure,bit,mt]
  rw [trials_const,Nat.mul_zero] at b
  exact Nat.eq_zero_of_le_zero b

private theorem first_loss {x y D C : Nat} (eq : x+y=D) (le : D ≤ C*y) (pos : 0<C) :
    C*x ≤ (C-1)*D := by
  have e : C*D = C*x + C*y := by rw [← eq,Nat.mul_add]
  have a : (C-1)*D + D = C*D := by
    rw [← Nat.succ_mul,show (C-1).succ=C by omega]
  omega

theorem block (a : α) (s : State H r) :
    scale * trials 25 s (failure a) ≤ ((scale-1) * draws k^25) * failure a s := by
  by_cases p : a ∈ s.pending
  · rw [failure,bit,ite_eq_left p,Nat.mul_one]
    exact first_loss (tapes a 25 s) (every_round a s) (Nat.pow_pos (by decide))
  · rw [gone _ p,Nat.mul_zero]
    exact Nat.zero_le _

private theorem decay {C D E x y b : Nat} (positive : 0 < C)
    (ih : (C+b)*y ≤ C*E) (step : C*x ≤ ((C-1)*D)*y) :
    (C+(b+1))*x ≤ C*(E*D) := by
  have le : (C+(b+1))*(C-1) ≤ (C+b)*C := by
    rw [← Nat.add_assoc,Nat.add_mul,Nat.one_mul]
    have e : (C+b)*(C-1) + (C+b) = (C+b)*C := by
      rw [← Nat.mul_succ,show (C-1).succ=C by omega]
    omega
  apply Nat.le_of_mul_le_mul_left _ positive
  rw [Nat.mul_left_comm C]
  apply Nat.le_trans (Nat.mul_le_mul_left _ step)
  calc
    _ = ((C+(b+1))*(C-1)) * (D*y) := by simp only [Nat.mul_assoc]
    _ ≤ ((C+b)*C)*(D*y) := Nat.mul_le_mul_right _ le
    _ = C*(((C+b)*y)*D) := by ac_rfl
    _ ≤ C*((C*E)*D) := Nat.mul_le_mul_left C (Nat.mul_le_mul_right D ih)
    _ = _ := by ac_rfl

theorem repeated (a : α) (s : State H r) (b : Nat) :
    (scale+b)*trials (25*b) s (failure a) ≤ scale * draws k^(25*b) := by
  induction b with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Nat.pow_zero,Nat.mul_one,trials]
    apply Nat.le_trans (Nat.mul_le_mul_left scale (show failure a s ≤ 1 by
      unfold failure bit; split <;> decide))
    rw [Nat.mul_one]; exact Nat.le_refl _
  | succ b ih =>
    rw [Nat.mul_succ, Nat.pow_add, trials_comp]
    apply decay (Nat.pow_pos (by decide)) ih
    rw [← trials_scale,← trials_scale]
    exact trials_mono _ (block a)

theorem half (a : α) (s : State H r) :
    2 * trials (25*scale) s (failure a) ≤ draws k^(25*scale) * failure a s := by
  by_cases p : a ∈ s.pending
  · have le := repeated a s scale
    rw [failure,bit,ite_eq_left p,Nat.mul_one]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < scale from Nat.pow_pos (by decide))
    rwa [← Nat.mul_assoc,Nat.mul_two]
  · rw [gone _ p,Nat.mul_zero]
    exact Nat.zero_le _

theorem amplification (a : α) (s : State H r) (b : Nat) :
    2^b * trials ((25*scale)*b) s (failure a) ≤ draws k^((25*scale)*b) := by
  induction b with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_zero,trials]
    unfold failure bit; split <;> decide
  | succ b ih =>
    rw [Nat.mul_succ,Nat.pow_succ,Nat.pow_add,trials_comp,Nat.mul_assoc]
    have step : 2 * trials (25*scale*b) s (fun t => trials (25*scale) t (failure a)) ≤
        draws k^(25*scale) * trials (25*scale*b) s (failure a) := by
      rw [← trials_scale,← trials_scale]
      exact trials_mono _ (half a)
    apply Nat.le_trans (Nat.mul_le_mul_left _ step)
    rw [Nat.mul_left_comm,Nat.mul_comm (draws k ^ (25*scale))]
    exact Nat.mul_le_mul_right _ ih

def failed (s : State H r) := bit (s.pending ≠ [])

theorem union (s : State H r) (b : Nat) :
    2^b * trials (25*scale*b) s failed ≤ s.pending.length * draws k^(25*scale*b) := by
  let count := fun (l : List α) (t : State H r) => (l.map fun a => failure a t).sum
  have le : trials (25*scale*b) s failed ≤ trials (25*scale*b) s (count s.pending) := by
    apply trials_local
    intro t sub
    unfold failed bit
    split
    next ne =>
      obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨l,r,eq⟩ := List.append_of_mem (sub.subset m)
      unfold count
      rw [eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      have e : failure a t = 1 := by simp [failure,bit,m]
      omega
    · exact Nat.zero_le _
  apply Nat.le_trans (Nat.mul_le_mul_left _ le)
  generalize s.pending = l
  induction l with
  | nil => simp [count,trials_const]
  | cons a l ih =>
    have e : count (a::l) = fun t => failure a t + count l t := by
      funext t; simp [count]
    rw [e,trials_add,Nat.mul_add,List.length_cons,Nat.add_mul l.length 1,Nat.one_mul,Nat.add_comm _ (draws k ^ _)]
    exact Nat.add_le_add (amplification _ _ _) ih

/-- Failure probability ≤ 1/N for N at least the initial number of rings.
The denominator is the number of equally likely random tapes. -/
theorem high_probability (s : State H r) {N : Nat} (pos : 0 < N) (size : s.pending.length ≤ N) :
    let rounds := 25*scale*(2*(N.log2+1))
    N * trials rounds s failed ≤ draws k^rounds := by
  have h := Nat.le_of_lt ((Nat.log2_lt (Nat.ne_of_gt pos)).mp (Nat.lt_succ_self _))
  have b : N*s.pending.length ≤ 2^(2*(N.log2+1)) := by
    rw [Nat.two_mul,Nat.pow_add]
    exact Nat.mul_le_mul h (Nat.le_trans size h)
  have le := Nat.le_trans (Nat.mul_le_mul_right _ b) (union s (2*(N.log2+1)))
  by_cases z : s.pending.length = 0
  · have y := union s (2*(N.log2+1))
    rw [z,Nat.zero_mul] at y
    have e := Nat.eq_zero_of_le_zero y
    have zz := (Nat.mul_eq_zero.mp e).resolve_left (Nat.ne_of_gt (Nat.pow_pos (by decide)))
    dsimp; rw [zz,Nat.mul_zero]; exact Nat.zero_le _
  · rw [Nat.mul_comm N,Nat.mul_assoc] at le
    exact Nat.le_of_mul_le_mul_left le (Nat.pos_of_ne_zero z)

end
end DFlat.Simultaneous.Chance.State
