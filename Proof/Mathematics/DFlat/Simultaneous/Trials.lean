import DFlat.Simultaneous.Random
namespace DFlat.Simultaneous.Chance.State
open Outside Classical
noncomputable section
variable {α : Type} {k : Nat} {H : List α → Graph k} {r : α → Ring k}
  {s : State H r} {f g : State H r → Nat}

theorem total_mono (h : ∀ t, f t ≤ g t) : s.total f ≤ s.total g := by
  have aux (j) : s.weighted f j ≤ s.weighted g j :=
    coins_mono _ _ (fun _ => h _)
  exact Nat.add_le_add (Nat.add_le_add (aux _) (aux _)) (aux _)

theorem total_scale (s : State H r) (a) (f : State H r → Nat) :
    s.total (fun t => a * f t) = a * s.total f := by
  simp only [total,weighted,coin_mass,Nat.mul_add]

theorem total_add (s : State H r) (f g : State H r → Nat) :
    s.total (fun t => f t + g t) = s.total f + s.total g := by
  simp only [total,weighted,coins_add]
  omega

def draws (k : Nat) := 3*2^k

theorem total_const (s : State H r) (a : Nat) :
    s.total (fun _ => a) = draws k * a := by
  simp only [total,weighted,coins_const,todo,List.length_map,List.length_finRange,draws,
    Nat.mul_assoc]
  omega

/-- Sum over all random tapes of length n, where each draw has three
partitions and k coin positions. No assumptions of independence across
the different requests in a single draw are used. -/
def trials (n : Nat) (s : State H r) (f : State H r → Nat) : Nat :=
  match n with
  | 0 => f s
  | d+1 => s.total (fun t => trials d t f)

theorem trials_scale (n a : Nat) (f : State H r → Nat) (s : State H r) :
    trials n s (fun t => a * f t) = a * trials n s f := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [trials,ih,total_scale]

theorem trials_add (n) (f g : State H r → Nat) (s : State H r) :
    trials n s (fun t => f t + g t) = trials n s f + trials n s g := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [trials,ih,total_add]

theorem trials_const (n a) (s : State H r) :
    trials n s (fun _ => a) = (draws k)^n * a := by
  induction n generalizing s with
  | zero => simp [trials]
  | succ n ih => simp only [trials,ih,total_const,Nat.pow_succ',Nat.mul_assoc]

theorem trials_comp (n m) (f : State H r → Nat) (s : State H r) :
    trials (n+m) s f = trials n s (fun t => trials m t f) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => simp only [Nat.succ_add,trials,ih]

theorem trials_mono (n) (h : ∀ t, f t ≤ g t) : trials n s f ≤ trials n s g := by
  induction n generalizing s with
  | zero => exact h _
  | succ n ih => exact total_mono (fun _ => ih)

def success (a : α) (s : State H r) := bit (a ∉ s.pending)
def failure (a : α) (s : State H r) := bit (a ∈ s.pending)

theorem progress (a : α) (d : Nat) (s : State H r) :
    (draws k)^d * bit (reached a d s) ≤ factor^d * trials d s (success a) := by
  induction d generalizing s with
  | zero => simp [trials,reached,success]
  | succ d ih =>
    by_cases ok : reached a (d+1) s
    · have h : draws k ≤ factor * s.total (fun t => bit (reached a d t)) :=
        s.step a d ok
      rw [Nat.pow_succ,bit,ite_eq_left ok,Nat.mul_one,Nat.pow_succ',trials]
      apply Nat.le_trans (Nat.mul_le_mul_left ((draws k)^d) h)
      rw [Nat.mul_left_comm,Nat.mul_assoc factor]
      apply Nat.mul_le_mul_left
      rw [← total_scale,← total_scale]
      exact total_mono ih
    · simp [bit,ok]

theorem every_round (a : α) (s : State H r) :
    (draws k)^25 ≤ scale * trials 25 s (success a) := by
  have ok : reached a 25 s := by
    by_cases m : a ∈ s.pending
    · exact .inr ⟨by decide, (s.ready a m).start (r a).len
        (s.exterior.disk _ (List.Sublist.refl _) a m).1 s.good⟩
    · exact .inl m
  have p := progress a 25 s
  rw [bit,ite_eq_left ok,Nat.mul_one] at p
  exact p

theorem tapes (a : α) (n) (s : State H r) :
    trials n s (failure a) + trials n s (success a) = (draws k)^n := by
  rw [← trials_add]
  have e : (fun t : State H r => failure a t + success a t) = fun _ => 1 := by
    funext t; by_cases m : a ∈ t.pending <;> simp [failure,success,bit,m]
  rw [e,trials_const,Nat.mul_one]

end
end DFlat.Simultaneous.Chance.State
