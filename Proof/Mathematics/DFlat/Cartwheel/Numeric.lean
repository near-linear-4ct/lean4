import DFlat.Cartwheel.Middle
namespace DFlat.Cartwheel
def again (limit first : Nat) : Nat → Nat → Bool
 | 0,_ => true
 | k+1,v =>
   let next := (v%limit)*10+v/limit
   first ≤ next && again limit first k next

def quick (w : List Nat) :=
  let n := w.length
  let a := rank w
  again (10^(n-1)) a (n-1) a

def choices (a : Nat) : Nat → List (List Nat)
 | 0 => [[]]
 | k+1 => alphabet.flatMap fun i => if i<a then [] else
     (choices a k).map (i::·)

def fast (d a b c : Nat) :=
  if b < a || c < a then []
  else ((choices a (d-3)).map fun l => a::b::c::l).filter quick

def short (d a b c : Nat) :=
 let fuel := 60-5*d
 let z := loss a b c
 if a ≤ b && a ≤ c && z ≤ fuel then
   ((tails a b (d-3) b c (fuel-z)).map (fun xs => a::b::c::xs)).filter quick else []

end DFlat.Cartwheel
namespace DFlat.Cartwheel
private theorem appendRank (x : Nat) (xs : List Nat) :
    xs.foldl (fun t a => 10*t+a) x = rank xs + 10^xs.length*x := by
  induction xs generalizing x with
  | nil => simp [rank]
  | cons a xs ih =>
    rw [List.foldl_cons,ih]
    have g : rank (a::xs) = rank xs + 10^xs.length * a := by
      simpa [rank] using ih a
    rw [g,List.length_cons,Nat.pow_succ,Nat.mul_add,Nat.mul_assoc]
    omega

private theorem consRank (a : Nat) (xs : List Nat) :
    rank (a::xs) = rank xs + 10^xs.length * a := by
  simpa only [rank,List.foldl_cons,Nat.mul_zero,Nat.zero_add] using appendRank a xs

private theorem digit (a : Nat) (h : a ∈ alphabet) : a < 10 := by
  simp [alphabet] at h
  omega

private theorem small {w : List Nat} (h : w ⊆ alphabet) : rank w < 10^w.length := by
  induction w with
  | nil => decide
  | cons a xs ih =>
    rw [List.cons_subset] at h
    rw [consRank,List.length_cons,Nat.pow_succ]
    have k := Nat.mul_le_mul_left (10^xs.length) (show a+1 ≤ 10 from digit a h.1)
    rw [Nat.mul_add,Nat.mul_one] at k
    specialize ih h.2
    omega

private theorem first_min {w : List Nat} {k a r : Nat}
    (h : w ⊆ alphabet) (p : least r w k = true)
    (le : 10^(w.length-1) * a ≤ r) :
    ∀ b ∈ w.take k, a ≤ b := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    cases w with
    | nil => simp
    | cons b w =>
      simp only [least,Bool.and_eq_true,decide_eq_true_eq,rotate1,List.drop_succ_cons,
        List.drop_zero,List.take_succ_cons,List.take_zero] at p
      rw [List.cons_subset] at h
      simp only [List.length_cons,Nat.add_sub_cancel] at le
      intro x hx
      rcases List.mem_cons.mp hx with rfl|m
      · apply Nat.le_of_not_gt
        intro bad
        have t := Nat.mul_le_mul_left (10^w.length) bad
        rw [Nat.mul_succ] at t
        have g := p.1
        rw [consRank] at g
        have := small h.2
        omega
      · have d : w ++ [b] ⊆ alphabet := by simp [List.append_subset,h.2,h.1]
        apply ih d p.2 (by simpa using le) x
        rw [List.take_append]
        exact List.mem_append_left _ m

private theorem fast_of_least {w : List Nat} {k r : Nat}
    (h : w ⊆ alphabet) (size : 0 < w.length) (p : least r w (k+1) = true) :
    again (10^(w.length-1)) r k (rank w) = true := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    cases w with
    | nil => contradiction
    | cons a w =>
      rw [List.cons_subset] at h
      have d : w ++ [a] ⊆ alphabet := by simp [List.append_subset,h.2,h.1]
      have bound := small h.2
      have pos : 0 < 10^w.length := Nat.pow_pos (by decide)
      have y := (Bool.and_eq_true_iff.mp p).2
      change least r (w++[a]) (k+1) = true at y
      have t := (Bool.and_eq_true_iff.mp y).1
      have g := ih d (by simp) y
      simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel] at g
      have step : rank (w++[a]) = rank w * 10+a := by
        simp [rank,List.foldl_append,Nat.mul_comm]
      simp only [List.length_cons,Nat.add_sub_cancel,again,consRank,
        Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt bound,Nat.mod_eq_of_lt bound,Nat.zero_add,← step]
      exact Bool.and_eq_true_iff.mpr ⟨t,g⟩

private theorem quickest {x : Nat} {w : List Nat} (h : x::w ⊆ alphabet)
    (p : canonical (x::w) = true) :
    quick (x::w) = true ∧ ∀ b ∈ x::w, x ≤ b := by
  refine ⟨fast_of_least (k:=w.length) h (by simp) p,?_⟩
  have ok := first_min (a:=x) h (show least (rank (x::w)) (x::w) (x::w).length = true from p)
    (by simp [consRank])
  simpa using ok

private theorem higher {k a : Nat} {xs : List Nat}
    (h : xs ∈ alphabetWords k) (low : ∀ b ∈ xs, a ≤ b) : xs ∈ choices a k ∧ xs ⊆ alphabet := by
  induction k generalizing xs with
  | zero =>
    simp [alphabetWords] at h
    simp [choices,h]
  | succ k ih =>
    obtain ⟨u,m,p⟩ := List.mem_flatMap.mp h
    obtain ⟨ys,t,rfl⟩ := List.mem_map.mp p
    obtain ⟨r,s⟩ := ih t (fun v hv => low v (.tail _ hv))
    refine ⟨List.mem_flatMap.mpr ⟨u,m,?_⟩,List.cons_subset.mpr ⟨m,s⟩⟩
    rw [ite_eq_right (Nat.not_lt_of_ge (low u (.head _)))]
    exact List.mem_map.mpr ⟨ys,r,rfl⟩

theorem middle_sub {d a b c : Nat} (letters : [a,b,c] ⊆ alphabet) :
    middleBucket d a b c ⊆ fast d a b c := by
  intro x hx
  obtain ⟨h,p⟩ := List.mem_filter.mp hx
  obtain ⟨ys,m,rfl⟩ := List.mem_map.mp h
  have valid := (higher (a:=0) m (by simp)).2
  have l : a::b::c::ys ⊆ alphabet := List.append_subset.mpr ⟨letters,valid⟩
  obtain ⟨q,low⟩ := quickest l p
  unfold fast
  rw [ite_eq_right (by simp [Nat.not_lt_of_ge (low b (by simp)),Nat.not_lt_of_ge (low c (by simp))])]
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ys,(higher m
    (fun v hv => low v (by simp [hv]))).1,rfl⟩,q⟩

theorem bucket_sub {d a b c : Nat} (letters : [a,b,c] ⊆ alphabet) :
    bucket d a b c ⊆ short d a b c := by
  intro x hx
  unfold bucket at hx
  dsimp only at hx
  split at hx
  · next cost =>
    obtain ⟨h,p⟩ := List.mem_filter.mp hx
    obtain ⟨ys,m,rfl⟩ := List.mem_map.mp h
    have valid := (tails_iff.mp m).2.1
    have l : a::b::c::ys ⊆ alphabet := List.append_subset.mpr ⟨letters,valid⟩
    obtain ⟨q,low⟩ := quickest l p
    unfold short
    dsimp only
    rw [ite_eq_left (by simp [cost,low b (by simp),low c (by simp)])]
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ys,m,rfl⟩,q⟩
  · contradiction

end DFlat.Cartwheel
