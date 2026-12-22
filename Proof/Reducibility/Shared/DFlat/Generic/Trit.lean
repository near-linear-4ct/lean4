import Initial
import DFlat.Permute

/-! Arithmetic of the actual base-three DP. Digits here are 0,1,2,
encoding respectively the nonzero XOR differences 1,2,3. -/
namespace DFlat.Trit
open Probe

abbrev Vec := List Nat
def valid (w : Vec) := ∀ x ∈ w, x < 3

def enc : Vec → Nat
  | [] => 0
  | a::w => a + 3 * enc w

variable {w v : Vec} {i j k m n p q b : Nat}

theorem enc_append (w v : Vec) :
    enc (w ++ v) = enc w + 3^w.length * enc v := by
  induction w with
  | nil => simp [enc]
  | cons a w ih =>
    simp only [List.cons_append,enc,ih,List.length_cons,Nat.pow_succ',
      Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem enc_lt (hw : valid w) : enc w < 3^w.length := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have ha := hw a List.mem_cons_self
    have ht := ih (fun x h => hw x (List.mem_cons_of_mem _ h))
    rw [List.length_cons, Nat.pow_succ, enc]
    omega

theorem enc_exists (hp : p < 3^n) : ∃ w, w.length=n ∧ valid w ∧ enc w=p := by
  induction n generalizing p with
  | zero =>
    rw [Nat.pow_zero] at hp
    exact ⟨[],rfl,by simp [valid],by simp [enc]; omega⟩
  | succ n ih =>
    rw [Nat.pow_succ] at hp
    obtain ⟨w,hw,hv,hc⟩ := ih (show p/3 < 3^n by omega)
    refine ⟨p%3::w,by simp [hw],?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · omega
      · exact hv _ h
    · rw [enc,hc]; omega

theorem enc_inj (hw : valid w) (hv : valid v) (hlen : w.length=v.length)
    (he : enc w = enc v) : w = v := by
  induction w generalizing v with
  | nil => cases v <;> simp_all
  | cons a w ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have ha := hw a List.mem_cons_self
      have hb := hv b List.mem_cons_self
      rw [enc,enc] at he
      have h : a=b := by omega
      rw [h,ih (fun x hx => hw _ (List.mem_cons_of_mem _ hx))
        (fun x hx => hv _ (List.mem_cons_of_mem _ hx)) (by simpa using hlen) (by omega)]

theorem enc_set (hi : i < w.length) (a : Nat) :
    enc (w.set i a) + w[i] * 3^i = enc w + a * 3^i := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    cases i with
    | zero => simp [enc]; omega
    | succ i =>
      have h := congrArg (3 * ·) (ih (show i < w.length by simpa using hi))
      simp only [Nat.mul_add] at h
      simp only [List.set_cons_succ,List.getElem_cons_succ,enc,Nat.pow_succ,← Nat.mul_assoc]
      omega

theorem repeated_out {x : Nat} (hx : x < 2^b) {k p : Nat} (hp : b*3^k ≤ p) :
    (replicate3 b k x).testBit p = false := by
  induction k generalizing p with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at hp
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by decide) hp))
  | succ k ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at hp
    rw [replicate3]
    simp only [Nat.testBit_or,Nat.testBit_shiftLeft]
    rw [ih (p:=p) (by omega),ih (p:=p-b*3^k) (by omega),
        ih (p:=p-(b*3^k+b*3^k)) (by omega)]
    simp

theorem repeated_read {x : Nat} (hx : x < 2^b) (hp : p < b) (hq : q < 3^k) :
    (replicate3 b k x).testBit (p+b*q) = x.testBit p := by
  induction k generalizing q with
  | zero =>
    have e : q=0 := by simpa using hq
    simp [e,replicate3]
  | succ k ih =>
    rw [Nat.pow_succ] at hq
    have lt (a) (ha : a < 3^k) : p+b*a < b*3^k := by
      have h := Nat.mul_le_mul_left b (show a+1 ≤ 3^k from ha)
      rw [Nat.mul_succ] at h
      omega
    rw [replicate3]
    simp only [Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases h : q < 3^k
    · have h' := lt _ h
      simp [ih h, Nat.not_le.mpr h', show ¬ p+b*q ≥ b*3^k+b*3^k by omega]
    have h₁ := Nat.mul_le_mul_left b (Nat.le_of_not_gt h)
    have h₂ := Nat.mul_sub b q (3^k)
    by_cases h' : q < 3^k+3^k
    · have hk : q-3^k < 3^k := by omega
      have he := lt _ hk
      have e : p+b*q-b*3^k = p+b*(q-3^k) := by omega
      rw [repeated_out hx (k:=k) (p:=p+b*q) (by omega),e,ih hk]
      simp [show p+b*q ≥ b*3^k by omega,show ¬p+b*q ≥ b*3^k+b*3^k by omega]
    have h₃ := Nat.mul_le_mul_left b (Nat.le_of_not_gt h')
    have h₄ := Nat.mul_sub b q (3^k+3^k)
    rw [Nat.mul_add] at h₃ h₄
    rw [repeated_out hx (k:=k) (p:=p+b*q) (by omega),
        repeated_out hx (k:=k) (p:=p+b*q-b*3^k) (by omega),
        show p+b*q-(b*3^k+b*3^k) = p+b*(q-(3^k+3^k)) by omega,
        ih (q:=q-(3^k+3^k)) (by omega)]
    simp [show p+b*q ≥ b*3^k+b*3^k by omega]

theorem enc_split (hi : i < w.length) :
    enc w = enc (w.take i) + w[i] * 3^i + (3 * 3^i) * enc (w.drop (i+1)) := by
  have h := List.take_append_drop i w
  rw [List.drop_eq_getElem_cons hi] at h
  have e : (w.take i).length = i := by simp [Nat.min_eq_left (Nat.le_of_lt hi)]
  have a := congrArg enc h
  rw [enc_append, e,enc,Nat.mul_add] at a
  rw [← a,Nat.mul_comm (3^i) w[i],← Nat.mul_assoc (3^i),Nat.mul_comm (3^i) 3,Nat.add_assoc]

theorem tri_read (hw : valid w) (hi : i < w.length) (k : Nat) (hk : k < 3) :
    (tritMask w.length i k).testBit (enc w) = decide (w[i] = k) := by
  have e : (w.take i).length = i := by simp [Nat.min_eq_left (Nat.le_of_lt hi)]
  have h₀ := enc_lt (w:=w.take i) (fun x hx => hw x (List.mem_of_mem_take hx))
  rw [e] at h₀
  have h₁ := hw _ (List.getElem_mem hi)
  have h₂ := enc_lt (w:=w.drop (i+1)) (fun x hx => hw x (List.mem_of_mem_drop hx))
  rw [List.length_drop,← Nat.sub_sub] at h₂
  have ht (a) (ha : a < 3) : a * 3^i ≤ 2 * 3^i :=
    Nat.mul_le_mul_right _ (by omega)
  have hmask : (low (3^i) <<< (k*3^i)) < 2^(3*3^i) := by
    have := ht k hk
    rw [Nat.shiftLeft_eq (low _)]
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (low_bound (3^i)) (Nat.two_pow_pos _))
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold tritMask
  have := ht _ h₁
  rw [enc_split hi, repeated_read hmask (by omega) h₂,Nat.testBit_shiftLeft,bit_low]
  by_cases he : w[i] = k
  · rw [he]; simp [h₀]
  by_cases hl : w[i] < k
  · have h := Nat.mul_le_mul_right (3^i) (show w[i]+1 ≤ k from hl)
    rw [Nat.succ_mul] at h
    simp [he, show ¬ enc (w.take i) + w[i]*3^i ≥ k*3^i by omega]
  · have h := Nat.mul_le_mul_right (3^i) (show k+1 ≤ w[i] by omega)
    rw [Nat.succ_mul] at h
    simp [he, show ¬ enc (w.take i) + w[i]*3^i - k*3^i < 3^i by omega]

end DFlat.Trit
