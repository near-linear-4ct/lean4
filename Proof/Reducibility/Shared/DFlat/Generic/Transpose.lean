import DFlat.Generic.Trit

namespace DFlat.Trit
open Probe
variable {w : Vec} {i j k n : Nat}

def exch (w : Vec) (i j : Nat) : Vec :=
  (w.set i (w[j]?.getD 0)).set j (w[i]?.getD 0)

@[simp] theorem exch_len (w i j) : (exch w i j).length = w.length := by simp [exch]

theorem exch_left (a : i < w.length) (b : j < w.length) (lt : i < j) :
    (exch w i j)[i]'(by simpa) = w[j] := by
  simp [exch, List.getElem?_eq_getElem b, Nat.ne_of_gt lt]

theorem exch_right (a : i < w.length) (b : j < w.length) :
    (exch w i j)[j]'(by simpa) = w[i] := by
  simp [exch, List.getElem?_eq_getElem a]

theorem exch_twice (a : i < w.length) (b : j < w.length) (lt : i < j) :
    exch (exch w i j) i j = w := by
  apply List.ext_getElem (by simp)
  intro x h1 h2
  simp only [exch,List.getElem_set,List.getElem?_set,List.getElem?_eq_getElem a,
    List.getElem?_eq_getElem b]
  simp [a,b,Nat.ne_of_gt lt]
  grind

theorem exch_valid (h : valid w) (a : i < w.length) (b : j < w.length) :
    valid (exch w i j) := by
  intro x hx
  have step {xs : Vec} {i y} (hy : y ∈ w) (h' : ∀ z ∈ xs, z ∈ w) :
      ∀ z ∈ xs.set i y, z ∈ w := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hz
    rw [List.getElem_set]
    split
    · exact hy
    · exact h' _ (List.getElem_mem _)
  unfold exch at hx
  rw [List.getElem?_eq_getElem a, List.getElem?_eq_getElem b] at hx
  exact h x (step (List.getElem_mem a) (step (List.getElem_mem b) (fun _ h => h)) _ hx)

theorem exch_eq (a : i < w.length) (b : j < w.length) (he : w[i]=w[j]) :
    exch w i j = w := by
  unfold exch
  rw [List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,Option.getD_some,Option.getD_some,
      ← he,List.set_getElem_self a,he,List.set_getElem_self b]

theorem exch_delta (a : i < w.length) (b : j < w.length) (lt : i < j)
    (he : w[i]=w[j]+k) : enc (exch w i j) = enc w + k*(3^j-3^i) := by
  have hi := enc_set a w[j]
  have hj := enc_set (w := w.set i w[j]) (i := j) (by simpa) w[i]
  rw [List.getElem_set_ne (Nat.ne_of_lt lt)] at hj
  have hx : w[i]*3^i=w[j]*3^i+k*3^i := by rw [he,Nat.add_mul]
  have hy : w[i]*3^j=w[j]*3^j+k*3^j := by rw [he,Nat.add_mul]
  unfold exch
  rw [List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,Option.getD_some,Option.getD_some,
    Nat.mul_sub]
  have := Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_of_lt lt))
  omega

def mask (n i j k : Nat) :=
  if k=1 then
    (tritMask n i 1 &&& tritMask n j 0) ||| (tritMask n i 2 &&& tritMask n j 1)
  else tritMask n i 2 &&& tritMask n j 0

theorem mask_at (h : valid w) (a : i < w.length) (b : j < w.length)
    (hk : k=1 ∨ k=2) :
    (mask w.length i j k).testBit (enc w) = true ↔ w[i]=w[j]+k := by
  have u := h _ (List.getElem_mem a)
  have v := h _ (List.getElem_mem b)
  rcases hk with rfl|rfl <;>
    simp [mask, tri_read h a _ (by decide : 1<3),
      tri_read h a _ (by decide : 2<3),tri_read h b _ (by decide : 0<3),
      tri_read h b _ (by decide : 1<3)] <;> omega

theorem upper_at (h : valid w) (a : i < w.length) (b : j < w.length) (lt : i < j)
    (hk : k=1 ∨ k=2) :
    ((mask w.length i j k) <<< (k*(3^j-3^i))).testBit (enc w) = true ↔ w[j]=w[i]+k := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hh,hb⟩
    obtain ⟨v,hlen,hv,hc⟩ := enc_exists (show enc w-k*(3^j-3^i) < 3^w.length from
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (enc_lt h))
    have av : i < v.length := by omega
    have bv : j < v.length := by omega
    have e := (mask_at hv av bv hk).mp (by rwa [hlen,hc])
    have e' : w = exch v i j := by
      apply enc_inj h (exch_valid hv av bv) (by simp [hlen])
      rw [exch_delta av bv lt e, hc]
      omega
    subst w
    rw [exch_left av bv lt,exch_right av bv]
    exact e
  · intro e
    have av : i < (exch w i j).length := by simpa
    have bv : j < (exch w i j).length := by simpa
    have ev : (exch w i j)[i]=(exch w i j)[j]+k := by
      rw [exch_left a b lt,exch_right a b]; exact e
    have hc := exch_delta av bv lt ev
    rw [exch_twice a b lt] at hc
    have ht := (mask_at (exch_valid h a b) av bv hk).mpr ev
    rw [exch_len] at ht
    rw [hc, Nat.add_sub_cancel]
    exact ⟨by omega,ht⟩

theorem stage_read (h : valid w) (a : i < w.length) (b : j < w.length) (lt : i < j)
    (hk : k=1 ∨ k=2) (x : Nat) :
    (exchange x (k*(3^j-3^i),mask w.length i j k)).testBit (enc w) =
      if w[i]=w[j]+k ∨ w[j]=w[i]+k then x.testBit (enc (exch w i j)) else x.testBit (enc w) := by
  rw [exchange_read x (mask w.length i j k) (k*(3^j-3^i)) (enc w) (by
    simp only [← Bool.not_eq_true, Bool.and_eq_true, mask_at h a b hk, upper_at h a b lt hk]
    omega)]
  simp only [mask_at h a b hk, upper_at h a b lt hk]
  by_cases p : w[i]=w[j]+k
  · simp [p,exch_delta a b lt p,Nat.add_comm (enc w)]
  by_cases q : w[j]=w[i]+k
  · have av : i < (exch w i j).length := by simpa
    have bv : j < (exch w i j).length := by simpa
    have t : (exch w i j)[i]=(exch w i j)[j]+k := by
      rw [exch_left a b lt,exch_right a b];exact q
    have hc := exch_delta av bv lt t
    rw [exch_twice a b lt] at hc
    rw [ite_eq_right p,ite_eq_left q,ite_eq_left (Or.inr q),hc,Nat.add_sub_cancel]
  simp [p,q]

theorem transpose_read (h : valid w) (a : i < w.length) (b : j < w.length) (lt : i < j)
    (x : Nat) :
    (transpose3 w.length x i j).testBit (enc w) = x.testBit (enc (exch w i j)) := by
  have h1 (v : Vec) (hv : valid v) (ai : i < v.length) (bj : j < v.length) :=
    stage_read hv ai bj lt (k:=1) (Or.inl rfl) x
  let t := exchange x (3^j-3^i,mask w.length i j 1)
  change (exchange t (2*(3^j-3^i),mask w.length i j 2)).testBit _ = _
  rw [stage_read h a b lt (Or.inr rfl) t]
  have hi := h _ (List.getElem_mem a)
  have hj := h _ (List.getElem_mem b)
  have hfirst := h1 w h a b
  simp only [Nat.one_mul] at hfirst
  split
  · have ht := h1 (exch w i j) (exch_valid h a b) (by simpa) (by simpa)
    simp only [Nat.one_mul,exch_right a b,exch_left a b lt,exch_len] at ht
    exact ht.trans (ite_eq_right (by omega))
  · by_cases e : w[i]=w[j]
    · rw [exch_eq a b e]
      exact hfirst.trans (ite_eq_right (by omega))
    · exact hfirst.trans (ite_eq_left (by omega))

end DFlat.Trit
