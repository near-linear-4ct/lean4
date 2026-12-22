import DFlat.Generic.Transpose
open Probe
namespace DFlat.Trit

variable {pre post xs : Vec} {n k : Nat}

/-- The slots whose contents are kept are exactly the low trits. -/
theorem block_read {p w : Nat} (hp : p < w) (t a b c : Nat) :
    ((((t >>> (w*a)) &&& low w) <<< (w*b))).testBit (p+w*c) = true ↔
    b=c ∧ t.testBit (p+w*a) = true := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,Nat.testBit_and,bit_low,
    Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  rcases Nat.lt_trichotomy b c with h|h|h
  · have l := Nat.mul_le_mul_left w (show b+1≤c from h)
    rw [Nat.mul_succ] at l
    omega
  · subst b
    simp [hp,Nat.add_comm p]
  · have l := Nat.mul_le_mul_left w (show c+1≤b from h)
    rw [Nat.mul_succ] at l
    omega

theorem block_fold {p w : Nat} (hp : p < w) (t c init : Nat) (arcs : List Move) :
    (arcs.foldl (fun acc e => acc ||| (((t >>> (w*e.1)) &&& low w) <<< (w*e.2))) init).testBit
        (p+w*c) = true ↔
      init.testBit (p+w*c) = true ∨
      ∃ e ∈ arcs, e.2=c ∧ t.testBit (p+w*e.1) = true := by
  induction arcs generalizing init with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons, ih,Nat.testBit_or,Bool.or_eq_true,block_read hp]
    simp [or_assoc]

theorem valid_append : valid (pre ++ post) ↔ valid pre ∧ valid post := by
  simp [valid]
  grind

def Apply (keys : Vec) (swaps : List Move) :=
  swaps.foldl (fun w ij => exch w ij.1 ij.2) keys

def Ordered (n : Nat) (l : List Move) :=
  ∀ e ∈ l, e.1 < e.2 ∧ e.2 < n

instance (n l) : Decidable (Ordered n l) := by unfold Ordered; infer_instance

@[simp] theorem apply_len (keys : Vec) (l : List Move) :
    (Apply keys l).length = keys.length := by
  induction l generalizing keys <;> simp_all [Apply]

theorem exch_map (a b : Nat) (f : Nat → Nat) (ha : a < xs.length) (hb : b < xs.length) :
    (exch xs a b).map f = exch (xs.map f) a b := by
  simp only [exch,List.map_set,List.getElem?_map,List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb,Option.map_some,Option.getD_some]

/-- Applying swaps to a frontier is exactly a renaming of its edge slots. -/
def Represents (keys : Vec) (P : (Nat → Nat) → Prop) (x : Nat) :=
  ∀ u : Vec, u.length=keys.length → valid u →
    (x.testBit (enc u) = true ↔ ∃ f, P f ∧ keys.map f = u)

theorem Represents.swap {P x} (h : Represents xs P x)
    {i j : Nat} (lt : i < j) (hj : j < xs.length) :
    Represents (exch xs i j) P (transpose3 xs.length x i j) := by
  intro u hu hv
  rw [exch_len] at hu
  have hi := Nat.lt_trans lt hj
  have a : i < u.length := by omega
  have b : j < u.length := by omega
  rw [← hu,transpose_read hv a b lt,h _ (by simp [hu]) (exch_valid hv a b)]
  constructor
  · rintro ⟨f,hf,e⟩
    exact ⟨f,hf,by rw [exch_map i j f hi hj,e,exch_twice a b lt]⟩
  · rintro ⟨f,hf,e⟩
    rw [exch_map i j f hi hj] at e
    refine ⟨f,hf,?_⟩
    rw [← e,exch_twice (by simpa using hi) (by simpa using hj) lt]

theorem Represents.permute {P x} {swaps : List Move}
    (h : Represents xs P x) (ho : Ordered n swaps) (hn : xs.length=n) :
    Represents (Apply xs swaps) P
      (swaps.foldl (fun z s => transpose3 n z s.1 s.2) x) := by
  induction swaps generalizing xs x with
  | nil => exact h
  | cons s ss ih =>
    have hh := ho s List.mem_cons_self
    have hl : s.2 < xs.length := by rw [hn]; exact hh.2
    apply ih _ (fun e he => ho e (List.mem_cons_of_mem _ he)) (by simp [hn])
    simpa only [hn] using h.swap hh.1 hl

end DFlat.Trit
