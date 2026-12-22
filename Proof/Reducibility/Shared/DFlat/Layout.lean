import DFlat.Walk
open Probe Probe.Feasible
namespace DFlat

/-- A block stores 2^(m−1) rows, with b lanes of which only 'lanes'
are meaningful. The special grade m=0 has a single row. -/
def Good : List Shape → Prop
  | [] => True
  | (m,b,w,lanes)::gs => m % 2 = 0 ∧ lanes ≤ b ∧ b <<< (m-1) ≤ w ∧ Good gs

def goodDec : (gs : List Shape) → Decidable (Good gs)
  | [] => isTrue trivial
  | (m,b,w,l)::tail =>
    let _ := goodDec tail
    inferInstanceAs (Decidable (m % 2 = 0 ∧ l ≤ b ∧ b <<< (m-1) ≤ w ∧ Good tail))

instance instGood (gs : List Shape) : Decidable (Good gs) := goodDec gs

/-- The addresses of a single lane in one grade. Width and offset are
kept implicit in the function so that transitions cannot change the lane. -/
inductive Slot : List Shape → Nat → (Row → Nat) → Prop
  | here {gs m b w lanes l} (hl : l < lanes) :
      Slot ((m,b,w,lanes)::gs) m (addr b l (m-1))
  | later {gs a b w lanes m pos} (rest : Slot gs m pos) :
      Slot ((a,b,w,lanes)::gs) m (fun s => w + pos s)

def validMask : List Shape → Nat
  | [] => 0
  | (m,b,w,lanes)::gs => replicateBits b lanes (m-1) ||| (validMask gs <<< w)

theorem addr_exists {b d p : Nat} (h : p < b <<< d) :
    ∃ l, l < b ∧ ∃ s, addr b l d s = p := by
  induction d generalizing p with
  | zero => exact ⟨p, by simpa using h, fun _ => false,rfl⟩
  | succ d ih =>
    rw [double] at h
    let hi := decide (b <<< d ≤ p)
    have lt : p - (if hi then b <<< d else 0) < b <<< d := by
      simp only [hi, decide_eq_true_eq]; split <;> omega
    obtain ⟨l,hl,s,hs⟩ := ih lt
    let a : Row := fun k => if k = d+1 then hi else s k
    have e : addr b l d a = addr b l d s := by
      apply addr_congr
      intro k hk hk'
      simp [a, show k ≠ d+1 by omega]
    refine ⟨l,hl,a,?_⟩
    rw [addr, e, hs]
    simp only [a, ite_true, hi, decide_eq_true_eq]
    split <;> omega

theorem mask_slot {gs p} (hg : Good gs) (hp : (validMask gs).testBit p = true) :
    ∃ m pos s, Slot gs m pos ∧ pos s = p := by
  induction gs generalizing p with
  | nil => simp [validMask] at hp
  | cons a tail ih =>
    obtain ⟨m,b,w,lanes⟩ := a
    rw [Good] at hg
    rw [validMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at hp
    rcases hp with head | ⟨h,rest⟩
    · have lt : p < b <<< (m-1) := by
        have hle := Nat.ge_two_pow_of_testBit head
        have hlt := replicate_bound hg.2.1 (m-1)
        apply Nat.lt_of_not_ge
        intro h
        exact (Nat.not_le_of_lt hlt) (Nat.le_trans (Nat.pow_le_pow_right (by decide) h) hle)
      obtain ⟨l,hl,s,rfl⟩ := addr_exists lt
      have hx : low lanes < 2^(b <<< 0) := by
        simpa using Nat.lt_of_lt_of_le (low_bound lanes)
          (Nat.pow_le_pow_right (by decide : 0 < 2) hg.2.1)
      have a := tile_read hl hx (m-1) s
      simp only [Nat.zero_add, addr, bit_low] at a
      rw [active_tile, a, decide_eq_true_eq] at head
      exact ⟨m,_,s,.here head,rfl⟩
    · obtain ⟨k,pos,s,hr,he⟩ := ih hg.2.2.2 rest
      exact ⟨k,_,s,.later hr,by omega⟩

/-- Every real entry of the packed vector has exactly the uncompressed
meaning at the corresponding location in the input table. -/
theorem grades_read {gs m pos} (hg : Good gs) (hp : Slot gs m pos) (x : Nat) (s : Row) :
    (grades gs x).testBit (pos s) = true ↔
      covers (m/2-1) [(m-1,m/2)] (fun a => x.testBit (pos a) = true) s := by
  induction hp generalizing x with
  | @here gs m b w lanes l hl =>
    rw [Good] at hg
    have hb := hg.2.1
    have hq := addr_lt (Nat.lt_of_lt_of_le hl hb) (m-1) s
    have hw : addr b l (m-1) s < w := Nat.lt_of_lt_of_le hq hg.2.2.1
    rw [grades]
    dsimp only
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, show decide (addr b l (m-1) s ≥ w) = false by
      simp [Nat.not_le.mpr hw], Bool.false_and, Bool.or_false]
    split
    · rename_i e; rw [beq_iff_eq] at e; subst m
      simp [covers,addr,hl]
    · rename_i e
      have hm : m ≠ 0 := by simpa using e
      have hf : Fits (m-1) [(m-1,m/2)] := by simp only [Fits]; exact ⟨by omega,by omega,by omega,trivial⟩
      have he : reads b l (m-1) (x &&& low (b <<< (m-1))) = (fun a =>
          x.testBit (addr b l (m-1) a) = true) := by
        funext a; simp [reads, addr_lt (Nat.lt_of_lt_of_le hl hb)]
      exact (walk_read hl hb hf (Nat.and_lt_two_pow x (low_bound _)) s).trans (by rw [he])
  | @later gs a b w lanes m pos rest ih =>
    rw [Good] at hg
    have hb := hg.2.1
    have hw := hg.2.2.1
    have lt : (if a == 0 then x &&& low lanes else
        Feasible.walk b lanes (a/2-1) (a-1) [(a-1,a/2)] (x &&& low (b <<< (a-1)))) <
          2^(w+pos s) := by
      split
      · rename_i e; rw [beq_iff_eq] at e; subst a
        simp at hw
        exact Nat.lt_of_lt_of_le (Nat.and_lt_two_pow _ (low_bound _))
          (Nat.pow_le_pow_right (by decide) (by omega))
      · rename_i e
        have ha : a ≠ 0 := by simpa using e
        have hf : Fits (a-1) [(a-1,a/2)] := by simp only [Fits]; exact ⟨by omega,by omega,by omega,trivial⟩
        exact Nat.lt_of_lt_of_le (walk_bound hf hb (Nat.and_lt_two_pow _ (low_bound _)) _)
          (Nat.pow_le_pow_right (by decide) (by omega))
    rw [grades]
    dsimp only
    rw [Nat.testBit_or, Nat.testBit_lt_two_pow lt, Bool.false_or, Nat.testBit_shiftLeft]
    simpa using ih hg.2.2.2 (x >>> w)

end DFlat
