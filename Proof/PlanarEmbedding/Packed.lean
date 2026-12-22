module

public import CountRows
import Mathlib.Algebra.BigOperators.Fin

/-! Independent contiguous CSR intervals, concatenated in the order of
the nonempty representative buckets. -/

@[expose] public section
namespace DFlat.Ram.Parts
open GraphMinor.Compute

variable {n : ℕ} (R : Fin n → Fin n) (r : Rows n)

def bits (v : Fin n) := if size R v = 0 then 0 else 1

def block (v : Fin n) := if size R v = 0 then [] else encode (rows R r v)

def prefixSum (f : Fin n → ℕ) (k : ℕ) :=
  (((List.finRange n).take k).map f).sum

def idOf := prefixSum (bits R)
def base := prefixSum (size R)
def start := prefixSum (fun b => (block R r b).length)

def packed := (List.finRange n).flatMap (block R r)
def inverse := (List.finRange n).flatMap (fun v => (group R v).map Fin.val)
def roots := (List.finRange n).filter fun v => decide (size R v ≠ 0)

theorem prefix_step (f : Fin n → ℕ) (v : Fin n) :
    prefixSum f (v.val+1) = prefixSum f v.val + f v := by
  have h : v.val < (List.finRange n).length := by simp
  have e : (List.finRange n)[v.val] = v := by rw [List.getElem_finRange];rfl
  simp only [prefixSum,List.take_succ_eq_append_getElem h,List.map_append,List.sum_append,e]
  simp

theorem mono (f : Fin n → ℕ) : Monotone (prefixSum f) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i < n
  · have e := prefix_step f ⟨i,h⟩
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e.symm)
  · simp only [prefixSum,List.take_of_length_le (show (List.finRange n).length ≤ i by simpa using Nat.le_of_not_gt h),
      List.take_of_length_le (show (List.finRange n).length ≤ i+1 by simp;omega)]
    exact le_rfl

theorem sum_all (f : Fin n → ℕ) : prefixSum f n = ∑ b, f b := by
  rw [prefixSum,List.take_of_length_le (by simp),← List.ofFn_eq_map,List.sum_ofFn]

theorem base_total : base R n = n := by
  have h (k : ℕ) (hk : k ≤ n) : (∑ b, count R k b) = k := by
    induction k with
    | zero => simp [count,before]
    | succ k ih =>
      let v : Fin n := ⟨k,hk⟩
      change (∑ b, count R (v.val+1) b) = k+1
      simp only [count_step,Finset.sum_add_distrib]
      rw [show (∑ b, count R v.val b) = k from ih (by omega)]
      simp
  rw [base,sum_all]
  exact h n le_rfl

theorem total_degree : (∑ b, degreeSum R r n b) = (entries r).length := by
  suffices ∀ k, k ≤ n → (∑ b, degreeSum R r k b) = offset r k by
    exact (this n le_rfl).trans (offset_last _)
  intro k hk
  induction k with
  | zero => simp [degreeSum,before,offset_zero]
  | succ k ih =>
    let v : Fin n := ⟨k,hk⟩
    change (∑ b, degreeSum R r (v.val+1) b) = offset r (v.val+1)
    simp only [degree_step,offset_step,Finset.sum_add_distrib]
    rw [show (∑ b, degreeSum R r v.val b) = offset r v.val from ih (by omega)]
    simp

theorem id_bound {i : ℕ} (le : i ≤ n) : idOf R i ≤ n := by
  apply Nat.le_trans (mono _ le)
  rw [sum_all]
  have h : ∀ v, bits R v ≤ 1 := by intro v;unfold bits;split <;> decide
  simpa using (Finset.sum_le_sum (s := Finset.univ) (f := bits R) (g := fun _ => 1)
    (fun i _ => h i))

theorem block_length {b : Fin n} (active : size R b ≠ 0) :
    (block R r b).length = size R b + 3 + degreeSum R r n b := by
  rw [block,ite_eq_right active,encode]
  simp only [List.length_cons,List.length_append,rows_length,offsets,List.length_ofFn]
  omega

theorem start_bound {i : ℕ} (le : i ≤ n) :
    start R r i ≤ 4*n+(entries r).length := by
  apply Nat.le_trans (mono _ le)
  rw [sum_all]
  have h : ∀ b, (block R r b).length ≤ size R b + 3 + degreeSum R r n b := by
    intro b
    by_cases a : size R b = 0
    · simp [block,a]
    · exact (block_length _ _ a).le
  apply Nat.le_trans (Finset.sum_le_sum (fun i _ => h i))
  have total := base_total R
  rw [base,sum_all] at total
  simp only [Finset.sum_add_distrib,total,total_degree,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  omega

theorem packed_size : (packed R r).length = start R r n := by
  rw [packed,List.length_flatMap,start,prefixSum,List.take_of_length_le (by simp)]

theorem inverse_size : (inverse R).length = n := by
  rw [inverse,List.length_flatMap]
  have e := base_total R
  rw [base,prefixSum,List.take_of_length_le (by simp)] at e
  simp only [List.length_map]
  exact e

theorem read_block {α : Type} (f : Fin n → List α) (v : Fin n) (i : ℕ) (h : i < (f v).length) :
    ((List.finRange n).flatMap f)[prefixSum (fun v => (f v).length) v.val+i]? = (f v)[i]? := by
  have j : v.val < (List.finRange n).length := by simp
  have e : (List.finRange n)[v.val] = v := by rw [List.getElem_finRange];rfl
  let l := (List.finRange n).take v.val
  let rem := (List.finRange n).drop (v.val+1)
  have split : (List.finRange n).flatMap f = l.flatMap f ++ (f v ++ rem.flatMap f) := by
    have t := congrArg (List.flatMap f) (List.take_append_drop v.val (List.finRange n))
    rw [List.drop_eq_getElem_cons j,e,List.flatMap_append,List.flatMap_cons] at t
    exact t.symm
  have same : prefixSum (fun v => (f v).length) v.val = (l.flatMap f).length := by
    rw [List.length_flatMap];rfl
  rw [split,same,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_append_left h]

theorem inverse_at (v : Fin n) :
    (inverse R)[base R (R v).val + index R v]? = some v.val := by
  have m := local_lt R v
  have p := read_block (fun b => (group R b).map Fin.val) (R v) (index R v)
    (by rw [List.length_map];exact m)
  simp only [List.length_map,List.getElem?_map] at p
  refine p.trans ?_
  have a : (group R (R v))[index R v]? = some v :=
    (List.getElem?_eq_getElem m).trans (congrArg some (vertex_index R v))
  simp [a]

theorem block_active (b : Fin n) :
    size R (R b) ≠ 0 := List.ne_nil_of_mem ((mem_group R (R b) b).mpr rfl) |>
      fun ne => Nat.ne_of_gt (List.length_pos_iff.mpr ne)

theorem id_lt (b : Fin n) (active : size R b ≠ 0) :
    idOf R b.val < idOf R n := by
  have step := prefix_step (bits R) b
  have le := mono (bits R) b.isLt
  rw [show bits R b = 1 by simp [bits,active]] at step
  exact Nat.le_trans (Nat.le_of_eq step.symm) le

theorem id_inj {b c : Fin n} (active : size R b ≠ 0) (active' : size R c ≠ 0)
    (eq : idOf R b.val = idOf R c.val) : b = c := by
  have lt (x y : Fin n) (act : size R x ≠ 0) (l : x.val < y.val) :
      idOf R x.val < idOf R y.val := by
    have step := prefix_step (bits R) x
    rw [show bits R x = 1 by simp [bits,act]] at step
    exact Nat.le_trans (Nat.le_of_eq step.symm) (mono _ l)
  rcases lt_trichotomy b.val c.val with l|e|l
  · exact False.elim (Nat.ne_of_lt (lt b c active l) eq)
  · exact Fin.ext e
  · exact False.elim (Nat.ne_of_lt (lt c b active' l) eq.symm)

theorem id_onto {j : ℕ} (hj : j < idOf R n) :
    ∃ b, size R b ≠ 0 ∧ idOf R b.val = j := by
  suffices ∀ k ≤ n, j < idOf R k → ∃ b, size R b ≠ 0 ∧ idOf R b.val = j from this n (Nat.le_refl _) hj
  intro k lim h
  induction k with
  | zero => simp [idOf,prefixSum] at h
  | succ k ih =>
    by_cases lt : j < idOf R k
    · exact ih (by omega) lt
    let b : Fin n := ⟨k,lim⟩
    have step : idOf R (k+1) = idOf R k + bits R b := prefix_step (bits R) b
    rw [step,bits] at h
    split at h
    · omega
    · exact ⟨b,by assumption,show idOf R k = j by omega⟩

end DFlat.Ram.Parts
