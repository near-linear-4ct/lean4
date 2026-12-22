import DFlat.Bounds
import DFlat.Matching

open Probe
namespace DFlat

variable {b l lanes i j d f x k : Nat} {w tail : Work}

private theorem advance_bound (h : Fits d ((i,k)::tail)) (hb : lanes ≤ b)
    (hx : x < 2^(b <<< d)) (n : Nat) :
    Feasible.walk b lanes (n+1) d ((i,k)::tail) x < 2^(b <<< d) := by
  rw [Fits] at h
  rw [Feasible.walk]
  split
  · exact hx
  split
  · apply Nat.or_lt_two_pow hx
    apply flip_bound h.2.2.1
    exact Nat.lt_of_le_of_lt (fold_le _ (fun _ _ => Nat.and_le_left) _ _) (low_bound _)
  · apply top_bound (by omega) h.2.2.1
    refine Nat.lt_of_le_of_lt (fold_le _ ?_ _ _) (replicate_bound hb d)
    intro a t
    dsimp only
    split
    · exact Nat.le_refl _
    · exact Nat.and_le_left

theorem walk_bound (hw : Fits d w) (hb : lanes ≤ b) (hx : x < 2^(b <<< d)) (n : Nat) :
    Feasible.walk b lanes n d w x < 2^(b <<< d) := by
  cases n with
  | zero => exact hx
  | succ n =>
    cases w with
    | nil => exact hx
    | cons a tail => cases a; exact advance_bound hw hb hx n

theorem fold_read (L : List Nat) (op : Nat → Nat → Nat) (q x : Nat) (P : Nat → Prop)
    (hop : ∀ a, a ∈ L → ∀ z, (op z a).testBit q = true ↔ z.testBit q = true ∧ P a) :
    (L.foldl op x).testBit q = true ↔ x.testBit q = true ∧ ∀ a ∈ L, P a := by
  induction L generalizing x with
  | nil => simp
  | cons a tail ih =>
    rw [List.foldl_cons, ih _ (fun j hj => hop j (List.mem_cons_of_mem _ hj)),
      hop a (by simp)]
    simp [and_assoc]

/-- The last recursion level was fused into one intersection and one flip. -/
private theorem final_read (hl : l < b) (hw : Fits d ((i,k)::tail))
    (s : Row) (x : Nat) :
    reads b l d (x ||| Probe.flip b d i ((List.range k).foldl
      (fun acc t => acc &&& Probe.flip b d (i-(2*t+1)) x) (low (b <<< d)))) s ↔
    covers 1 ((i,k)::tail) (reads b l d x) s := by
  rw [Fits] at hw
  unfold reads
  rw [Nat.testBit_or, Bool.or_eq_true, flip_read hl hw.2.2.1, covers]
  rw [fold_read _ _ _ _ (fun a =>
    x.testBit (addr b l d (toggle (i-(2*a+1)) (toggle i s))) = true) (by
      intro a _ z
      rw [Nat.testBit_and, Bool.and_eq_true, flip_read hl (by omega)])]
  simp only [bit_low, addr_lt hl, decide_true, true_and, List.mem_range, covers, allow]
  by_cases h : x.testBit (addr b l d s) = true <;> simp [h]

/-- A saturated child imposes no condition on the parent's intersection. -/
private theorem branch_read (hl : l < lanes) (hb : lanes ≤ b)
    (hi : i ≤ d+1) (hj : j < i) (hy : x < 2^(b <<< d)) (s : Row) (a : Nat) :
    reads b l (d+1) (if x == Feasible.replicateBits b lanes d then a else
          a &&& (x ||| (Probe.flip b d j x <<< (b <<< d)))) (swap (d+1) i s) ↔
    reads b l (d+1) a (swap (d+1) i s) ∧ reads b l d x (project (d+1) i j s) := by
  split
  · rename_i he
    rw [beq_iff_eq] at he
    subst x
    simp only [reads, active_read hl hb, and_true]
  · have ht := liftTable_read (Nat.lt_of_lt_of_le hl hb) hj hi s x
    unfold liftTable reads at ht
    dsimp only at ht
    rw [mask_fixed hy, top_read (Nat.lt_of_lt_of_le hl hb) (by omega) hi] at ht
    unfold reads
    rw [Nat.testBit_and, Bool.and_eq_true, ht]

/-- The bit-parallel evaluator agrees on every real lane
with the mathematical recursion over uncompressed rows. -/
theorem walk_read (hl : l < lanes) (hb : lanes ≤ b) (hw : Fits d w)
    (hx : x < 2^(b <<< d)) (s : Row) :
    reads b l d (Feasible.walk b lanes f d w x) s ↔ covers f w (reads b l d x) s := by
  have hlb := Nat.lt_of_lt_of_le hl hb
  induction f generalizing d w x s with
  | zero => rfl
  | succ f ih =>
    cases w with
    | nil => rfl
    | cons a tail =>
      obtain ⟨i,k⟩ := a
      have hw' := hw
      rw [Fits] at hw'
      rw [Feasible.walk]
      split
      · rename_i he
        rw [beq_iff_eq] at he
        subst x
        have h : reads b l d (Feasible.replicateBits b lanes d) s := active_read hl hb d s
        exact iff_of_true h (covers_of_mem _ _ _ h)
      split
      · rename_i he
        rw [beq_iff_eq] at he
        subst f
        exact final_read hlb hw s x
      · cases d with
        | zero => omega
        | succ d =>
          have hi : i ≤ d+1 := hw'.2.2.1
          have hip : 0 < i := by omega
          dsimp only [Nat.add_sub_cancel]
          unfold reads
          rw [top_read hlb hip hi, covers]
          let P := fun t => covers f (next i k t tail) (allow i (i-(2*t+1)) (reads b l (d+1) x)) s
          refine Iff.trans (fold_read _ _ _ _ P ?_) ?_
          · intro t ht z
            rw [List.mem_range] at ht
            have hj : i-(2*t+1) < i := by omega
            have hfit := hw.next ht
            have hd := hfit.mono (show i-1 ≤ d by omega)
            have hhalf := halve_bound hj hi hx
            have hchild := walk_bound hd hb hhalf f
            refine Iff.trans (branch_read hl hb hi hj hchild s z) (and_congr Iff.rfl ?_)
            refine Iff.trans (ih hd hhalf _) ?_
            exact covers_map hfit (project (d+1) i (i-(2*t+1)))
              (fun a => halve_read hlb hj hi a x)
              (fun j h a => project_toggle hi (by omega) a) s
          · simp only [active_read hl hb, true_and, List.mem_range]
            rfl

/-- Public specification: for every noncrossing matching prefix one
subset of its chords takes s to an input row marked feasible. -/
theorem walk_iff (hl : l < lanes) (hb : lanes ≤ b) (hw : Fits d w)
    (hx : x < 2^(b <<< d)) (s : Row) :
    reads b l d (Feasible.walk b lanes f d w x) s ↔
    ∀ m, Matching f w m → ∃ z, switches m s z ∧ reads b l d x z :=
  (walk_read hl hb hw hx s).trans (covers_iff _ _ _ _)

end DFlat
