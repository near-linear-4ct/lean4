import RamBuckets
import RamKempeGraph

/-! Run the existing stable bucket builder in a separate five-array
workspace, preserving the vertex buckets at the original addresses. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute Physical.KempeGraph

private def bucketAddr (j : ℕ) : ℕ :=
  if 620 ≤ j ∧ j ≤ 624 then j+11 else if 631 ≤ j ∧ j ≤ 635 then j-11 else j

private theorem bucketAddr_twice (j : ℕ) : bucketAddr (bucketAddr j) = j := by
  by_cases lo : 620 ≤ j ∧ j ≤ 624
  · have high : 631 ≤ j+11 ∧ j+11 ≤ 635 := by omega
    have low : ¬ (620 ≤ j+11 ∧ j+11 ≤ 624) := by omega
    have first : bucketAddr j = j+11 := ite_eq_left lo
    rw [first, bucketAddr, ite_eq_right low, ite_eq_left high]
    omega
  · by_cases hi : 631 ≤ j ∧ j ≤ 635
    · have low : 620 ≤ j-11 ∧ j-11 ≤ 624 := by omega
      have first : bucketAddr j = j-11 := by rw [bucketAddr, ite_eq_right lo, ite_eq_left hi]
      rw [first, bucketAddr, ite_eq_left low]
      omega
    · have first : bucketAddr j = j := by rw [bucketAddr, ite_eq_right lo, ite_eq_right hi]
      exact (congrArg bucketAddr first).trans first

private def bucketArrays : Arr ≃ Arr := ⟨bucketAddr,bucketAddr,bucketAddr_twice,bucketAddr_twice⟩

def edgeBucketProgram : Cmd :=
  relocateCmd (Equiv.refl _) bucketArrays (Buckets.groupProgram 630)

def edgeBucketView (s : State) : State :=
  relocateState (Equiv.refl _) bucketArrays.symm s

def EdgeGrouped {N k : ℕ} (key : Fin k → Fin N) (s : State) : Prop :=
  Buckets.Grouped key (edgeBucketView s)

variable {N k w : ℕ} {key : Fin k → Fin N} {s : State}

theorem EdgeGrouped.count (h : EdgeGrouped key s) (x : Fin N) :
    (s.arrs 631)[x.val]? = some (Buckets.bucket key x).length :=
  (show Buckets.Grouped key (edgeBucketView s) from h).count x

theorem EdgeGrouped.starts (h : EdgeGrouped key s) (x : Fin N) :
    (s.arrs 632)[x.val]? = some (Buckets.start key x) :=
  (show Buckets.Grouped key (edgeBucketView s) from h).starts x

theorem EdgeGrouped.item (h : EdgeGrouped key s) (x : Fin N)
    (j : Fin (Buckets.bucket key x).length) :
    (s.arrs 633)[Buckets.start key x+j.val]? = some (Buckets.bucket key x)[j.val].val :=
  (show Buckets.Grouped key (edgeBucketView s) from h).item x j

theorem EdgeGrouped.inverse (h : EdgeGrouped key s) (x : Fin N)
    (j : Fin (Buckets.bucket key x).length) :
    (s.arrs 634)[(Buckets.bucket key x)[j.val].val]? = some (Buckets.start key x+j.val) :=
  (show Buckets.Grouped key (edgeBucketView s) from h).inverse x j

theorem EdgeGrouped.slice (h : EdgeGrouped key s) (x : Fin N) :
    ((s.arrs 633).drop (Buckets.start key x)).take (Buckets.bucket key x).length =
      (Buckets.bucket key x).map Fin.val :=
  (show Buckets.Grouped key (edgeBucketView s) from h).slice x

theorem EdgeGrouped.locate (h : EdgeGrouped key s) (i : Fin k) :
    ∃ j : Fin k, (s.arrs 634)[i.val]? = some j.val ∧ (s.arrs 633)[j.val]? = some i.val ∧
      Buckets.start key (key i) ≤ j.val ∧ j.val < Buckets.start key (key i)+(Buckets.bucket key (key i)).length :=
  (show Buckets.Grouped key (edgeBucketView s) from h).locate i

private theorem relocate_roundtrip (σ : Arr ≃ Arr) (u : State) :
    relocateState (Equiv.refl _) σ (relocateState (Equiv.refl _) σ.symm u) = u := by
  apply State.ext
  · rfl
  · funext j
    change u.arrs (σ (σ.symm j)) = u.arrs j
    exact congrArg u.arrs (σ.apply_symm_apply j)

theorem ram_edge_buckets (key : Fin k → Fin N) (order : s.regs 30 = N) (count : s.regs 620 = k)
    (data : ∀ i : Fin k, (s.arrs 630)[i.val]? = some (key i).val)
    (width : N+k+100 < 2^w) :
    ∃ t time, Exec w edgeBucketProgram s t time ∧ time ≤ 100*(N+k+1) ∧ EdgeGrouped key t ∧
      (∀ j, j < 631 ∨ 635 < j → t.arrs j = s.arrs j) ∧
      ∀ j, j < 621 ∨ 625 < j → t.regs j = s.regs j := by
  let base := edgeBucketView s
  have read (i : Fin k) : (base.arrs 630)[i.val]? = some (key i).val := data i
  obtain ⟨u,time,run,cost,grouped,arrs,regs⟩ :=
    Buckets.ram_buckets (s := base) key order count read (by decide) width
  let t := relocateState (Equiv.refl _) bucketArrays u
  have back : relocateState (Equiv.refl _) bucketArrays base = s :=
    relocate_roundtrip bucketArrays s
  have input : edgeBucketView t = u := relocate_roundtrip bucketArrays.symm u
  have exec := relocate_exec (Equiv.refl _) bucketArrays run
  rw [back] at exec
  have mapped (j : ℕ) (lo : 620 ≤ j) (hi : j ≤ 624) :
      631 ≤ bucketArrays j ∧ bucketArrays j ≤ 635 := by
    change 631 ≤ bucketAddr j ∧ bucketAddr j ≤ 635
    simp only [bucketAddr,lo,hi,and_self,↓reduceIte]
    omega
  refine ⟨t,time,exec,cost,?_,?_,regs⟩
  · unfold EdgeGrouped
    rwa [input]
  · intro j outside
    let i := bucketArrays.symm j
    have safe : i < 620 ∨ 624 < i := by
      by_contra! bad
      have within := mapped i bad.1 bad.2
      rw [show bucketArrays i = j from bucketArrays.apply_symm_apply j] at within
      exact outside.elim (Nat.not_lt_of_ge within.1) (Nat.not_lt_of_ge within.2)
    change u.arrs i = s.arrs j
    have readBack : base.arrs i = s.arrs j := by
      change s.arrs (bucketArrays i) = s.arrs j
      exact congrArg s.arrs (bucketArrays.apply_symm_apply j)
    exact (arrs i safe).trans readBack

end DFlat.Ram.Peel
