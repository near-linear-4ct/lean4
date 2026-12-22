import GraphMinor.Compute.Logic
import GraphMinor.Compute.PlanarityRamSolveList
import Ram.CSR

/-! Count each key once, in item order. The same prefixes describe the
entries already written by the scatter pass. -/

namespace DFlat.Ram.Buckets
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

variable {N k : Nat}

def bucketPrefix (key : Fin k → Fin N) (j : Nat) (x : Fin N) : List (Fin k) :=
  ((List.finRange k).take j).filter (fun i => key i == x)

def bucket (key : Fin k → Fin N) (x : Fin N) : List (Fin k) :=
  (List.finRange k).filter (fun i => key i == x)

def bucketWords (key : Fin k → Fin N) (x : Fin N) : List Nat := (bucket key x).map Fin.val

def start (key : Fin k → Fin N) (x : Fin N) : Nat := offset (bucketWords key) x.val

theorem bucket_full (key : Fin k → Fin N) (x : Fin N) : bucketPrefix key k x = bucket key x := by
  simp [bucketPrefix, bucket, List.take_of_length_le]

theorem bucket_succ (key : Fin k → Fin N) (i : Fin k) (x : Fin N) :
    bucketPrefix key (i.val+1) x = bucketPrefix key i.val x ++ if key i = x then [i] else [] := by
  have within : i.val < (List.finRange k).length := by simp
  have atIndex : (List.finRange k)[i.val] = i := by rw [List.getElem_finRange]; rfl
  rw [bucketPrefix, bucketPrefix, List.take_succ_eq_append_getElem within, atIndex, List.filter_append]
  by_cases h : key i = x <;> simp [h]

theorem bucketPrefix_le (key : Fin k → Fin N) (j : Nat) (x : Fin N) : (bucketPrefix key j x).length ≤ j :=
  (List.length_filter_le _ _).trans (List.length_take_le _ _)

theorem bucketPrefix_mono (key : Fin k → Fin N) (x : Fin N) :
    Monotone (fun j => (bucketPrefix key j x).length) := by
  apply monotone_nat_of_le_succ
  intro j
  by_cases h : j < k
  · have eq := bucket_succ key ⟨j,h⟩ x
    change bucketPrefix key (j+1) x = _ at eq
    rw [eq,List.length_append]
    exact Nat.le_add_right _ _
  · have le : (List.finRange k).length ≤ j := by simp; omega
    simp [bucketPrefix, List.take_of_length_le le, List.take_of_length_le (le.trans (Nat.le_succ j))]

theorem total_buckets (key : Fin k → Fin N) (j : Nat) (bound : j ≤ k) :
    (∑ x : Fin N, (bucketPrefix key j x).length) = j := by
  induction j with
  | zero => simp [bucketPrefix]
  | succ j ih =>
    let i : Fin k := ⟨j,by omega⟩
    have step (x : Fin N) : (bucketPrefix key (j+1) x).length =
        (bucketPrefix key j x).length + if key i = x then 1 else 0 := by
      have eq := bucket_succ key i x
      change bucketPrefix key (j+1) x = bucketPrefix key j x ++ if key i = x then [i] else [] at eq
      rw [eq,List.length_append]
      split <;> simp_all
    simp only [step,Finset.sum_add_distrib,ih (by omega : j ≤ k)]
    have single : (∑ x : Fin N, if key i = x then (1 : Nat) else 0) = 1 := by simp [eq_comm]
    rw [single]

theorem bucket_entries_length (key : Fin k → Fin N) : (entries (bucketWords key)).length = k := by
  rw [entries,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,bucketWords,List.length_map,← bucket_full key]
  exact total_buckets key k le_rfl

theorem bucket_stop (key : Fin k → Fin N) (x : Fin N) :
    start key x + (bucket key x).length = offset (bucketWords key) (x.val+1) := by
  simpa only [start, bucketWords, List.length_map] using (offset_step (bucketWords key) x).symm

theorem bucket_room (key : Fin k → Fin N) (x : Fin N) : start key x+(bucket key x).length ≤ k := by
  rw [bucket_stop]
  have le := offset_mono (bucketWords key) (show x.val+1 ≤ N from x.isLt)
  rwa [offset_last, bucket_entries_length] at le

theorem bucket_before (key : Fin k → Fin N) {x y : Fin N} (lt : x.val < y.val) :
    start key x + (bucket key x).length ≤ start key y := by
  rw [bucket_stop]
  exact offset_mono (bucketWords key) lt

structure BucketCounts (key : Fin k → Fin N) (j : Nat) (s : State) : Prop where
  capacity : (s.arrs 620).length = N
  atCount : ∀ x : Fin N, (s.arrs 620)[x.val]? = some (bucketPrefix key j x).length

private def keyWord (src : Arr) : Expr := .read src (.reg 621)

private def countStep (src : Arr) : Cmd :=
  .write 620 (keyWord src) (.op .add (.read 620 (keyWord src)) (.const 1))

def countBuckets (src : Arr) : Cmd := .seq (.alloc 620 (.reg 30))
  (.seq (.assign 621 (.const 0)) (forUp 621 (.reg 620) (countStep src)))

private theorem count_bucket_step {w : Nat} {s : State} {src : Arr} (key : Fin k → Fin N) (i : Fin k)
    (width : N+k+100 < 2^w) (cursor : s.regs 621 = i.val)
    (data : (s.arrs src)[i.val]? = some (key i).val) (counts : BucketCounts key i.val s) :
    ∃ t, Exec w (countStep src) s t 8 ∧ BucketCounts key (i.val+1) t ∧
      (∀ a : Arr, a ≠ 620 → t.arrs a = s.arrs a) ∧ t.regs = s.regs := by
  let x := key i
  let d := (bucketPrefix key i.val x).length
  let t := s.writeArr 620 x.val (d+1)
  have one : 1 < 2^w := by omega
  have idx : (Expr.reg 621).eval w s = some i.val := by simp [cursor,show i.val < 2^w by have := i.isLt; omega]
  have addr : (keyWord src).eval w s = some x.val :=
    eval_read idx data (x.isLt.trans (show N < 2^w by omega))
  have dn : d ≤ i.val := bucketPrefix_le key i.val x
  have old := eval_read addr (counts.atCount x) (show d < 2^w by have := i.isLt; omega)
  have inc := (eval_op old (eval_const one)).trans (binop_add (show d+1 < 2^w by have := i.isLt; omega))
  have room : x.val < (s.arrs 620).length := counts.capacity.symm ▸ x.isLt
  refine ⟨t,.write addr inc room,⟨by simp [t,counts.capacity],?_⟩,?_,rfl⟩
  · intro y
    rw [bucket_succ, State.writeArr_arrs_self]
    by_cases same : x = y
    · subst y
      rw [List.getElem?_set_self room]
      simp [x,d]
    · have ne : x.val ≠ y.val := fun h => same (Fin.ext h)
      rw [List.getElem?_set_ne ne,counts.atCount y,ite_eq_right same,List.append_nil]
  · intro a h; exact State.writeArr_arrs_ne _ _ _ h

theorem ram_bucket_count {w : Nat} {s : State} {src : Arr} (key : Fin k → Fin N)
    (order : s.regs 30 = N) (count : s.regs 620 = k)
    (data : ∀ i : Fin k, (s.arrs src)[i.val]? = some (key i).val) (fresh : src ≠ 620)
    (width : N+k+100 < 2^w) :
    ∃ t time, Exec w (countBuckets src) s t time ∧ time ≤ N+15*k+6 ∧ BucketCounts key k t ∧
      (∀ a : Arr, a ≠ 620 → t.arrs a = s.arrs a) ∧ ∀ r : Reg, r ≠ 621 → t.regs r = s.regs r := by
  let a := s.setArr 620 (List.replicate N 0)
  let initial := a.setReg 621 0
  let Inv (i : Nat) (u : State) : Prop := u.regs 621 = i ∧ BucketCounts key i u ∧
    (∀ a : Arr, a ≠ 620 → u.arrs a = s.arrs a) ∧ ∀ r : Reg, r ≠ 621 → u.regs r = s.regs r
  have ready : Inv 0 initial := by
    refine ⟨rfl,⟨by simp [initial,a],?_⟩,?_,?_⟩
    · intro v; simp [initial,a,bucketPrefix,v.isLt]
    · intro a' other; simp [initial,a,other]
    · intro r other; simp [initial,a,other]
  have kFit : k < 2^w := by omega
  have test (i : Nat) (_ : i ≤ k) (u : State) (h : Inv i u) :
      u.regs 621 = i ∧ (Expr.reg 620).eval w u = some k := by
    exact ⟨h.1,by simp [(h.2.2.2 620 (by decide)).trans count,kFit]⟩
  have body : ∀ i < k, ⦃Inv i⦄[w] countStep src
      ⦃fun u => Inv (i+1) (u.setReg 621 (i+1)) ∧ u.regs 621 = i⦄ ≤ fun _ => 8 := by
    rintro i hi u ⟨cursor,counts,arrs,regs⟩
    obtain ⟨t,run,next,arr,reg⟩ := count_bucket_step (src := src) key ⟨i,hi⟩ width cursor
      (by rw [arrs src fresh]; exact data ⟨i,hi⟩) counts
    refine ⟨t,8,run,le_rfl,⟨rfl,⟨next.capacity,next.atCount⟩,?_,?_⟩,?_⟩
    · intro j h; exact (arr j h).trans (arrs j h)
    · intro r h; rw [State.setReg_regs_ne _ _ h,reg]; exact regs r h
    · rw [reg]; exact cursor
  obtain ⟨t,kTime,loop,time,_,counts,arrs,regs⟩ :=
    Triple.forUp_const Inv k 8 (by omega) kFit test body _ ready
  have size : (Expr.reg 30).eval w s = some N := by simp [order,show N < 2^w by omega]
  have alloc : Exec w (.alloc 620 (.reg 30)) s a (1+N) := .alloc size
  have select : Exec w (.assign 621 (.const 0)) a initial 2 := exec_setc (by omega)
  refine ⟨t,_,alloc.seq (select.seq loop),?_,counts,arrs,regs⟩
  change kTime ≤ 3+k*15 at time
  omega

end DFlat.Ram.Buckets
