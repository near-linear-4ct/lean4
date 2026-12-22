import RamPeelMemory
import GraphMinor.Compute.PlanarityRamSolveList

/-! Advance past the consumed child and append the parent if it has just
become a non-root leaf. The live suffix is never moved. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

private def enqueue : Cmd := .seq (.write 612 (.reg 619) (.reg 613))
  (.assign 619 (.op .add (.reg 619) (.const 1)))

def advanceQueue : Cmd := .seq (.assign 618 (.op .add (.reg 618) (.const 1)))
  (.ite (.op .eq (.reg 613) (.reg 610)) .skip
    (.ite (.op .eq (.read 610 (.reg 613)) (.const 1)) enqueue .skip))

variable {N m w : ℕ} {s : State} {p : Status N m} {i : Fin m}
    {v : Fin N} {rest : List (Fin N)}

private theorem regRead {u : State} {r x : ℕ} (eq : u.regs r = x) (fit : x < 2^w) :
    (Expr.reg r).eval w u = some x := by simp [eq,fit]

theorem advance_queue_exec (T : Tree N m) (legal : Valid T p)
    (front : p.pending = v :: rest) (live : i ∈ p.remaining) (child : T.child i = v)
    (fit : N+(m+1)^2+100 < 2^w)
    (rootAt : s.regs 610 = T.root.val) (parentAt : s.regs 613 = (T.parent i).val)
    (headAt : s.regs 618 = p.output.length) (tailAt : s.regs 619 = p.output.length+p.pending.length)
    (newDegree : (s.arrs 610)[(T.parent i).val]? = some (degree T (p.remaining.erase i) (T.parent i)))
    (capacity : (s.arrs 612).length = N)
    (pending : ∀ j : Fin p.pending.length, (s.arrs 612)[p.output.length+j.val]? = some p.pending[j.val].val) :
    ∃ t time, Exec w advanceQueue s t time ∧ time ≤ 18 ∧
      (t.arrs 612).length = N ∧ t.regs 618 = (pop T p i rest).output.length ∧
      t.regs 619 = (pop T p i rest).output.length+(pop T p i rest).pending.length ∧
      (∀ j : Fin (pop T p i rest).pending.length,
        (t.arrs 612)[(pop T p i rest).output.length+j.val]? = some (pop T p i rest).pending[j.val].val) ∧
      (∀ a, a ≠ 612 → t.arrs a = s.arrs a) ∧
      ∀ r, r ≠ 618 → r ≠ 619 → t.regs r = s.regs r := by
  let S := p.remaining.erase i
  let q := pop T p i rest
  let old := p.output.length
  let tail := old+p.pending.length
  let u := s.setReg 618 (old+1)
  have mag : m+1 ≤ (m+1)^2 := Nat.le_self_pow (by decide) _
  have cap := legal.queue_capacity T
  have nFit : N < 2^w := by omega
  have one : 1 < 2^w := by omega
  have headRead := regRead headAt (show old < 2^w by dsimp [old]; omega)
  have headMove : Exec w (.assign 618 (.op .add (.reg 618) (.const 1))) s u 4 :=
    .assign ((eval_op headRead (eval_const one)).trans (binop_add (by omega)))
  have pa : (Expr.reg 613).eval w u = some (T.parent i).val :=
    regRead (by simpa [u] using parentAt) ((T.parent i).isLt.trans nFit)
  have ro : (Expr.reg 610).eval w u = some T.root.val :=
    regRead (by simpa [u] using rootAt) (T.root.isLt.trans nFit)
  have atRoot := (eval_op (bop := .eq) pa ro).trans (binop_eq one)
  have degreeFit : degree T S (T.parent i) < 2^w := by
    have := (degree_weight_bound T (R := S) (T.parent i)).1
    omega
  have deg := eval_read pa (show (u.arrs 610)[(T.parent i).val]? = some (degree T S (T.parent i))
    from newDegree) degreeFit
  have atOne := (eval_op (bop := .eq) deg (eval_const one)).trans (binop_eq one)
  have outLen : q.output.length = old+1 := by simp [q,pop,old]
  have tailRead (j : Fin rest.length) : (s.arrs 612)[old+1+j.val]? = some rest[j.val].val := by
    let k : Fin p.pending.length := ⟨j.val+1, by rw [front]; simp⟩
    have eq : p.pending[k.val] = rest[j.val] := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem k.isLt]
      change p.pending[j.val+1]? = _
      rw [front]
      change rest[j.val]? = some rest[j.val]
      rw [List.getElem?_eq_getElem j.isLt]
    have word := pending k
    rw [eq] at word
    simpa [k,old,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using word
  have noAppend (no : ¬ Leaf T S (T.parent i)) {k : ℕ}
      (run : Exec w advanceQueue s u k) (cost : k ≤ 18) :
      ∃ t time, Exec w advanceQueue s t time ∧ time ≤ 18 ∧
        (t.arrs 612).length = N ∧ t.regs 618 = q.output.length ∧
        t.regs 619 = q.output.length+q.pending.length ∧
        (∀ j : Fin q.pending.length,
          (t.arrs 612)[q.output.length+j.val]? = some q.pending[j.val].val) ∧
        (∀ a, a ≠ 612 → t.arrs a = s.arrs a) ∧
        ∀ r, r ≠ 618 → r ≠ 619 → t.regs r = s.regs r := by
    have same : q.pending = rest := by simp [q,pop,S,no]
    refine ⟨u,k,run,cost,capacity,by simp [u,outLen],?_,?_,fun _ _ => rfl,?_⟩
    · rw [State.setReg_regs_ne _ _ (by decide),tailAt,outLen,same,front,List.length_cons]
      dsimp [old]
      omega
    · intro j
      let k : Fin rest.length := Fin.cast (congrArg List.length same) j
      have eq : q.pending[j.val] = rest[k.val] := List.getElem_of_eq same j.isLt
      rw [State.setReg_arrs, outLen, eq]
      exact tailRead k
    · intro r h₁ _
      simp [u,h₁]
  by_cases isRoot : T.parent i = T.root
  · have same := congrArg Fin.val isRoot
    rw [ite_eq_left same] at atRoot
    exact noAppend (fun h => h.1 isRoot) (headMove.seq (.ite_true atRoot (by decide) (.skip u))) (by decide)
  · have diff : (T.parent i).val ≠ T.root.val := fun h => isRoot (Fin.ext h)
    rw [ite_eq_right diff] at atRoot
    by_cases isLeaf : degree T S (T.parent i) = 1
    · have leafAfter : Leaf T S (T.parent i) := ⟨isRoot,isLeaf⟩
      have same : q.pending = rest ++ [T.parent i] := by simp [q,pop,S,leafAfter]
      have newCap := (legal.pop T front live child).queue_capacity T
      change q.output.length + q.pending.length ≤ N at newCap
      rw [outLen,same,List.length_append,List.length_singleton] at newCap
      have free : tail < N := by dsimp [tail]; rw [front,List.length_cons]; omega
      have pointer : (Expr.reg 619).eval w u = some tail :=
        regRead (by simpa [u,tail,old] using tailAt) (free.trans nFit)
      let a := u.writeArr 612 tail (T.parent i).val
      let t := a.setReg 619 (tail+1)
      have write : Exec w (.write 612 (.reg 619) (.reg 613)) u a 3 :=
        .write pointer pa (capacity.symm ▸ free)
      have pointerA : (Expr.reg 619).eval w a = some tail := pointer
      have bump : Exec w (.assign 619 (.op .add (.reg 619) (.const 1))) a t 4 :=
        .assign ((eval_op pointerA (eval_const one)).trans (binop_add (by omega)))
      have oneWord : (Expr.op .eq (.read 610 (.reg 613)) (.const 1)).eval w u = some 1 := by
        rw [ite_eq_left isLeaf] at atOne
        exact atOne
      have run : Exec w advanceQueue s t 18 :=
        headMove.seq (.ite_false atRoot (.ite_true oneWord (by decide) (write.seq bump)))
      refine ⟨t,18,run,le_rfl,by simpa [t,a,u] using capacity,?_ ,?_,?_,?_,?_⟩
      · change old+1 = q.output.length
        exact outLen.symm
      · change tail+1 = q.output.length+q.pending.length
        rw [outLen,same,List.length_append,List.length_singleton]
        dsimp [tail]
        rw [front,List.length_cons]
        omega
      · intro j
        simp only [t,a,State.setReg_arrs,State.writeArr_arrs_self]
        rw [outLen]
        by_cases early : j.val < rest.length
        · let k : Fin rest.length := ⟨j.val,early⟩
          have value : q.pending[j.val] = rest[k.val] := by
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem j.isLt]
            exact (congrArg (fun l : List (Fin N) => l[j.val]?) same).trans (by
              rw [List.getElem?_append_left early,List.getElem?_eq_getElem early])
          have ne : tail ≠ old+1+j.val := by dsimp [tail]; rw [front,List.length_cons]; omega
          rw [List.getElem?_set_ne ne,value]
          exact tailRead k
        · have lens := congrArg List.length same
          rw [List.length_append,List.length_singleton] at lens
          have bound' : j.val < rest.length+1 := j.isLt.trans_le lens.le
          have last : j.val = rest.length := by omega
          have addr : old+1+j.val = tail := by dsimp [tail]; rw [front,List.length_cons]; omega
          have value : q.pending[j.val] = T.parent i := by
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem j.isLt]
            exact (congrArg (fun l : List (Fin N) => l[j.val]?) same).trans (by
              rw [List.getElem?_append_right (by omega),show j.val-rest.length = 0 by omega]
              rfl)
          rw [addr,List.getElem?_set_self (capacity.symm ▸ free),value]
      · intro j neq
        simp [t,a,u,neq]
      · intro j n₁ n₂
        simp [t,a,u,n₁,n₂]
    · have no : ¬ Leaf T S (T.parent i) := fun h => isLeaf h.2
      rw [ite_eq_right isLeaf] at atOne
      exact noAppend no (headMove.seq (.ite_false atRoot (.ite_false atOne (.skip u)))) (by decide)

end DFlat.Ram.Peel
