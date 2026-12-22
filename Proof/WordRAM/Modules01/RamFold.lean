import RamSweep

/-! A vertex sweep with state-dependent flags, output words, and count. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

structure FoldState (N : Nat) where
  used : Fin N → Bool
  output : List Nat
  count : Nat

def FoldState.empty (N : Nat) : FoldState N := ⟨fun _ => false, [], 0⟩

/-- Array 225 stores the flags, array `b` stores the output prefix, and
registers 136 and 138 store the prefix length and count. -/
def Rep (b : Arr) (s : State) {N : Nat} (x : FoldState N) : Prop :=
  (s.arrs 225).length = N ∧ (∀ i : Fin N, (s.arrs 225)[i.val]? = some (x.used i).toNat) ∧
    s.regs 136 = x.output.length ∧ (s.arrs b).take (s.regs 136) = x.output ∧ s.regs 138 = x.count

structure FoldStable (I : State → Prop) (b : Arr) : Prop extends SweepStable I b where
  counter : ∀ s v, I s → I (s.setReg 138 v)
  flags : ∀ s len, I s → I (s.setArr 225 (List.replicate len 0))

/-- Each iteration realizes the next abstract state. The count and the
number of output words can grow by at most one and `L`, respectively. -/
def FoldBody (w L C : Nat) (b : Arr) (body : Cmd) (I : State → Prop)
    {N : Nat} (q : Nat → FoldState N) : Prop :=
  ∀ (i : Fin N) (s : State), I s → s.regs 30 = N → s.regs 135 = i.val →
    (s.arrs b).length = L*N → Rep b s (q i.val) → (q i.val).count ≤ i.val →
    (q i.val).output.length ≤ L*i.val →
      ∃ t k, Exec w body s t k ∧ k ≤ C ∧ I t ∧ t.regs 30 = N ∧ t.regs 135 = i.val ∧
        (t.arrs b).length = L*N ∧ Rep b t (q (i.val+1)) ∧
        (q (i.val+1)).count ≤ (q i.val).count+1 ∧
        (q (i.val+1)).output.length ≤ (q i.val).output.length+L

def fold (L : Nat) (b : Arr) (body : Cmd) : Cmd :=
  .seq (.alloc 225 (.reg 30)) (.seq (.assign 138 (.const 0)) (sweep L b body))

theorem ram_fold {w L C N : Nat} {b : Arr} {body : Cmd} {I : State → Prop}
    {q : Nat → FoldState N} {s : State}
    (dest : 225 < b) (fit : L*N+L+N+20 < 2^w) (hI : I s) (order : s.regs 30 = N)
    (stable : FoldStable I b) (empty : q 0 = FoldState.empty N)
    (step : FoldBody w L C b body I q) :
    ∃ t k, Exec w (fold L b body) s t k ∧ k ≤ (L+C+30)*(N+1) ∧ I t ∧
      t.regs 30 = N ∧ t.regs 135 = N ∧ (t.arrs b).length = L*N ∧ Rep b t (q N) ∧
      (q N).count ≤ N ∧ (q N).output.length ≤ L*N := by
  let Inv (i : Nat) (t : State) : Prop :=
    I t ∧ t.regs 30 = N ∧ t.regs 135 = i ∧ (t.arrs b).length = L*N ∧ Rep b t (q i) ∧
      (q i).count ≤ i ∧ (q i).output.length ≤ L*i
  let flagged := s.setArr 225 (List.replicate N 0)
  let counted := flagged.setReg 138 0
  let allocated := counted.setArr b (List.replicate (L*N) 0)
  let first := allocated.setReg 135 0
  let initial := first.setReg 136 0
  have ne : (225 : Arr) ≠ b := Nat.ne_of_lt dest
  have start : Inv 0 initial := by
    have inv : I initial := stable.used first 0 (stable.cursor allocated 0
      (stable.alloc counted (L*N) (stable.counter flagged 0 (stable.flags s N hI))))
    have flags : initial.arrs 225 = List.replicate N 0 := by
      simp [initial, first, allocated, counted, flagged, ne]
    have initRep : Rep b initial (FoldState.empty N) := by
      refine ⟨by simp [flags], ?_, ?_, ?_, ?_⟩
      · intro i
        simp [flags, i.isLt, FoldState.empty]
      · simp [initial, FoldState.empty]
      · simp [initial, FoldState.empty]
      · simp [initial, first, allocated, counted, FoldState.empty]
    refine ⟨inv,?_,rfl,?_,?_,?_,?_⟩
    · simp [initial, first, allocated, counted, flagged, order]
    · simp [initial, first, allocated]
    · simpa only [empty] using initRep
    · simp [empty, FoldState.empty]
    · simp [empty, FoldState.empty]
  have bound : N < 2^w := by omega
  have test (i : Nat) (_ : i ≤ N) (t : State) (h : Inv i t) :
      t.regs 135 = i ∧ (Expr.reg 30).eval w t = some N := by
    exact ⟨h.2.2.1, by simp [h.2.1, checkWord_of_lt bound]⟩
  have loopBody : ∀ i < N, ⦃Inv i⦄[w] body
      ⦃fun t => Inv (i+1) (t.setReg 135 (i+1)) ∧ t.regs 135 = i⦄ ≤ fun _ => C := by
    rintro i hi u ⟨input, vertices, cursor, capacity, rep, count, length⟩
    obtain ⟨t,k,run,cost,next,vertices',cursor',capacity',rep',count',length'⟩ :=
      step ⟨i,hi⟩ u input vertices cursor capacity rep count length
    refine ⟨t,k,run,cost,⟨stable.cursor _ _ next,?_,rfl,?_,?_,?_,?_⟩,cursor'⟩
    · simpa using vertices'
    · simpa using capacity'
    · simpa [Rep] using rep'
    · exact count'.trans (Nat.add_le_add_right count 1)
    · rw [Nat.mul_succ]
      exact length'.trans (Nat.add_le_add_right length L)
  obtain ⟨t,k,loop,time,done⟩ :=
    Triple.forUp_const Inv N C (by omega) bound test loopBody _ start
  have readN : (Expr.reg 30).eval w s = some N := by simp [order, checkWord_of_lt bound]
  have setFlags : Exec w (.alloc 225 (.reg 30)) s flagged (1+N) := .alloc readN
  have setCount : Exec w (.assign 138 (.const 0)) flagged counted 2 := exec_setc (by omega)
  have readN' : (Expr.reg 30).eval w counted = some N := by
    simp [counted, flagged, order, checkWord_of_lt bound]
  have cap : (Expr.op .mul (.const L) (.reg 30)).eval w counted = some (L*N) :=
    (eval_op (eval_const (by omega)) readN').trans (checkWord_of_lt (by omega))
  have allocate : Exec w (.alloc b (.op .mul (.const L) (.reg 30))) counted allocated (3+L*N) :=
    .alloc cap
  have setFirst : Exec w (.assign 135 (.const 0)) allocated first 2 := exec_setc (by omega)
  have setUsed : Exec w (.assign 136 (.const 0)) first initial 2 := exec_setc (by omega)
  refine ⟨t,_,setFlags.seq (setCount.seq (allocate.seq (setFirst.seq (setUsed.seq loop)))),?_,done⟩
  change k ≤ 3 + N*(7+C) at time
  rw [Nat.mul_add, Nat.mul_comm N C] at time
  rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul]
  omega

end DFlat.Ram.Physical
