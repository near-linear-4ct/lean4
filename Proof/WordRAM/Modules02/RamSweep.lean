import RamReduction
import GraphMinor.Compute.Logic

/-! Sweep the vertices in order and append each vertex's output into a
single preallocated word array. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

/-- Register 30 holds the order, register 135 the current vertex, and
register 136 the number of words written so far. -/
def sweep (L : Nat) (b : Arr) (body : Cmd) : Cmd :=
  .seq (.alloc b (.op .mul (.const L) (.reg 30)))
    (.seq (.assign 135 (.const 0))
      (.seq (.assign 136 (.const 0)) (forUp 135 (.reg 30) body)))

/-- The sweep's allocation and cursor assignments preserve the input invariant. -/
structure SweepStable (I : State → Prop) (b : Arr) : Prop where
  cursor : ∀ s v, I s → I (s.setReg 135 v)
  used : ∀ s v, I s → I (s.setReg 136 v)
  alloc : ∀ s len, I s → I (s.setArr b (List.replicate len 0))

/-- One iteration appends the words for its vertex and preserves the
capacity, input invariant, vertex count, and vertex index. -/
def SweepBody (w L C : Nat) (b : Arr) (body : Cmd) (I : State → Prop)
    {N : Nat} (stream : Fin N → List Nat) : Prop :=
  ∀ (i : Fin N) (s : State), I s → s.regs 30 = N → s.regs 135 = i.val →
    s.regs 136 ≤ L * i.val → (s.arrs b).length = L * N →
      ∃ t k, Exec w body s t k ∧ k ≤ C ∧ I t ∧ t.regs 30 = N ∧ t.regs 135 = i.val ∧
        t.regs 136 = s.regs 136 + (stream i).length ∧ (t.arrs b).length = L * N ∧
        (t.arrs b).take (t.regs 136) = (s.arrs b).take (s.regs 136) ++ stream i

theorem ram_sweep {w L C N : Nat} {b : Arr} {body : Cmd} {I : State → Prop}
    {stream : Fin N → List Nat} {s : State}
    (fit : L*N+L+N+10 < 2^w) (hI : I s) (order : s.regs 30 = N)
    (stable : SweepStable I b) (chunk : ∀ i, (stream i).length ≤ L)
    (step : SweepBody w L C b body I stream) :
    ∃ t k, Exec w (sweep L b body) s t k ∧ k ≤ (L+C+30)*(N+1) ∧ I t ∧
      t.regs 30 = N ∧ t.regs 136 = ((List.finRange N).flatMap stream).length ∧
      (t.arrs b).take (t.regs 136) = (List.finRange N).flatMap stream := by
  let pref (i : Nat) := ((List.finRange N).take i).flatMap stream
  let Inv (i : Nat) (t : State) : Prop :=
    I t ∧ t.regs 30 = N ∧ t.regs 135 = i ∧ t.regs 136 ≤ L*i ∧
      (t.arrs b).length = L*N ∧ t.regs 136 = (pref i).length ∧
      (t.arrs b).take (t.regs 136) = pref i
  let allocated := s.setArr b (List.replicate (L*N) 0)
  let first := allocated.setReg 135 0
  let initial := first.setReg 136 0
  have start : Inv 0 initial := by
    refine ⟨stable.used _ _ (stable.cursor _ _ (stable.alloc _ _ hI)), ?_⟩
    simp [initial, first, allocated, order, pref]
  have bound : N < 2^w := by omega
  have test (i : Nat) (_ : i ≤ N) (t : State) (h : Inv i t) :
      t.regs 135 = i ∧ (Expr.reg 30).eval w t = some N := by
    exact ⟨h.2.2.1, by simp [h.2.1, checkWord_of_lt bound]⟩
  have loopBody : ∀ i < N, ⦃Inv i⦄[w] body
      ⦃fun t => Inv (i+1) (t.setReg 135 (i+1)) ∧ t.regs 135 = i⦄ ≤ fun _ => C := by
    rintro i hi u ⟨input, count, cursor, used, capacity, length, before⟩
    let v : Fin N := ⟨i,hi⟩
    obtain ⟨t,k,run,cost,next,count',cursor',used',capacity',after⟩ :=
      step v u input count cursor used capacity
    have append : pref (i+1) = pref i ++ stream v := by
      have within : i < (List.finRange N).length := by simpa using hi
      simp only [pref, List.take_succ_eq_append_getElem within, List.flatMap_append,
        List.getElem_finRange, List.flatMap_cons, List.flatMap_nil, List.append_nil, v]
      exact congrArg (fun x : Fin N => pref i ++ stream x) (Fin.ext rfl)
    have usedBound : t.regs 136 ≤ L*(i+1) := by
      rw [used', Nat.mul_succ]
      exact Nat.add_le_add used (chunk v)
    have exactLength : t.regs 136 = (pref (i+1)).length := by
      rw [used', append, List.length_append, length]
    have exactPrefix : (t.arrs b).take (t.regs 136) = pref (i+1) := by
      rw [after, before, append]
    refine ⟨t,k,run,cost,⟨stable.cursor _ _ next,?_,rfl,?_,?_,?_,?_⟩,cursor'⟩
    · simpa using count'
    · simpa using usedBound
    · simpa using capacity'
    · simpa using exactLength
    · simpa using exactPrefix
  obtain ⟨t,k,loop,time,done⟩ :=
    Triple.forUp_const Inv N C (by omega) bound test loopBody _ start
  have readN : (Expr.reg 30).eval w s = some N := by simp [order, checkWord_of_lt bound]
  have cap : (Expr.op .mul (.const L) (.reg 30)).eval w s = some (L*N) :=
    (eval_op (eval_const (by omega)) readN).trans (checkWord_of_lt (by omega))
  have allocate : Exec w (.alloc b (.op .mul (.const L) (.reg 30))) s allocated (3+L*N) :=
    .alloc cap
  have setFirst : Exec w (.assign 135 (.const 0)) allocated first 2 := exec_setc (by omega)
  have setUsed : Exec w (.assign 136 (.const 0)) first initial 2 := exec_setc (by omega)
  have full : pref N = (List.finRange N).flatMap stream := by
    simp [pref, List.take_of_length_le]
  obtain ⟨inv,vertices,_,_,_,written,words⟩ := done
  refine ⟨t,_,allocate.seq (setFirst.seq (setUsed.seq loop)),?_,inv,vertices,
    written.trans (congrArg List.length full),words.trans full⟩
  change k ≤ 3 + N*(7+C) at time
  rw [Nat.mul_add, Nat.mul_comm N C] at time
  rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul]
  omega

end DFlat.Ram.Physical
