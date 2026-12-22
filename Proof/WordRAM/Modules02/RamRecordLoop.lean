import RamPattern
import RamAppend

/-! Collect fixed-width request records. A per-record program writes to
scratch, then the common append routine copies that record to array 450. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Simultaneous

structure RecordFrame (a : Arr) (s t : State) : Prop where
  arrs : ∀ j, j ≠ a → (j < 460 ∨ 463 < j) → t.arrs j = s.arrs j
  regs : ∀ j, j ≠ 94 → j ≠ 478 → j ≠ 479 → j ≠ 480 → t.regs j = s.regs j

/-- The collector itself changes only the output buffer and its cursors. -/
def RecordStable (I : State → Prop) : Prop :=
  ∀ s t, I s →
    (∀ j, j ≠ 450 → t.arrs j = s.arrs j) →
    (∀ j, j ≠ 136 → j ≠ 137 → j ≠ 481 → t.regs j = s.regs j) → I t

def recordProgram (a : Arr) (cmd : Cmd) : Cmd :=
  .seq (.alloc 450 (.op .mul (.const 38) (.reg 455)))
    (.seq (.assign 136 (.const 0))
      (.seq (.assign 481 (.const 0)) (forUp 481 (.reg 455) (.seq cmd (appendProgram a 450)))))

variable {M w C : ℕ} {q : Fin M → Request} {s : State} {I : State → Prop}
    {a : Arr} {cmd : Cmd}

theorem record_words {r : Request} (short : r.scope.length ≤ 18) (large : 18 < 2^w)
    (labels : ∀ j ∈ r.scope, j < 2^w) :
    ∀ x ∈ Pattern.encode r, x < 2^w := by
  intro x hx
  change x ∈ r.partition.val :: r.scope.length ::
    (r.scope.flatMap (fun j => [j, (r.want j).toNat]) ++ List.replicate (36-2*r.scope.length) 0) at hx
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_replicate] at hx
  rcases hx with rfl | rfl | ⟨j, hj, hx⟩ | ⟨_, eq⟩
  · have := r.partition.isLt
    omega
  · omega
  · simp only [List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact labels _ hj
    · exact (Bool.toNat_le _).trans_lt (by omega)
  · omega

private def recordsBefore (q : Fin M → Request) (i : ℕ) : List ℕ :=
  ((List.finRange M).take i).flatMap (fun a => Pattern.encode (q a))

private theorem records_succ (i : Fin M) :
    recordsBefore q (i.val+1) = recordsBefore q i.val ++ Pattern.encode (q i) := by
  have here : i.val < (List.finRange M).length := by simp
  have get : (List.finRange M)[i.val] = i := by rw [List.getElem_finRange]; rfl
  simp only [recordsBefore, List.take_succ_eq_append_getElem here, get, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem records_length (short : ∀ i, (q i).scope.length ≤ 18) {k : ℕ}
    (lk : k ≤ M) : (recordsBefore q k).length = 38*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let j : Fin M := ⟨k, lk⟩
    rw [records_succ j, List.length_append, Pattern.encode_length (short j), ih (by omega)]
    rfl

private theorem records_fields {t : State} (short : ∀ i, (q i).scope.length ≤ 18)
    (output : t.arrs 450 = recordsBefore q M) (i : Fin M) :
    Vote.Fields t (38*i.val) (q i) := by
  have emit : recordsBefore q M =
      recordsBefore q i.val ++ (Pattern.encode (q i) ++
        ((List.finRange M).drop (i.val+1)).flatMap (fun a => Pattern.encode (q a))) := by
    have lt : i.val < (List.finRange M).length := by simp
    have get : (List.finRange M)[i.val] = i := by rw [List.getElem_finRange]; rfl
    conv_lhs => simp only [recordsBefore, List.take_of_length_le (by simp : (List.finRange M).length ≤ M)]
    conv_lhs => rw [← List.take_append_drop i.val (List.finRange M)]
    rw [List.flatMap_append, List.drop_eq_getElem_cons lt, get, List.flatMap_cons]
    rfl
  have pre := records_length short (Nat.le_of_lt i.isLt)
  have lookup (j : ℕ) (hj : j < 38) :
      (t.arrs 450)[38*i.val+j]? = (Pattern.encode (q i))[j]? := by
    rw [output, emit, List.getElem?_append_right (by rw [pre]; omega),
      pre, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [Pattern.encode_length (short i)]; exact hj)]
  let z := t.setArr 450 (Pattern.encode (q i))
  have record : Pattern.FieldsAt 450 z 0 (q i) :=
    Pattern.encode_fields (by simp [z])
  obtain ⟨part, count, scope⟩ := record
  refine ⟨?_, ?_, ?_⟩
  · simpa [z] using (lookup 0 (by decide)).trans (by simpa [z] using part)
  · exact (lookup 1 (by decide)).trans (by simpa [z] using count)
  · intro j hj
    have labelCount := short i
    obtain ⟨label, want⟩ := scope j hj
    exact ⟨(lookup (2+2*j) (by omega)).trans (by simpa [z] using label),
      (lookup (3+2*j) (by omega)).trans (by simpa [z] using want)⟩

theorem ram_record_loop (q : Fin M → Request) (dest : 500 < a) (fit : 38*M+100 < 2^w)
    (order : s.regs 455 = M) (initial : I s) (stable : RecordStable I)
    (short : ∀ i, (q i).scope.length ≤ 18)
    (words : ∀ i x, x ∈ Pattern.encode (q i) → x < 2^w)
    (step : ∀ (i : Fin M) (s : State), I s → s.regs 481 = i.val →
      ∃ t k, Exec w cmd s t k ∧ k ≤ C ∧ I t ∧
        t.arrs a = Pattern.encode (q i) ∧ RecordFrame a s t) :
    ∃ t k, Exec w (recordProgram a cmd) s t k ∧ k ≤ (C+2000)*(M+1) ∧ I t ∧
      (t.arrs 450).length = 38*M ∧ (∀ i, Vote.Fields t (38*i.val) (q i)) ∧
      (∀ j, j ≠ 450 → j ≠ a → (j < 460 ∨ 463 < j) → t.arrs j = s.arrs j) ∧
      ∀ j, j ≠ 94 → j ≠ 136 → j ≠ 137 → j ≠ 478 → j ≠ 479 → j ≠ 480 → j ≠ 481 →
        t.regs j = s.regs j := by
  let AFrame (u : State) :=
    ∀ j, j ≠ 450 → j ≠ a → (j < 460 ∨ 463 < j) → u.arrs j = s.arrs j
  let RFrame (u : State) :=
    ∀ j, j ≠ 94 → j ≠ 136 → j ≠ 137 → j ≠ 478 → j ≠ 479 → j ≠ 480 → j ≠ 481 →
      u.regs j = s.regs j
  let Inv (i : ℕ) (u : State) :=
    I u ∧ u.regs 455 = M ∧ u.regs 481 = i ∧ u.regs 136 = 38*i ∧
    (u.arrs 450).length = 38*M ∧ (u.arrs 450).take (38*i) = recordsBefore q i ∧
    AFrame u ∧ RFrame u
  let allocated := s.setArr 450 (List.replicate (38*M) 0)
  let b := allocated.setReg 136 0
  let init := b.setReg 481 0
  have begin : Inv 0 init := by
    refine ⟨stable s init initial ?_ ?_, ?_, by simp [init], ?_, ?_, ?_, ?_, ?_⟩
    · intro j ne; simp [init,b,allocated,ne]
    · intro j n136 _ n481; simp [init,b,allocated,n136,n481]
    · simpa [init,b,allocated] using order
    · simp [init,b]
    · simp [init,b,allocated]
    · simp [recordsBefore]
    · intro j ne _ _; simp [init,b,allocated,ne]
    · intro j _ n136 _ _ _ _ n481; simp [init,b,allocated,n136,n481]
  have small : 38*M+2 < 2^w := by omega
  have limit : M < 2^w := by omega
  have test (i : ℕ) (_ : i ≤ M) (u : State) (h : Inv i u) :
      u.regs 481 = i ∧ (Expr.reg 455).eval w u = some M :=
    ⟨h.2.2.1, by simp [h.2.1, limit]⟩
  have body : ∀ i < M, ⦃Inv i⦄[w] (.seq cmd (appendProgram a 450))
      ⦃fun t => Inv (i+1) (t.setReg 481 (i+1)) ∧ t.regs 481 = i⦄ ≤ fun _ => C+1560 := by
    rintro i hi u ⟨start, count, cursor, used, cap, before, oldArrays, oldRegs⟩
    let j : Fin M := ⟨i,hi⟩
    obtain ⟨v, k, rec, cost, inv, record, frame⟩ := step j u start cursor
    have ne : a ≠ 450 := Nat.ne_of_gt ((by decide : 450 < 500).trans dest)
    have keep : v.arrs 450 = u.arrs 450 := frame.arrs 450 ne.symm (by decide)
    have usedV : v.regs 136 = 38*i := (frame.regs 136 (by decide) (by decide) (by decide) (by decide)).trans used
    have width : (v.arrs a).length = 38 := by rw [record, Pattern.encode_length (short j)]
    have room : v.regs 136 + (v.arrs a).length ≤ (v.arrs 450).length := by
      rw [usedV, width, keep, cap]; omega
    obtain ⟨t, aCost, append, tm, usedT, capT, after, keepT, regsT⟩ :=
      ram_append ne room (by rwa [keep, cap]) (fun x hx => words j x (record ▸ hx))
    rw [width] at tm usedT
    have sameReg (r : Reg) (h₉₄ : r ≠ 94) (h₁₃₆ : r ≠ 136) (h₁₃₇ : r ≠ 137)
        (h₄₇₈ : r ≠ 478) (h₄₇₉ : r ≠ 479) (h₄₈₀ : r ≠ 480) : t.regs r = u.regs r :=
      (regsT r h₁₃₆ h₁₃₇).trans (frame.regs r h₉₄ h₄₇₈ h₄₇₉ h₄₈₀)
    have outUsed : t.regs 136 = 38*(i+1) := usedT.trans (by rw [usedV, Nat.mul_succ])
    refine ⟨t, _, rec.seq append, by change k+aCost ≤ C+1560; omega,
      ⟨?_, ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine stable v _ inv keepT ?_
      intro r n136 n137 n481
      rw [State.setReg_regs_ne _ _ n481, regsT r n136 n137]
    · rw [State.setReg_regs_ne _ _ (by decide),
        sameReg 455 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact count
    · simpa using outUsed
    · rw [State.setReg_arrs, capT, keep, cap]
    · rw [State.setReg_arrs, ← outUsed, after, keep, usedV, before, record]
      exact (records_succ j).symm
    · intro r n450 na temp
      exact (keepT r n450).trans ((frame.arrs r na temp).trans (oldArrays r n450 na temp))
    · intro r n94 n136 n137 n478 n479 n480 n481
      rw [State.setReg_regs_ne _ _ n481, sameReg r n94 n136 n137 n478 n479 n480]
      exact oldRegs r n94 n136 n137 n478 n479 n480 n481
    · rw [sameReg 481 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact cursor
  obtain ⟨t, time, loop, timeBound, done, _, _, _, length, records, arrs, regs⟩ :=
    Triple.forUp_const Inv M (C+1560) (by omega) limit test body _ begin
  have readM : (Expr.reg 455).eval w s = some M := by simp [order, limit]
  have capacity := (eval_op (bop := .mul) (eval_const (show 38 < 2^w by omega)) readM).trans
    (checkWord_of_lt (show 38*M < 2^w by omega))
  have alloc : Exec w (.alloc 450 (.op .mul (.const 38) (.reg 455))) s allocated (3+38*M) := .alloc capacity
  have bootUsed : Exec w (.assign 136 (.const 0)) allocated b 2 := exec_setc (by omega)
  have bootCursor : Exec w (.assign 481 (.const 0)) b init 2 := exec_setc (by omega)
  have run : Exec w (recordProgram a cmd) s t _ := alloc.seq (bootUsed.seq (bootCursor.seq loop))
  have packed : t.arrs 450 = recordsBefore q M := by
    rw [← length, List.take_length] at records
    exact records
  have loopCost : time ≤ 3+M*(7+(C+1560)) := timeBound
  have combine : 38*M + M*(7+(C+1560)) ≤ M*(C+2000) := by
    rw [Nat.mul_comm 38 M, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨t, _, run, ?_, done, length, records_fields short packed, arrs, regs⟩
  rw [Nat.mul_succ, Nat.mul_comm (C+2000) M]
  omega

end DFlat.Ram.Physical
