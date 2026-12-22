import RamListProbe

/-! Compile a plan for a list of words into an allocation and a sequence
of writes. Each output expression reads only arrays below the destination. -/

namespace DFlat.Ram.Probe
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

private def readBound : Expr → ℕ
  | .const _ | .reg _ => 0
  | .read a idx => max (a + 1) (readBound idx)
  | .readMin a idx cap => max (a + 1) (max (readBound idx) (readBound cap))
  | .len a => a + 1
  | .op _ x y => max (readBound x) (readBound y)

private theorem eval_preserved {w : ℕ} {s t : State} {a : Arr}
    (regs : t.regs = s.regs) (keep : ∀ j < a, t.arrs j = s.arrs j)
    (e : Expr) (bound : readBound e ≤ a) : e.eval w t = e.eval w s := by
  induction e with
  | const _ => rfl
  | reg _ => simp only [Expr.eval, regs]
  | len j =>
    simp only [readBound] at bound
    simp only [Expr.eval, keep j (Nat.lt_of_succ_le bound)]
  | read j idx ih =>
    simp only [readBound, max_le_iff] at bound
    simp only [Expr.eval, ih bound.2, keep j (Nat.lt_of_succ_le bound.1)]
  | readMin j idx cap ihi ihc =>
    simp only [readBound, max_le_iff] at bound
    simp only [Expr.eval, ihi bound.2.1, ihc bound.2.2, keep j (Nat.lt_of_succ_le bound.1)]
  | op _ x y ihx ihy =>
    simp only [readBound, max_le_iff] at bound
    simp only [Expr.eval, ihx bound.1, ihy bound.2]

private def writeBlock (a : Arr) (j : ℕ) : List Expr → Cmd
  | [] => .skip
  | e :: es => .seq (.write a (.const j) e) (writeBlock a (j + 1) es)

private def writeCost (es : List Expr) : ℕ :=
  (es.map (fun e => e.cost + 2)).sum + 1

private def blockReadBound (es : List Expr) : ℕ :=
  es.foldr (fun e b => max (readBound e) b) 0

private theorem writeBlock_spec {w : ℕ} {base s : State} {a : Arr}
    {es : List Expr} {xs pre : List ℕ}
    (values : List.Forall₂ (fun e x => e.eval w base = some x) es xs)
    (bound : blockReadBound es ≤ a)
    (space : s.arrs a = pre ++ List.replicate es.length 0)
    (fits : pre.length + es.length < 2^w)
    (regs : s.regs = base.regs) (keep : ∀ j < a, s.arrs j = base.arrs j) :
    ∃ t, Exec w (writeBlock a pre.length es) s t (writeCost es) ∧
      t.arrs a = pre ++ xs ∧ t.regs = s.regs ∧
      ∀ j, j ≠ a → t.arrs j = s.arrs j := by
  induction values generalizing s pre with
  | nil => exact ⟨s, Exec.skip _, space, rfl, fun _ _ => rfl⟩
  | @cons e x es xs ev rest ih =>
    have safe : readBound e ≤ a ∧ blockReadBound es ≤ a := max_le_iff.mp bound
    have index : pre.length < 2^w := by omega
    have room : pre.length < (s.arrs a).length := by simp [space]
    have value : e.eval w s = some x := (eval_preserved regs keep e safe.1).trans ev
    let next := s.writeArr a pre.length x
    have after : next.arrs a = (pre ++ [x]) ++ List.replicate es.length 0 := by
      rw [State.writeArr_arrs_self, space, List.set_append_right _ _ le_rfl]
      simp [List.replicate_succ, List.append_assoc]
    have nextRegs : next.regs = s.regs := rfl
    have nextKeep (j : Arr) (ne : j ≠ a) : next.arrs j = s.arrs j :=
      State.writeArr_arrs_ne _ _ _ ne
    obtain ⟨t, run, out, r, k⟩ := ih safe.2 after (by simpa [Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using fits) (nextRegs.trans regs)
      (fun j lt => (nextKeep j (Nat.ne_of_lt lt)).trans (keep j lt))
    have write := Exec.write (a := a) (eval_const index) value room
    have tail : Exec w (writeBlock a (pre.length + 1) es) next t (writeCost es) := by
      simpa using run
    refine ⟨t, ?_, ?_, r.trans nextRegs, fun j ne => (k j ne).trans (nextKeep j ne)⟩
    · have seq := write.seq tail
      simp only [writeCost, Expr.cost_const, List.map_cons, List.sum_cons] at seq ⊢
      have cost : (e.cost + 2) + (es.map (fun e => e.cost + 2)).sum + 1 =
           1 + e.cost + 1 + ((es.map (fun e => e.cost + 2)).sum + 1) := by omega
      rw [cost]
      exact seq
    · simpa [List.append_assoc] using out

variable {ι : Type} {M : Model ι} {P : ι → Prop} {v : ι → List ℕ}

/-- The output array address, output length, and running time have bounds
fixed by the plan. No register or other array is changed. -/
theorem Block.emit (p : Block M P v) :
    ∃ A L C : ℕ, ∀ a : Arr, A ≤ a → ∃ cmd : Cmd,
      ∀ i, P i → L < 2^(M.w i) → ∃ t k,
        Exec (M.w i) cmd (M.s i) t k ∧ k ≤ C ∧ t.arrs a = v i ∧
          (v i).length ≤ L ∧ t.regs = (M.s i).regs ∧
          ∀ j, j ≠ a → t.arrs j = (M.s i).arrs j := by
  unfold Block at p
  induction p with
  | leaf es ok =>
    refine ⟨blockReadBound es, es.length, 1 + es.length + writeCost es, fun a bound =>
      ⟨.seq (.alloc a (.const es.length)) (writeBlock a 0 es), ?_⟩⟩
    intro i hi fits
    let base := M.s i
    let start := base.setArr a (List.replicate es.length 0)
    have alloc := Exec.alloc (a := a) (s := base) (eval_const fits)
    have values := ok i hi
    have data : start.arrs a = [] ++ List.replicate es.length 0 := by simp [start]
    have keep (j : Arr) (ne : j ≠ a) : start.arrs j = base.arrs j := by simp [start, ne]
    obtain ⟨t, run, out, reg, other⟩ := writeBlock_spec values bound data
      (by simpa using fits) rfl (fun j lt => keep j (Nat.ne_of_lt lt))
    exact ⟨t, _, alloc.seq run, le_rfl, out, values.length_eq.symm.le,
      reg, fun j ne => (other j ne).trans (keep j ne)⟩
  | test e u ok _ _ ihZero ihNonzero =>
    obtain ⟨az, lz, cz, zero⟩ := ihZero
    obtain ⟨an, ln, cn, nonzero⟩ := ihNonzero
    refine ⟨max az an, max lz ln, e.cost + max cz cn, ?_⟩
    intro a ha
    obtain ⟨z, runZero⟩ := zero a ((le_max_left _ _).trans ha)
    obtain ⟨nz, runNonzero⟩ := nonzero a ((le_max_right _ _).trans ha)
    refine ⟨.ite e nz z, ?_⟩
    intro i hi fits
    have ev := ok i hi
    by_cases h : u i = 0
    · obtain ⟨t, k, run, cost, out, len, regs, keep⟩ :=
        runZero i ⟨hi, h⟩ ((le_max_left _ _).trans_lt fits)
      rw [h] at ev
      exact ⟨t, _, Exec.ite_false ev run, Nat.add_le_add_left (cost.trans (le_max_left _ _)) _,
        out, len.trans (le_max_left _ _), regs, keep⟩
    · obtain ⟨t, k, run, cost, out, len, regs, keep⟩ :=
        runNonzero i ⟨hi, h⟩ ((le_max_right _ _).trans_lt fits)
      exact ⟨t, _, Exec.ite_true ev h run, Nat.add_le_add_left (cost.trans (le_max_right _ _)) _,
        out, len.trans (le_max_right _ _), regs, keep⟩

end DFlat.Ram.Probe
