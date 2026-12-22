import RamCompact

/-! Stable in-place filtering of fixed-width records. The write row is
never ahead of the read row. Even when both rows coincide, a word is
read before its destination cell can be overwritten. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

def keptRows {M : ℕ} (keep : Fin M → Bool) : List (Fin M) :=
  survivors keep

def FilterStable (I : State → Prop) : Prop :=
  ∀ s t, I s → t.arrs 450 = s.arrs 450 → t.arrs 451 = s.arrs 451 →
    t.regs 469 = s.regs 469 → I t

def FilterStableRows (I : State → Prop) : Prop :=
  ∀ s t, I s → t.arrs 400 = s.arrs 400 → t.arrs 450 = s.arrs 450 → t.arrs 451 = s.arrs 451 →
    t.regs 469 = s.regs 469 → I t

private def copyRowWord : Cmd :=
  .write 403 (.op .add (.reg 485) (.reg 486))
    (.read 403 (.op .add (.reg 484) (.reg 486)))

private def copyRow : Cmd :=
  .seq (.assign 484 (.op .mul (.const 40) (.reg 481)))
    (.seq (.assign 485 (.op .mul (.const 40) (.reg 483)))
      (.seq (.assign 486 (.const 0)) (forUp 486 (.const 40) copyRowWord)))

private def keepRow : Cmd :=
  .seq copyRow (.assign 483 (.op .add (.reg 483) (.const 1)))

private def filterStep (cmd : Cmd) : Cmd :=
  .seq cmd (.ite (.reg 482) keepRow .skip)

/-- Filter the 40-word rows in array 403 following the decision at register 482. -/
def filterProgram (cmd : Cmd) : Cmd :=
  .seq (.assign 483 (.const 0))
    (.seq (.assign 481 (.const 0))
      (.seq (forUp 481 (.reg 455) (filterStep cmd)) (.assign 455 (.reg 483))))

variable {M w C : ℕ} {s : State} {I : State → Prop} {cmd : Cmd}

private theorem readReg {t : State} {r x : ℕ} (eq : t.regs r = x) (fit : x < 2^w) :
    (Expr.reg r).eval w t = some x := by simp [eq, fit]

private theorem copy_row (i : Fin M) (d : ℕ) (left : d ≤ i.val)
    (src : Fin 40 → ℕ)
    (read : ∀ k : Fin 40, (s.arrs 403)[40*i.val+k.val]? = some (src k))
    (words : ∀ k, src k < 2^w) (cap : 40*M ≤ (s.arrs 403).length)
    (cursor : s.regs 481 = i.val) (dest : s.regs 483 = d) (fit : 40*M+100 < 2^w) :
    ∃ t time, Exec w copyRow s t time ∧ time ≤ 613 ∧
      (t.arrs 403).length = (s.arrs 403).length ∧
      (∀ k : Fin 40, (t.arrs 403)[40*d+k.val]? = some (src k)) ∧
      (∀ k, (k < 40*d ∨ 40*d+40 ≤ k) → (t.arrs 403)[k]? = (s.arrs 403)[k]?) ∧
      (∀ j, j ≠ 403 → t.arrs j = s.arrs j) ∧
      ∀ j, j ≠ 484 → j ≠ 485 → j ≠ 486 → t.regs j = s.regs j := by
  let P (k : ℕ) (u : State) :=
    u.regs 484 = 40*i.val ∧ u.regs 485 = 40*d ∧ u.regs 486 = k ∧
    (u.arrs 403).length = (s.arrs 403).length ∧
    (∀ j : Fin 40, j.val < k → (u.arrs 403)[40*d+j.val]? = some (src j)) ∧
    ∀ j, (j < 40*d ∨ 40*d+k ≤ j) → (u.arrs 403)[j]? = (s.arrs 403)[j]?
  let a := s.setReg 484 (40*i.val)
  let b := a.setReg 485 (40*d)
  let start := b.setReg 486 0
  have ready : P 0 start := by
    simp [P,start,b,a]
  have readI := readReg cursor (show i.val < 2^w by omega)
  have readD : (Expr.reg 483).eval w a = some d := readReg (by simpa [a] using dest) (by omega)
  have addrI := (eval_op (bop := .mul) (eval_const (show 40 < 2^w by omega)) readI).trans
    (checkWord_of_lt (show 40*i.val < 2^w by omega))
  have addrD := (eval_op (bop := .mul) (eval_const (show 40 < 2^w by omega)) readD).trans
    (checkWord_of_lt (show 40*d < 2^w by omega))
  have boot : Exec w (.assign 486 (.const 0)) b start 2 := exec_setc (by omega)
  have test (k : ℕ) (_ : k ≤ 40) (u : State) (h : P k u) :
      u.regs 486 = k ∧ (Expr.const 40).eval w u = some 40 :=
    ⟨h.2.2.1, eval_const (by omega)⟩
  have body : ∀ k < 40, ⦃P k⦄[w] copyRowWord
      ⦃fun t => P (k+1) (t.setReg 486 (k+1)) ∧ t.regs 486 = k⦄ ≤ fun _ => 8 := by
    rintro k hk u ⟨r, dAddr, ctr, size, copied, untouched⟩
    let j : Fin 40 := ⟨k, hk⟩
    have pos := readReg ctr (show k < 2^w by omega)
    have readAddr := (eval_op (bop := .add) (readReg r (show 40*i.val < 2^w by omega)) pos).trans
      (binop_add (show 40*i.val+k < 2^w by omega))
    have writeAddr := (eval_op (bop := .add) (readReg dAddr (show 40*d < 2^w by omega)) pos).trans
      (binop_add (show 40*d+k < 2^w by omega))
    have word : (u.arrs 403)[40*i.val+k]? = some (src j) :=
      (untouched _ (.inr (by omega))).trans (read j)
    have value := eval_read readAddr word (words j)
    have free : 40*d+k < (u.arrs 403).length := by omega
    let v := u.writeArr 403 (40*d+k) (src j)
    have run : Exec w copyRowWord u v 8 := Exec.write writeAddr value free
    refine ⟨v, 8, run, le_rfl, ⟨?_, ?_, by simp, ?_, ?_, ?_⟩, ctr⟩
    · simpa [v] using r
    · simpa [v] using dAddr
    · simpa [v] using size
    · intro l hl
      simp only [v, State.setReg_arrs, State.writeArr_arrs_self]
      by_cases old : l.val < k
      · rw [List.getElem?_set_ne (by omega : 40*d+k ≠ 40*d+l.val)]
        exact copied l old
      · have eq : l = j := Fin.ext (show l.val = j.val by dsimp [j]; omega)
        subst l
        exact List.getElem?_set_self free
    · intro l hl
      have ne : 40*d+k ≠ l := by
        rcases hl with low | high <;> omega
      simp only [v, State.setReg_arrs, State.writeArr_arrs_self, List.getElem?_set_ne ne]
      exact untouched l (hl.imp id (fun h => Nat.le_trans (by omega) h))
  obtain ⟨t, time, loop, cost, _, _, _, size, copied, untouched⟩ :=
    Triple.forUp_const P 40 8 (by omega) (by omega) test body _ ready
  have run : Exec w copyRow s t (4+(4+(2+time))) :=
    (Exec.assign addrI).seq ((Exec.assign addrD).seq (boot.seq loop))
  change time ≤ 603 at cost
  refine ⟨t, _, run, by omega, size, fun k => copied k k.isLt, untouched, ?_, ?_⟩
  · intro j ne
    apply run.arrs_eq_of_not_mem_writtenArrs
    simp [copyRow,copyRowWord,forUp,ne]
  · intro j h₁ h₂ h₃
    apply run.regs_eq_of_not_mem_writtenRegs
    simp [copyRow,copyRowWord,forUp,h₁,h₂,h₃]

theorem ram_filter_rows_frame (keep : Fin M → Bool) (row : Fin M → Fin 40 → ℕ)
    (count : s.regs 455 = M) (cap : 40*M ≤ (s.arrs 403).length)
    (input : ∀ i j, (s.arrs 403)[40*i.val+j.val]? = some (row i j))
    (words : ∀ i j, row i j < 2^w) (fit : 40*M+100 < 2^w)
    (initial : I s) (stable : FilterStableRows I)
    (step : ∀ (i : Fin M) (u : State), I u → u.regs 481 = i.val →
      (∀ j : Fin 40, (u.arrs 403)[40*i.val+j.val]? = some (row i j)) →
      ∃ k, Exec w cmd u (u.setReg 482 (keep i).toNat) k ∧ k ≤ C) :
    ∃ t time, Exec w (filterProgram cmd) s t time ∧ time ≤ (C+700)*(M+1) ∧ I t ∧
      t.regs 455 = (keptRows keep).length ∧
      (∀ (i : Fin (keptRows keep).length) (j : Fin 40),
        (t.arrs 403)[40*i.val+j.val]? = some (row (keptRows keep)[i.val] j)) ∧
      40*(keptRows keep).length ≤ (t.arrs 403).length ∧
      (∀ j, j ≠ 403 → t.arrs j = s.arrs j) ∧
      ∀ j, j ≠ 455 → (j < 481 ∨ 489 < j) → t.regs j = s.regs j := by
  let p := survivingPrefix keep
  let AFrame (u : State) := ∀ j, j ≠ 403 → u.arrs j = s.arrs j
  let RFrame (u : State) := ∀ j, j < 481 ∨ 489 < j → u.regs j = s.regs j
  let Inv (i : ℕ) (u : State) :=
    u.regs 481 = i ∧ u.regs 483 = (p i).length ∧ (u.arrs 403).length = (s.arrs 403).length ∧
    (∀ (k : ℕ) (x : Fin M), (p i)[k]? = some x → ∀ j : Fin 40,
      (u.arrs 403)[40*k+j.val]? = some (row x j)) ∧
    (∀ (x : Fin M), i ≤ x.val → ∀ j : Fin 40,
      (u.arrs 403)[40*x.val+j.val]? = some (row x j)) ∧ AFrame u ∧ RFrame u
  have valid (u : State) (a : AFrame u) (r : RFrame u) : I u :=
    stable s u initial (a 400 (by decide)) (a 450 (by decide)) (a 451 (by decide)) (r 469 (by decide))
  have outside (j : ℕ) (h : j < 481 ∨ 489 < j) (r : ℕ) (lower : 481 ≤ r) (upper : r ≤ 489) :
      j ≠ r := by
    rcases h with hl | hr
    · exact (hl.trans_le lower).ne
    · exact (upper.trans_lt hr).ne.symm
  let a := s.setReg 483 0
  let start := a.setReg 481 0
  have ready : Inv 0 start := by
    refine ⟨by simp [start], by simp [start,a,p,survivingPrefix], rfl, ?_,
      fun i _ j => input i j, fun _ _ => rfl, ?_⟩
    · simp [p,survivingPrefix]
    · intro j h
      simp [start,a,outside j h 481 (by decide) (by decide),
        outside j h 483 (by decide) (by decide)]
  have mFit : M < 2^w := by omega
  have test (i : ℕ) (_ : i ≤ M) (u : State) (h : Inv i u) :
      u.regs 481 = i ∧ (Expr.reg 455).eval w u = some M :=
    ⟨h.1, readReg ((h.2.2.2.2.2.2 455 (by decide)).trans count) mFit⟩
  have body : ∀ i < M, ⦃Inv i⦄[w] filterStep cmd
      ⦃fun t => Inv (i+1) (t.setReg 481 (i+1)) ∧ t.regs 481 = i⦄ ≤ fun _ => C+618 := by
    rintro i hi u ⟨cursor, dest, size, written, rest, arrays, regs⟩
    let x : Fin M := ⟨i,hi⟩
    let d := (p i).length
    have dLe : d ≤ i := survivingPrefix_length keep i
    let v := u.setReg 482 (keep x).toNat
    obtain ⟨k, decideRun, dk⟩ := step x u (valid u arrays regs) cursor (rest x le_rfl)
    have takeV : (Expr.reg 482).eval w v = some (keep x).toNat :=
      readReg (by simp [v]) ((Bool.toNat_le _).trans_lt (by omega))
    have kept := survivingPrefix_succ keep x
    change p (i+1) = p i ++ if keep x then [x] else [] at kept
    cases bit : keep x with
    | false =>
      have next : p (i+1) = p i := by simpa [bit] using kept
      rw [bit] at takeV
      have run : Exec w (filterStep cmd) u v (k+2) := decideRun.seq (.ite_false takeV (.skip v))
      refine ⟨v, _, run, by change k+2 ≤ C+618; omega,
        ⟨by simp, ?_, size, ?_, ?_, arrays, ?_⟩, ?_⟩
      · simpa [v,next] using dest
      · intro j y hj sub
        rw [next] at hj
        exact written j y hj sub
      · intro y hy j
        exact rest y (Nat.le_of_succ_le hy) j
      · intro r hr
        simpa [v,outside r hr 481 (by decide) (by decide),
          outside r hr 482 (by decide) (by decide)] using regs r hr
      · simpa [v] using cursor
    | true =>
      have next : p (i+1) = p i ++ [x] := by simpa [bit] using kept
      obtain ⟨z, c, copiedRun, cost, capZ, copied, untouched, arrZ, regsZ⟩ :=
        copy_row (w := w) (s := v) x d dLe (row x) (rest x le_rfl) (words x)
          (by simpa [v,size] using cap) (by simpa [v] using cursor)
          (by simpa [v,d] using dest) fit
      have destZ : z.regs 483 = d :=
        (regsZ 483 (by decide) (by decide) (by decide)).trans (by simpa [v,d] using dest)
      have inc : (Expr.op .add (.reg 483) (.const 1)).eval w z = some (d+1) :=
        (eval_op (readReg destZ (show d < 2^w by omega))
          (eval_const (show 1 < 2^w by omega))).trans (binop_add (by omega))
      let t := z.setReg 483 (d+1)
      rw [bit] at takeV
      have run : Exec w (filterStep cmd) u t (k+(1+(c+4))) :=
        decideRun.seq (.ite_true takeV (by decide) (copiedRun.seq (.assign (r := 483) inc)))
      refine ⟨t, _, run, by change k+(1+(c+4)) ≤ C+618; omega,
        ⟨by simp, ?_, capZ.trans size, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [t,next,d]
      · intro j y hj sub
        rw [next] at hj
        have limit := (List.getElem?_eq_some_iff.mp hj).choose
        simp only [List.length_append, List.length_singleton] at limit
        by_cases early : j < d
        · rw [List.getElem?_append_left early] at hj
          have address : 40*j+sub.val < 40*d := by omega
          rw [State.setReg_arrs, State.setReg_arrs, untouched _ (.inl address)]
          exact written j y hj sub
        · have eq : j = d := by omega
          subst j
          rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hj
          have same : x = y := by simpa using hj
          subst y
          exact copied sub
      · intro y hy j
        have after : 40*d+40 ≤ 40*y.val+j.val := by omega
        rw [State.setReg_arrs, State.setReg_arrs, untouched _ (.inr after)]
        exact rest y (Nat.le_of_succ_le hy) j
      · intro r ne
        exact (arrZ r ne).trans (arrays r ne)
      · intro r hr
        have rz := regsZ r (outside r hr 484 (by decide) (by decide))
          (outside r hr 485 (by decide) (by decide)) (outside r hr 486 (by decide) (by decide))
        have rv : v.regs r = s.regs r := by
          simpa [v,outside r hr 482 (by decide) (by decide)] using regs r hr
        rw [State.setReg_regs_ne _ _ (outside r hr 481 (by decide) (by decide))]
        simpa [t,outside r hr 483 (by decide) (by decide)] using rz.trans rv
      · change (z.setReg 483 (d+1)).regs 481 = i
        rw [State.setReg_regs_ne _ _ (by decide), regsZ 481 (by decide) (by decide) (by decide)]
        simpa [v] using cursor
  obtain ⟨u, time, loop, cost, _, keptCount, size, written, _, arrays, regs⟩ :=
    Triple.forUp_const Inv M (C+618) (by omega) mFit test body _ ready
  have finishCount : (Expr.reg 483).eval w u = some (p M).length :=
    readReg keptCount ((survivingPrefix_length keep M).trans_lt mFit)
  let t := u.setReg 455 (p M).length
  have bootDest : Exec w (.assign 483 (.const 0)) s a 2 := exec_setc (by omega)
  have bootSrc : Exec w (.assign 481 (.const 0)) a start 2 := exec_setc (by omega)
  have finish : Exec w (.assign 455 (.reg 483)) u t 2 := .assign finishCount
  have run : Exec w (filterProgram cmd) s t (2+(2+(time+2))) :=
    bootDest.seq (bootSrc.seq (loop.seq finish))
  have full : p M = keptRows keep := by
    simp [p,keptRows,survivingPrefix,survivors,List.take_of_length_le]
  have keptCap : 40*(keptRows keep).length ≤ (s.arrs 403).length := by
    rw [← full]
    exact (Nat.mul_le_mul_left _ (survivingPrefix_length keep M)).trans cap
  have regsT (j : ℕ) (ne : j ≠ 455) (h : j < 481 ∨ 489 < j) : t.regs j = s.regs j :=
    (State.setReg_regs_ne u _ ne).trans (regs j h)
  have loopCost : time ≤ 3+M*(7+(C+618)) := cost
  have timeBound : time ≤ 3+M*(C+700) :=
    loopCost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  refine ⟨t, _, run, ?_, ?_, by simp [t,full], ?_, ?_, arrays, regsT⟩
  · rw [Nat.mul_succ, Nat.mul_comm (C+700) M]
    omega
  · exact stable s t initial (arrays 400 (by decide)) (arrays 450 (by decide)) (arrays 451 (by decide))
      (regsT 469 (by decide) (by decide))
  · intro i j
    refine written i.val _ ?_ j
    rw [full, List.getElem?_eq_getElem i.isLt]
  · exact size.symm ▸ keptCap

theorem ram_filter_rows (keep : Fin M → Bool) (row : Fin M → Fin 40 → ℕ)
    (count : s.regs 455 = M) (cap : 40*M ≤ (s.arrs 403).length)
    (input : ∀ i j, (s.arrs 403)[40*i.val+j.val]? = some (row i j))
    (words : ∀ i j, row i j < 2^w) (fit : 40*M+100 < 2^w)
    (initial : I s) (stable : FilterStable I)
    (step : ∀ (i : Fin M) (u : State), I u → u.regs 481 = i.val →
      ∃ k, Exec w cmd u (u.setReg 482 (keep i).toNat) k ∧ k ≤ C) :
    ∃ t time, Exec w (filterProgram cmd) s t time ∧ time ≤ (C+700)*(M+1) ∧ I t ∧
      t.regs 455 = (keptRows keep).length ∧
      (∀ (i : Fin (keptRows keep).length) (j : Fin 40),
        (t.arrs 403)[40*i.val+j.val]? = some (row (keptRows keep)[i.val] j)) ∧
      40*(keptRows keep).length ≤ (t.arrs 403).length ∧
      (∀ j, j ≠ 403 → j ≠ 464 → t.arrs j = s.arrs j) ∧
      ∀ j, j ≠ 455 → (j < 481 ∨ 489 < j) → t.regs j = s.regs j := by
  obtain ⟨t,time,run,cost,inv,kept,data,capacity,arrays,regs⟩ :=
    ram_filter_rows_frame keep row count cap input words fit initial
      (fun s t h _ a b r => stable s t h a b r) (fun i u h cursor _ => step i u h cursor)
  exact ⟨t,time,run,cost,inv,kept,data,capacity,fun j ne _ => arrays j ne,regs⟩

end DFlat.Ram.Physical
