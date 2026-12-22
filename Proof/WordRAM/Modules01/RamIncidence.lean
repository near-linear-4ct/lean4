import RamIncidenceChain
import GraphMinor.Compute.PlanarityRamSolveList

/-! Read each request's scope and prepend its bounded set of incidences
to the corresponding vertex chains. No per-partition duplication is needed. -/

namespace DFlat.Ram.Incidence
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Simultaneous

private def scopeCount : Expr := .read 450 (.op .add (.reg 457) (.const 1))

private def scopeLabel : Expr :=
  .read 450 (.op .add (.reg 457) (.op .add (.const 2) (.op .mul (.const 2) (.reg 458))))

private def linkRequest : Cmd :=
  .seq (.assign 460 scopeLabel)
    (.seq (.assign 461 (.op .add (.reg 459) (.reg 458)))
      (.seq (.write 453 (.reg 461) (.read 452 (.reg 460)))
        (.seq (.write 454 (.reg 461) (.reg 456))
          (.write 452 (.reg 460) (.op .add (.reg 461) (.const 1))))))

private def scanRequest : Cmd :=
  .seq (.assign 457 (.op .mul (.const 38) (.reg 456)))
    (.seq (.assign 459 (.op .mul (.const 18) (.reg 456)))
      (.seq (.assign 458 (.const 0)) (forUp 458 scopeCount linkRequest)))

private def capacity : Expr := .op .mul (.const 18) (.reg 455)

/-- Register 455 gives the request count, and register 30 the number of labels. -/
def incidenceProgram : Cmd :=
  .seq (.alloc 452 (.reg 30))
    (.seq (.alloc 453 capacity)
      (.seq (.alloc 454 capacity)
        (.seq (.assign 456 (.const 0)) (forUp 456 (.reg 455) scanRequest))))

variable {N M w : ℕ} {q : Fin M → Request} {s : State}

private def processed (q : Fin M → Request) (i j : ℕ) : List (Fin M) :=
  Simultaneous.incident q j ((List.finRange M).take i)

private def partialIndex (q : Fin M → Request) (i : Fin M) (k j : ℕ) : List (Fin M) :=
  if j ∈ (q i).scope.take k then i :: processed q i.val j else processed q i.val j

private theorem not_mem_before {xs : List ℕ} (nd : xs.Nodup) {k : ℕ} (lt : k < xs.length) :
    xs[k] ∉ xs.take k := by
  have before := (List.take_sublist (k+1) xs).nodup nd
  rw [List.take_succ_eq_append_getElem lt] at before
  intro mem
  exact (List.nodup_append.mp before).2.2 _ mem _ List.mem_cons_self rfl

private theorem partial_succ (i : Fin M) (nd : (q i).scope.Nodup) {k : ℕ}
    (lt : k < (q i).scope.length) (j : ℕ) :
    (if j = (q i).scope[k] then i :: partialIndex q i k j else partialIndex q i k j) =
      partialIndex q i (k+1) j := by
  simp only [partialIndex, List.take_succ_eq_append_getElem lt, List.mem_append, List.mem_singleton]
  by_cases eq : j = (q i).scope[k]
  · subst j
    simp [not_mem_before nd lt]
  · simp [eq]

private theorem partial_done (i : Fin M) (j : ℕ) :
    (partialIndex q i (q i).scope.length j).Perm (processed q (i.val+1) j) := by
  have hi : i.val < (List.finRange M).length := by simp
  have get : (List.finRange M)[i.val] = i := by rw [List.getElem_finRange]; rfl
  simp only [partialIndex, List.take_length, processed, List.take_succ_eq_append_getElem hi, get,
    Simultaneous.incident, List.filter_append]
  by_cases h : j ∈ (q i).scope
  · simpa [h, processed, Simultaneous.incident, List.contains_iff_mem] using
      (List.perm_append_comm : ([i] ++ processed q i.val j).Perm (processed q i.val j ++ [i]))
  · simp [h]

private structure Outer (q : Fin M → Request) (N i : ℕ) (s : State) : Prop where
  order : s.regs 30 = N
  count : s.regs 455 = M
  cursor : s.regs 456 = i
  input : ∀ j : Fin M, Vote.Fields s (38*j.val) (q j)
  tables : Tables s N M (18*i) (fun j => processed q i j.val)

private structure Inner (q : Fin M → Request) (N : ℕ) (i : Fin M)
    (input : List ℕ) (k : ℕ) (s : State) : Prop where
  record : s.regs 456 = i.val
  addr : s.regs 457 = 38*i.val
  slot : s.regs 459 = 18*i.val
  cursor : s.regs 458 = k
  data : s.arrs 450 = input
  tables : Tables s N M (18*i.val+k) (fun j => partialIndex q i k j.val)

private theorem readReg {u : State} {r x : ℕ} (eq : u.regs r = x) (fit : x < 2^w) :
    (Expr.reg r).eval w u = some x := by simp [eq, fit]

private theorem input_eq {t : State} {i : Fin M} (fields : Vote.Fields s (38*i.val) (q i))
    (same : t.arrs 450 = s.arrs 450) : Vote.Fields t (38*i.val) (q i) := by
  simpa only [Vote.Fields, same] using fields

private theorem link_step (i : Fin M) {k : ℕ} {input : List ℕ}
    (h : Inner q N i input k s) (field : Vote.Fields s (38*i.val) (q i))
    (lt : k < (q i).scope.length) (short : (q i).scope.length ≤ 18)
    (nd : (q i).scope.Nodup) (labels : ∀ j ∈ (q i).scope, j < N)
    (fit : N+38*M+50 < 2^w) :
    ∃ t time, Exec w linkRequest s t time ∧ time ≤ 25 ∧
      Inner q N i input (k+1) (t.setReg 458 (k+1)) ∧ t.regs 458 = k := by
  let j : Fin N := ⟨(q i).scope[k], labels _ (List.getElem_mem lt)⟩
  let slot := 18*i.val+k
  have slotRoom : slot < 18*M := by dsimp [slot]; omega
  have slotFit : slot+1 < 2^w := by omega
  have valueFit : j.val < 2^w := j.isLt.trans (by omega)
  have index := readReg h.cursor (show k < 2^w by omega)
  have base := readReg h.addr (show 38*i.val < 2^w by omega)
  have two := eval_const (s := s) (show 2 < 2^w by omega)
  have scale := (eval_op (bop := .mul) two index).trans (checkWord_of_lt (show 2*k < 2^w by omega))
  have pair := (eval_op (bop := .add) two scale).trans (binop_add (show 2+2*k < 2^w by omega))
  have address := (eval_op (bop := .add) base pair).trans
    (binop_add (show 38*i.val+(2+2*k) < 2^w by omega))
  have labelRead : scopeLabel.eval w s = some j.val :=
    eval_read address (field.2.2 k lt).1 valueFit
  let a := s.setReg 460 j.val
  have slotBase : (Expr.reg 459).eval w a = some (18*i.val) :=
    readReg (by simpa [a] using h.slot) (by omega)
  have slotIndex : (Expr.reg 458).eval w a = some k := readReg (by simpa [a] using h.cursor) (by omega)
  have slotRead := (eval_op (bop := .add) slotBase slotIndex).trans
    (binop_add (show slot < 2^w by omega))
  let b := a.setReg 461 slot
  have atSlot := readReg (u := b) (r := 461) (x := slot) (by simp [b]) (show slot < 2^w by omega)
  have atLabel := readReg (u := b) (r := 460) (x := j.val) (by simp [b,a]) valueFit
  obtain ⟨head, ids, reads, chain, _⟩ := h.tables.index j
  have headFit : head < 2^w := chain.head_le.trans_lt (by omega)
  have headRead := eval_read atLabel reads headFit
  let c := b.writeArr 453 slot head
  let d := c.writeArr 454 slot i.val
  let t := d.writeArr 452 j.val (slot+1)
  have writeLink : Exec w (.write 453 (.reg 461) (.read 452 (.reg 460))) b c 4 :=
    .write atSlot headRead (show slot < (s.arrs 453).length from h.tables.links.symm ▸ slotRoom)
  have atRecord : (Expr.reg 456).eval w c = some i.val :=
    readReg (by simpa [c,b,a] using h.record) (by omega)
  have slotC : (Expr.reg 461).eval w c = some slot := atSlot
  have writeRecord : Exec w (.write 454 (.reg 461) (.reg 456)) c d 3 :=
    .write slotC atRecord (by simpa [c,b,a,h.tables.records] using slotRoom)
  have slotD : (Expr.reg 461).eval w d = some slot := atSlot
  have labelD : (Expr.reg 460).eval w d = some j.val := atLabel
  have pointer := (eval_op (bop := .add) slotD (eval_const (by omega))).trans (binop_add slotFit)
  have writeHead : Exec w (.write 452 (.reg 460) (.op .add (.reg 461) (.const 1))) d t 5 :=
    .write labelD pointer (by simp [d,c,b,a,h.tables.heads])
  have pushed : Tables t N M (slot+1)
      (fun x => if x = j then i :: partialIndex q i k x.val else partialIndex q i k x.val) := by
    exact (h.tables.of_arrs_eq (t := b) rfl rfl rfl).push slotRoom j i reads
  have table : Tables t N M (18*i.val+(k+1)) (fun x => partialIndex q i (k+1) x.val) :=
    pushed.congr le_rfl (fun x => List.Perm.of_eq (by
      simpa [j, Fin.ext_iff] using partial_succ i nd lt x.val))
  exact ⟨t,25,(Exec.assign labelRead).seq ((Exec.assign slotRead).seq
    (writeLink.seq (writeRecord.seq writeHead))), le_rfl,
    ⟨by simpa [t,d,c,b,a] using h.record, by simpa [t,d,c,b,a] using h.addr,
      by simpa [t,d,c,b,a] using h.slot, by simp, by simpa [t,d,c,b,a] using h.data,
      table.of_arrs_eq rfl rfl rfl⟩,
    by simpa [t,d,c,b,a] using h.cursor⟩

private theorem scan_request (i : Fin M) (h : Outer q N i.val s)
    (short : (q i).scope.length ≤ 18) (nd : (q i).scope.Nodup)
    (labels : ∀ j ∈ (q i).scope, j < N) (fit : N+38*M+50 < 2^w) :
    ∃ t time, Exec w scanRequest s t time ∧ time ≤ 646 ∧
      Outer q N (i.val+1) (t.setReg 456 (i.val+1)) ∧ t.regs 456 = i.val := by
  let a := s.setReg 457 (38*i.val)
  let b := a.setReg 459 (18*i.val)
  let init := b.setReg 458 0
  have readI := readReg h.cursor (show i.val < 2^w by omega)
  have readIA : (Expr.reg 456).eval w a = some i.val := by simpa [a,Expr.eval] using readI
  have readAddr := (eval_op (bop := .mul) (eval_const (show 38 < 2^w by omega)) readI).trans
    (checkWord_of_lt (show 38*i.val < 2^w by omega))
  have readSlot := (eval_op (bop := .mul) (eval_const (show 18 < 2^w by omega)) readIA).trans
    (checkWord_of_lt (show 18*i.val < 2^w by omega))
  have boot : Exec w (.assign 458 (.const 0)) b init 2 := exec_setc (by omega)
  have start : Inner q N i (s.arrs 450) 0 init := by
    exact ⟨by simpa [init,b,a] using h.cursor, by simp [init,b,a], by simp [init,b],
      by simp [init], rfl,
      by simpa [partialIndex] using h.tables.of_arrs_eq (t := init) rfl rfl rfl⟩
  have test (k : ℕ) (_ : k ≤ (q i).scope.length) (u : State)
      (atK : Inner q N i (s.arrs 450) k u) :
      u.regs 458 = k ∧ scopeCount.eval w u = some (q i).scope.length := by
    have base := readReg atK.addr (show 38*i.val < 2^w by omega)
    have address := (eval_op (bop := .add) base (eval_const (show 1 < 2^w by omega))).trans
      (binop_add (show 38*i.val+1 < 2^w by omega))
    exact ⟨atK.cursor, eval_read address (input_eq (h.input i) atK.data).2.1 (by omega)⟩
  have step : ∀ k < (q i).scope.length, ⦃Inner q N i (s.arrs 450) k⦄[w] linkRequest
      ⦃fun t => Inner q N i (s.arrs 450) (k+1) (t.setReg 458 (k+1)) ∧ t.regs 458 = k⦄ ≤
        fun _ => 25 := by
    intro k lt u hk
    exact link_step i hk (input_eq (h.input i) hk.data) lt short nd labels fit
  obtain ⟨t, time, loop, cost, done⟩ := Triple.forUp_const (Inner q N i (s.arrs 450))
    (q i).scope.length 25 (by omega) (by omega) test step _ start
  change time ≤ 6+(q i).scope.length*35 at cost
  have run : Exec w scanRequest s t (4+(4+(2+time))) :=
    (Exec.assign readAddr).seq ((Exec.assign readSlot).seq (boot.seq loop))
  have reg (j : Reg) (none : j ∉ scanRequest.writtenRegs) : t.regs j = s.regs j :=
    run.regs_eq_of_not_mem_writtenRegs none
  have extend : 18*i.val+(q i).scope.length ≤ 18*(i.val+1) := by omega
  exact ⟨t, _, run, by omega,
    ⟨by simpa using (reg 30 (by decide)).trans h.order,
      by simpa using (reg 455 (by decide)).trans h.count, by simp,
      fun j => input_eq (h.input j) done.data,
      (done.tables.of_arrs_eq (t := t.setReg 456 (i.val+1)) rfl rfl rfl).congr extend
        (fun j => partial_done i j.val)⟩,
    done.record⟩

theorem ram_incidence (q : Fin M → Request) (order : s.regs 30 = N) (count : s.regs 455 = M)
    (fields : ∀ i, Vote.Fields s (38*i.val) (q i))
    (short : ∀ i, (q i).scope.length ≤ 18) (nodup : ∀ i, (q i).scope.Nodup)
    (labels : ∀ i, ∀ j ∈ (q i).scope, j < N) (fit : N+38*M+50 < 2^w) :
    ∃ t time, Exec w incidenceProgram s t time ∧ time ≤ N+700*M+20 ∧ Index t N q ∧
      (∀ j, j ≠ 452 → j ≠ 453 → j ≠ 454 → t.arrs j = s.arrs j) ∧
      ∀ j, j < 456 ∨ 461 < j → t.regs j = s.regs j := by
  let a := s.setArr 452 (List.replicate N 0)
  let b := a.setArr 453 (List.replicate (18*M) 0)
  let c := b.setArr 454 (List.replicate (18*M) 0)
  let init := c.setReg 456 0
  have allocA : Exec w (.alloc 452 (.reg 30)) s a (1+N) :=
    .alloc (readReg order (by omega))
  have cap (u : State) (same : u.regs 455 = M) : capacity.eval w u = some (18*M) :=
    (eval_op (eval_const (by omega)) (readReg same (by omega))).trans
      (checkWord_of_lt (by omega))
  have allocB : Exec w (.alloc 453 capacity) a b (3+18*M) := .alloc (cap a count)
  have allocC : Exec w (.alloc 454 capacity) b c (3+18*M) := .alloc (cap b count)
  have boot : Exec w (.assign 456 (.const 0)) c init 2 := exec_setc (by omega)
  have initial : Outer q N 0 init := by
    refine ⟨order, count, by simp [init], fun j => input_eq (fields j) ?_, ?_⟩
    · simp [init,c,b,a]
    · have empty : Tables init N M 0 (fun _ => []) :=
        Tables.empty (by simp [init,c,b,a]) (by simp [init,c,b,a]) (by simp [init,c,b,a])
      simpa [processed,Simultaneous.incident] using empty
  have test (i : ℕ) (_ : i ≤ M) (u : State) (h : Outer q N i u) :
      u.regs 456 = i ∧ (Expr.reg 455).eval w u = some M :=
    ⟨h.cursor, readReg h.count (by omega)⟩
  have step : ∀ i < M, ⦃Outer q N i⦄[w] scanRequest
      ⦃fun t => Outer q N (i+1) (t.setReg 456 (i+1)) ∧ t.regs 456 = i⦄ ≤ fun _ => 646 :=
    fun i hi _ h => scan_request ⟨i,hi⟩ h (short _) (nodup _) (labels _) fit
  obtain ⟨t, elapsed, loop, tm, done⟩ :=
    Triple.forUp_const (Outer q N) M 646 (by omega) (by omega) test step _ initial
  change elapsed ≤ 3+M*653 at tm
  have run : Exec w incidenceProgram s t _ :=
    allocA.seq (allocB.seq (allocC.seq (boot.seq loop)))
  refine ⟨t, _, run, by omega, ?_, ?_, ?_⟩
  · simpa [Index,processed,List.take_of_length_le] using done.tables
  · intro j ne452 ne453 ne454
    apply run.arrs_eq_of_not_mem_writtenArrs
    simp [incidenceProgram, scanRequest, linkRequest, forUp, ne452,ne453,ne454]
  · intro j high
    have ne (r : ℕ) (lo : 456 ≤ r) (hi : r ≤ 461) : j ≠ r := by
      rcases high with h | h
      · exact (h.trans_le lo).ne
      · exact (hi.trans_lt h).ne.symm
    apply run.regs_eq_of_not_mem_writtenRegs
    simp [incidenceProgram, scanRequest, linkRequest, forUp,
      ne 456 le_rfl (by decide), ne 457 (by decide) (by decide),
      ne 458 (by decide) (by decide), ne 459 (by decide) (by decide),
      ne 460 (by decide) (by decide), ne 461 (by decide) le_rfl]

end DFlat.Ram.Incidence
