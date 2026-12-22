import Ram.CSR
import GraphMinor.Compute.Logic
import GraphMinor.Compute.PlanarityRamSolveList

/-! Pack the individually addressed rows of a GraphMinor adjacency list
into the header, offsets, and contiguous rows of the DFlat CSR format. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

private def copyCSRWord (src out : Arr) : Cmd :=
  .seq (.write out (.reg 441) (.read src (.reg 442)))
    (.assign 441 (.op .add (.reg 441) (.const 1)))

private def copyCSRSlice (src out : Arr) : Cmd :=
  forUp 442 (.reg 443) (copyCSRWord src out)

private theorem copy_slice {w : ℕ} {s : State} {src out : Arr}
    {start stop base cap : ℕ} {xs : List ℕ}
    (different : src ≠ out) (size : (s.arrs out).length = cap)
    (room : base + xs.length ≤ cap) (capFit : cap + 2 < 2^w) (stopFit : stop < 2^w)
    (duration : stop = start + xs.length)
    (read : ∀ j < xs.length, (s.arrs src)[start+j]? = xs[j]?)
    (fits : ∀ x ∈ xs, x < 2^w)
    (begun : s.regs 442 = start) (finished : s.regs 443 = stop) (dest : s.regs 441 = base) :
    ∃ t time, Exec w (copyCSRSlice src out) s t time ∧ time ≤ 15*xs.length+3 ∧
      t.regs 441 = base + xs.length ∧ (t.arrs out).length = cap ∧
      (∀ j < xs.length, (t.arrs out)[base+j]? = xs[j]?) ∧
      (∀ j, j < base ∨ base+xs.length ≤ j → (t.arrs out)[j]? = (s.arrs out)[j]?) ∧
      (∀ j, j ≠ out → t.arrs j = s.arrs j) ∧
      ∀ j, j ≠ 441 → j ≠ 442 → t.regs j = s.regs j := by
  let I (i : ℕ) (u : State) :=
    start ≤ i ∧ u.regs 442 = i ∧ u.regs 443 = stop ∧ u.regs 441 = base+(i-start) ∧
    u.arrs src = s.arrs src ∧ (u.arrs out).length = cap ∧
    (∀ j < i-start, (u.arrs out)[base+j]? = xs[j]?) ∧
    ∀ j, j < base ∨ base+(i-start) ≤ j → (u.arrs out)[j]? = (s.arrs out)[j]?
  have init : I start s := by
    simp [I, begun, finished, dest, size]
  have test (i : ℕ) (_ : i ≤ stop) (u : State) (h : I i u) :
      u.regs 442 = i ∧ (Expr.reg 443).eval w u = some stop :=
    ⟨h.2.1, by simp [h.2.2.1, show stop < 2^w by omega]⟩
  have body : ∀ i < stop, ⦃I i⦄[w] copyCSRWord src out
      ⦃fun t => I (i+1) (t.setReg 442 (i+1)) ∧ t.regs 442 = i⦄ ≤ fun _ => 8 := by
    rintro i hi u ⟨after, idx, last, used, data, capacity, prev, untouched⟩
    have j : i-start < xs.length := by omega
    have evalI : (Expr.reg 442).eval w u = some i := by simp [idx, show i < 2^w by omega]
    have evalU : (Expr.reg 441).eval w u = some (base+(i-start)) :=
      by simp [used, show base+(i-start) < 2^w by omega]
    have wordAt : (u.arrs src)[i]? = some xs[i-start] := by
      rw [data]
      simpa only [show start+(i-start) = i by omega, List.getElem?_eq_getElem j] using read _ j
    have value := eval_read evalI wordAt (fits _ (List.getElem_mem j))
    have here : base+(i-start) < (u.arrs out).length := by omega
    let v := u.writeArr out (base+(i-start)) xs[i-start]
    have evalV : (Expr.reg 441).eval w v = some (base+(i-start)) := evalU
    have next : (Expr.op .add (.reg 441) (.const 1)).eval w v = some (base+(i-start)+1) :=
      (eval_op evalV (eval_const (by omega))).trans (binop_add (by omega))
    let t := v.setReg 441 (base+(i-start)+1)
    have run : Exec w (copyCSRWord src out) u t 8 := (Exec.write evalU value here).seq (.assign next)
    refine ⟨t, 8, run, le_rfl, ⟨by omega, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa [t, v] using last
    · change base+(i-start)+1 = base+(i+1-start)
      omega
    · simpa [t, v, different] using data
    · simpa [t, v] using capacity
    · intro k hk
      simp only [t, v, State.setReg_arrs, State.writeArr_arrs_self]
      by_cases old : k < i-start
      · rw [List.getElem?_set_ne (by omega : base+(i-start) ≠ base+k)]
        exact prev k old
      · have eq : k = i-start := by omega
        subst k
        rw [List.getElem?_set_self here, List.getElem?_eq_getElem j]
    · intro k hk
      simp only [t, v, State.setReg_arrs, State.writeArr_arrs_self]
      have ne : base+(i-start) ≠ k := fun eq => by subst k; omega
      rw [List.getElem?_set_ne ne]
      exact untouched k (hk.imp id (by omega))
    · simpa [t, v] using idx
  have loop := Triple.forUp_sum_from I stop (fun _ => 8) (by omega : 1 < 2^w)
    (by omega : stop < 2^w) test body start (by omega)
  obtain ⟨t, time, run, cost, _, _, _, used, _, capacity, copied, untouched⟩ := loop _ init
  have interval : stop-start = xs.length := by omega
  rw [interval] at used copied untouched
  refine ⟨t, time, run, ?_, used, capacity, copied, untouched, ?_, ?_⟩
  · simpa [interval, Nat.mul_comm, Nat.add_comm] using cost
  · intro j hj
    apply run.arrs_eq_of_not_mem_writtenArrs
    simp [copyCSRWord, forUp, hj]
  · intro j h₁ h₂
    apply run.regs_eq_of_not_mem_writtenRegs
    simp [copyCSRWord, forUp, h₁, h₂]

private def firstNeighbour : Expr := .op .add (.reg 430) (.const 3)
private def neighbourOffset : Expr := .op .sub (.reg 441) firstNeighbour
private def offsetWord (v : Expr) : Expr := .op .add v (.const 2)

private def packCSRRow (lo hi src out : Arr) : Cmd :=
  .seq (.write out (offsetWord (.reg 440)) neighbourOffset)
    (.seq (.assign 442 (.read lo (.reg 440)))
      (.seq (.assign 443 (.read hi (.reg 440))) (copyCSRSlice src out)))

/-- Preserve the input rows' order within each independently addressed slice.
The vertex count and edge count are in registers 430 and 431. -/
def packCSR (lo hi src out : Arr) : Cmd :=
  .seq (.alloc out (.op .add firstNeighbour (.op .mul (.const 2) (.reg 431))))
    (.seq (.write out (.const 0) (.reg 430))
      (.seq (.write out (.const 1) (.reg 431))
        (.seq (.assign 440 (.const 0))
          (.seq (.assign 441 firstNeighbour)
            (.seq (forUp 440 (.reg 430) (packCSRRow lo hi src out))
              (.write out (offsetWord (.reg 430)) neighbourOffset))))))

theorem ram_pack_csr {N M w : ℕ} {G : SimpleGraph (Fin N)} {rows : DFlat.Ram.Rows N}
    {s : State} {lo hi src out : Arr}
    (distinctLo : lo ≠ out) (distinctHi : hi ≠ out) (distinctSrc : src ≠ out)
    (order : s.regs 430 = N) (count : s.regs 431 = M)
    (layout : IsAdjList G lo hi src rows s) (sourceSize : (s.arrs src).length = 2*M)
    (logicalSize : (entries rows).length = 2*M) (fit : N+2*M+10 < 2^w) :
    ∃ t time, Exec w (packCSR lo hi src out) s t time ∧ time ≤ 30*N+40*M+40 ∧
      t.arrs out = encode rows ∧ CSR G (t.arrs out) ∧
      (∀ j, j ≠ out → t.arrs j = s.arrs j) ∧
      ∀ j, j < 440 ∨ 443 < j → t.regs j = s.regs j := by
  let cap := N+3+2*M
  let p (i : ℕ) := ((List.ofFn rows).take i).flatten
  let I (i : ℕ) (u : State) :=
    u.regs 430 = N ∧ u.regs 440 = i ∧ u.regs 441 = N+3+offset rows i ∧
    IsAdjList G lo hi src rows u ∧ (u.arrs src).length = 2*M ∧
    (u.arrs out).length = cap ∧ (u.arrs out)[0]? = some N ∧ (u.arrs out)[1]? = some M ∧
    (∀ j < i, (u.arrs out)[j+2]? = some (offset rows j)) ∧
    ∀ j < (p i).length, (u.arrs out)[N+3+j]? = (p i)[j]?
  have capFit : cap+2 < 2^w := by dsimp [cap]; omega
  have nFit : N < 2^w := by omega
  have mFit : M < 2^w := by omega
  have one : 1 < 2^w := by omega
  have first (u : State) (h : u.regs 430 = N) : firstNeighbour.eval w u = some (N+3) :=
    (eval_op (by simp [h, nFit]) (eval_const (by omega))).trans (binop_add (by omega))
  have atOffset (i : ℕ) (u : State) (h : u.regs 430 = N) (cursor : u.regs 441 = N+3+i)
      (bound : N+3+i < 2^w) : neighbourOffset.eval w u = some i := by
    have ev := eval_op (bop := .sub) (show (Expr.reg 441).eval w u = some (N+3+i) by
      simp [cursor,bound]) (first u h)
    exact ev.trans (by simp [BinOp.eval, BinOp.raw, show i < 2^w by omega])
  have offBound (i : ℕ) (h : i ≤ N) : offset rows i ≤ 2*M := by
    have mono := offset_mono rows h
    rwa [offset_last, logicalSize] at mono
  have test (i : ℕ) (_ : i ≤ N) (u : State) (h : I i u) :
      u.regs 440 = i ∧ (Expr.reg 430).eval w u = some N :=
    ⟨h.2.1, by simp [h.1, nFit]⟩
  have body : ∀ (i : ℕ) (hiN : i < N), ⦃I i⦄[w] packCSRRow lo hi src out
      ⦃fun t => I (i+1) (t.setReg 440 (i+1)) ∧ t.regs 440 = i⦄ ≤
      fun _ => 18 + 15*((rows ⟨i, hiN⟩).length) := by
    rintro i hiN u ⟨orderU, cursor, used, input, srcSize, capacity, headerN, headerM, offsetsU, rowsU⟩
    let x : Fin N := ⟨i, hiN⟩
    let off := offset rows i
    have offLe := offBound i (by omega)
    have inc : offset rows (i+1) = off + (rows x).length := offset_step rows x
    have nextLe := offBound (i+1) hiN
    have room : N+3+off+(rows x).length ≤ cap := by
      dsimp [cap]
      have := nextLe
      rw [inc] at this
      omega
    obtain ⟨st, en, inLo, inHi, inSrc, logical, atLo, atHi, le, cells⟩ := input.1.2.2 x
    have evalI : (Expr.reg 440).eval w u = some i := by simp [cursor,show i < 2^w by omega]
    have evalLoc : (offsetWord (.reg 440)).eval w u = some (i+2) :=
      (eval_op evalI (eval_const (by omega))).trans (binop_add (by omega))
    have evalOff : neighbourOffset.eval w u = some off :=
      atOffset off u orderU used (by dsimp [off]; omega)
    have fitOff : i+2 < (u.arrs out).length := by rw [capacity]; dsimp [cap]; omega
    let a := u.writeArr out (i+2) off
    have wrote : Exec w (.write out (offsetWord (.reg 440)) neighbourOffset) u a 9 :=
      Exec.write evalLoc evalOff fitOff
    have equalLo : a.arrs lo = u.arrs lo := State.writeArr_arrs_ne _ _ _ distinctLo
    have equalHi : a.arrs hi = u.arrs hi := State.writeArr_arrs_ne _ _ _ distinctHi
    have equalSrc : a.arrs src = u.arrs src := State.writeArr_arrs_ne _ _ _ distinctSrc
    have stFit : st < 2^w := by omega
    have enFit : en < 2^w := by omega
    have startRead : (Expr.read lo (.reg 440)).eval w a = some st :=
      eval_read evalI (by rw [equalLo, List.getElem?_eq_getElem inLo, atLo]) stFit
    let b := a.setReg 442 st
    have stopRead : (Expr.read hi (.reg 440)).eval w b = some en :=
      eval_read evalI (by rw [State.setReg_arrs, equalHi, List.getElem?_eq_getElem inHi, atHi]) enFit
    let c := b.setReg 443 en
    have slice (j : ℕ) (hj : j < (rows x).length) :
        (c.arrs src)[st+j]? = (rows x)[j]? := by
      change (a.arrs src)[st+j]? = _
      rw [equalSrc, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj, cells j hj]
    obtain ⟨t, time, run, tm, usedT, capT, copied, untouched, arraysT, regsT⟩ :=
      copy_slice distinctSrc (by simpa [c,b,a] using capacity) room capFit enFit
        (by omega : en = st + (rows x).length) slice
        (fun j hj => (input.2 x).1 j hj |>.trans nFit)
        (by simp [c,b]) (by simp [c]) (by simpa [c,b,a] using used)
    have header (j : ℕ) (hj : j < N+3) : (t.arrs out)[j]? = (a.arrs out)[j]? :=
      untouched j (.inl (by omega))
    have prev (j : ℕ) (hj : j < off) : (t.arrs out)[N+3+j]? = (u.arrs out)[N+3+j]? := by
      rw [untouched _ (.inl (by omega))]
      simp only [c,b,a,State.setReg_arrs,State.writeArr_arrs_self]
      exact List.getElem?_set_ne (by omega : i+2 ≠ N+3+j)
    have oldArrays (j : Arr) (ne : j ≠ out) : t.arrs j = u.arrs j :=
      (arraysT j ne).trans (State.writeArr_arrs_ne _ _ _ ne)
    have oldRegs (j : Reg) (a₁ : j ≠ 441) (a₂ : j ≠ 442) (a₃ : j ≠ 443) :
        t.regs j = u.regs j := by rw [regsT j a₁ a₂]; simp [c,b,a,a₂,a₃]
    have next : p (i+1) = p i ++ rows x := by
      have ix : i < (List.ofFn rows).length := by simpa using hiN
      simp [p, List.take_succ_eq_append_getElem ix, x]
    refine ⟨t, _, wrote.seq ((Exec.assign startRead).seq ((Exec.assign stopRead).seq run)),
      by change 9+(3+(3+time)) ≤ 18+15*(rows x).length; omega, ?_, ?_⟩
    refine ⟨?_, by simp, ?_, input.of_arrs_eq (oldArrays _ distinctLo)
      (oldArrays _ distinctHi) (oldArrays _ distinctSrc), ?_, capT, ?_, ?_, ?_, ?_⟩
    · rw [State.setReg_regs_ne _ _ (by decide), oldRegs 430 (by decide) (by decide) (by decide)]
      exact orderU
    · rw [State.setReg_regs_ne _ _ (by decide), usedT, inc, Nat.add_assoc]
    · rw [State.setReg_arrs, oldArrays src distinctSrc]; exact srcSize
    · rw [State.setReg_arrs, header 0 (by omega)]
      simpa [a, List.getElem?_set_ne (show i+2 ≠ 0 by omega)] using headerN
    · rw [State.setReg_arrs, header 1 (by omega)]
      simpa [a, List.getElem?_set_ne (show i+2 ≠ 1 by omega)] using headerM
    · intro j hj
      rw [State.setReg_arrs, header (j+2) (by omega), State.writeArr_arrs_self]
      by_cases eq : j = i
      · subst j
        exact List.getElem?_set_self fitOff
      · rw [List.getElem?_set_ne (by omega : i+2 ≠ j+2)]
        exact offsetsU j (by omega)
    · intro j hj
      rw [State.setReg_arrs, next]
      have lt : j < (p i).length + (rows x).length := by
        simpa only [next,List.length_append] using hj
      by_cases old : j < (p i).length
      · rw [List.getElem?_append_left old, prev j old]
        exact rowsU j old
      · rw [List.getElem?_append_right (Nat.le_of_not_gt old)]
        have copiedJ := copied (j-(p i).length) (by omega)
        exact (show N+3+off+(j-(p i).length) = N+3+j by
          change N+3+(p i).length+(j-(p i).length) = N+3+j
          omega) ▸ copiedJ
    · rw [oldRegs 440 (by decide) (by decide) (by decide)]
      exact cursor
  let allocated := s.setArr out (List.replicate cap 0)
  let headN := allocated.writeArr out 0 N
  let headM := headN.writeArr out 1 M
  let rowZero := headM.setReg 440 0
  let initial := rowZero.setReg 441 (N+3)
  have double : (Expr.op .mul (.const 2) (.reg 431)).eval w s = some (2*M) :=
    (eval_op (eval_const (by omega)) (by simp [count, mFit])).trans
      (checkWord_of_lt (by omega))
  have alloc : Exec w (.alloc out (.op .add firstNeighbour (.op .mul (.const 2) (.reg 431)))) s
      allocated (7+cap) :=
    .alloc ((eval_op (first s order) double).trans (binop_add (by omega)))
  have writeN : Exec w (.write out (.const 0) (.reg 430)) allocated headN 3 :=
    .write (eval_const (by omega)) (by simp [allocated, order, nFit]) (by simp [allocated,cap])
  have writeM : Exec w (.write out (.const 1) (.reg 431)) headN headM 3 :=
    .write (eval_const one) (by simp [headN, allocated, count, mFit])
      (by simp [headN,allocated,cap]; omega)
  have bootRow : Exec w (.assign 440 (.const 0)) headM rowZero 2 := exec_setc (by omega)
  have bootDest : Exec w (.assign 441 firstNeighbour) rowZero initial 4 :=
    .assign (first _ (by simp [rowZero,headM,headN,allocated,order]))
  have start : I 0 initial := by
    refine ⟨order, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [initial, offset_zero]
    · apply layout.of_arrs_eq <;> simp [initial,rowZero,headM,headN,allocated,distinctLo,distinctHi,distinctSrc]
    · simpa [initial,rowZero,headM,headN,allocated,distinctSrc] using sourceSize
    · simp [initial,rowZero,headM,headN,allocated]
    · simp [initial,rowZero,headM,headN,allocated,cap]
    · simp only [initial,rowZero,headM,State.setReg_arrs,State.writeArr_arrs_self]
      exact List.getElem?_set_self (by simp [headN,allocated,cap]; omega)
    · simp
    · simp [p]
  let fee (i : ℕ) := 18 + 15*(if h : i < N then (rows ⟨i,h⟩).length else 0)
  have step : ∀ i < N, ⦃I i⦄[w] packCSRRow lo hi src out
      ⦃fun t => I (i+1) (t.setReg 440 (i+1)) ∧ t.regs 440 = i⦄ ≤ fun _ => fee i := by
    intro i h
    simpa [fee,h] using body i h
  obtain ⟨z, work, scan, scanCost, orderZ, _, cursorZ, _, _, capZ, hn, hm, table, values⟩ :=
    Triple.forUp_sum I N fee one nFit test step _ start
  have sumRows : (∑ j ∈ Finset.range N, (if h : j < N then (rows ⟨j,h⟩).length else 0)) =
      (entries rows).length := by
    rw [entries, List.length_flatten, List.map_ofFn, List.sum_ofFn, ← Fin.sum_univ_eq_sum_range]
    simp
  have scanBound : work ≤ 3+25*N+30*M := by
    change work ≤ 3 + ∑ j ∈ Finset.range N, (7+fee j) at scanCost
    have feeForm (j : ℕ) : 7+fee j = 25+15*(if h : j < N then (rows ⟨j,h⟩).length else 0) := by
      simp only [fee, ← Nat.add_assoc]
    have constSum : (∑ _j ∈ Finset.range N, (25 : ℕ)) = 25*N := by
      simp [Finset.sum_const, Nat.mul_comm]
    have rowSum : (∑ j ∈ Finset.range N, 15*(if h : j < N then (rows ⟨j,h⟩).length else 0)) =
        15*(2*M) := by rw [← Finset.mul_sum, sumRows, logicalSize]
    simp only [feeForm, Finset.sum_add_distrib, constSum, rowSum] at scanCost
    omega
  have endOffset : offset rows N = 2*M := (offset_last rows).trans logicalSize
  have finalIndex : (offsetWord (.reg 430)).eval w z = some (N+2) :=
    (eval_op (by simp [orderZ,nFit]) (eval_const (by omega))).trans (binop_add (by omega))
  have finalValue := atOffset _ z orderZ cursorZ (by rw [endOffset]; omega)
  have finalRoom : N+2 < (z.arrs out).length := by rw [capZ]; dsimp [cap]; omega
  let t := z.writeArr out (N+2) (offset rows N)
  have finish : Exec w (.write out (offsetWord (.reg 430)) neighbourOffset) z t 9 :=
    .write finalIndex finalValue finalRoom
  have run : Exec w (packCSR lo hi src out) s t _ :=
    alloc.seq (writeN.seq (writeM.seq (bootRow.seq (bootDest.seq (scan.seq finish)))))
  have encSize : (encode rows).length = cap := by
    simp [encode, offsets, cap, logicalSize]; omega
  have full : p N = entries rows := by simp [p, entries, List.take_of_length_le]
  have output : t.arrs out = encode rows := by
    apply List.ext_getElem?
    intro j
    rw [State.writeArr_arrs_self]
    by_cases beyond : cap ≤ j
    · rw [List.getElem?_eq_none (by simpa [capZ] using beyond), List.getElem?_eq_none (encSize.symm ▸ beyond)]
    · by_cases zero : j = 0
      · subst j
        rw [List.getElem?_set_ne (by omega : N+2 ≠ 0), hn]
        rfl
      by_cases one : j = 1
      · subst j
        rw [List.getElem?_set_ne (by omega : N+2 ≠ 1), hm]
        simp [encode, logicalSize]
      by_cases offset : j < N+3
      · have index : j-2+2 = j := by omega
        have le : j-2 ≤ N := by omega
        rw [← index, offset_read rows _ le]
        by_cases last : j-2 = N
        · rw [last, List.getElem?_set_self finalRoom]
        · rw [List.getElem?_set_ne (by omega : N+2 ≠ j-2+2)]
          exact table (j-2) (by omega)
      · rw [List.getElem?_set_ne (by omega : N+2 ≠ j)]
        have index : N+3+(j-(N+3)) = j := by omega
        have bound : j-(N+3) < (p N).length := by
          rw [full, logicalSize]
          dsimp [cap] at beyond
          omega
        have left := values _ bound
        rw [index, full] at left
        have right := congrArg (fun l : List ℕ => l[j-(N+3)]?) (entries_read rows)
        rw [List.getElem?_drop, index] at right
        exact left.trans right.symm
  refine ⟨t, _, run, ?_, output, ⟨rows,layout.2,output.symm⟩, ?_, ?_⟩
  · dsimp [cap]
    omega
  · intro j ne
    apply run.arrs_eq_of_not_mem_writtenArrs
    simp [packCSR, packCSRRow, copyCSRSlice, copyCSRWord, forUp, ne]
  · intro j high
    have ne (r : ℕ) (lo : 440 ≤ r) (hi : r ≤ 443) : j ≠ r := by
      rcases high with h | h
      · exact (h.trans_le lo).ne
      · exact (hi.trans_lt h).ne.symm
    apply run.regs_eq_of_not_mem_writtenRegs
    simp [packCSR, packCSRRow, copyCSRSlice, copyCSRWord, forUp,
      ne 440 le_rfl (by decide), ne 441 (by decide) (by decide),
      ne 442 (by decide) (by decide), ne 443 (by decide) le_rfl]

end DFlat.Ram.Physical
