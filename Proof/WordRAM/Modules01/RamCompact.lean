import GraphMinor.Compute.Logic
import GraphMinor.Compute.PlanarityRamPrefix
import GraphMinor.Compute.PlanarityRamSolveList

/-! Compact the vertex numbering by scanning the keep flags in original
vertex order. The forward map uses zero for a deleted vertex and a
one-based index for each survivor. The inverse map stores original indices. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

def survivors {N : ℕ} (flags : Fin N → Bool) : List (Fin N) :=
  (List.finRange N).filter flags

def survivingPrefix {N : ℕ} (flags : Fin N → Bool) (k : ℕ) : List (Fin N) :=
  ((List.finRange N).take k).filter flags

theorem survivingPrefix_length {N : ℕ} (flags : Fin N → Bool) (k : ℕ) :
    (survivingPrefix flags k).length ≤ k :=
  (List.length_filter_le _ _).trans (List.length_take_le _ _)

theorem survivingPrefix_member {N k : ℕ} {flags : Fin N → Bool} {v : Fin N}
    (h : v ∈ survivingPrefix flags k) : v.val < k := by
  obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp h).1
  have lt : j < k := hj.trans_le (List.length_take_le _ _)
  rw [List.getElem_take, List.getElem_finRange] at eq
  exact (congrArg Fin.val eq) ▸ lt

theorem survivingPrefix_succ {N : ℕ} (flags : Fin N → Bool) (i : Fin N) :
    survivingPrefix flags (i.val + 1) =
      survivingPrefix flags i.val ++ if flags i then [i] else [] := by
  have hi : i.val < (List.finRange N).length := by simp
  rw [survivingPrefix, survivingPrefix, List.take_succ_eq_append_getElem hi, List.filter_append]
  have get : (List.finRange N)[i.val] = i := by rw [List.getElem_finRange]; exact Fin.ext rfl
  rw [get]
  cases bit : flags i <;> simp [bit]

private def compactStep : Cmd :=
  .ite (.read 227 (.reg 152))
    (.seq (.write 229 (.reg 151) (.reg 152))
      (.seq (.assign 151 (.op .add (.reg 151) (.const 1)))
        (.write 228 (.reg 152) (.reg 151))))
    .skip

/-- Read the vertex count from register 30 and the keep flags from array
227. Register 151 receives the number of surviving vertices. -/
def compact : Cmd :=
  .seq (.alloc 228 (.reg 30))
    (.seq (.alloc 229 (.reg 30))
      (.seq (.assign 151 (.const 0))
        (.seq (.assign 152 (.const 0)) (forUp 152 (.reg 30) compactStep))))

private structure CompactAt {N : ℕ} (flags : Fin N → Bool) (k : ℕ) (s : State) : Prop where
  order : s.regs 30 = N
  input : ∀ i, (s.arrs 227)[i.val]? = some (flags i).toNat
  cursor : s.regs 152 = k
  count : s.regs 151 = (survivingPrefix flags k).length
  capacity : (s.arrs 228).length = N
  inverse : PrefixAt s 229 N ((survivingPrefix flags k).map Fin.val)
  forward : ∀ j (v : Fin N), (survivingPrefix flags k)[j]? = some v →
    (s.arrs 228)[v.val]? = some (j+1)
  zero : ∀ v, flags v = false ∨ k ≤ v.val → (s.arrs 228)[v.val]? = some 0

private theorem compact_step {N w : ℕ} (flags : Fin N → Bool) (i : Fin N) {s : State}
    (fit : N+10 < 2^w) (h : CompactAt flags i.val s) :
    ∃ t k, Exec w compactStep s t k ∧ k ≤ 12 ∧
      CompactAt flags (i.val+1) (t.setReg 152 (i.val+1)) ∧ t.regs 152 = i.val := by
  let p := survivingPrefix flags i.val
  have plen : p.length ≤ i.val := survivingPrefix_length flags i.val
  have pos : (Expr.reg 152).eval w s = some i.val :=
    by simp [h.cursor, show i.val < 2^w by omega]
  have flag : (Expr.read 227 (.reg 152)).eval w s = some (flags i).toNat :=
    eval_read pos (h.input i) (Nat.lt_of_le_of_lt (Bool.toNat_le _) (by omega))
  cases bit : flags i with
  | false =>
    have same : survivingPrefix flags (i.val+1) = p := by simp [survivingPrefix_succ, bit, p]
    rw [bit] at flag
    refine ⟨s, 3, Exec.ite_false flag (Exec.skip s), by decide, ?_, h.cursor⟩
    refine ⟨?_, h.input, by simp, ?_, h.capacity, ?_, ?_, ?_⟩
    · simpa using h.order
    · simpa [same] using h.count
    · exact same.symm ▸ h.inverse.of_arr_eq rfl
    · intro j v hv
      rw [same] at hv
      exact h.forward j v hv
    · intro v hv
      exact h.zero v (hv.imp id Nat.le_of_succ_le)
  | true =>
    have nextPrefix : survivingPrefix flags (i.val+1) = p ++ [i] := by
      simp [survivingPrefix_succ, bit, p]
    have count : (Expr.reg 151).eval w s = some p.length :=
      by simp [h.count, p, show p.length < 2^w by omega]
    have inverseRoom : p.length < (s.arrs 229).length := h.inverse.1.symm ▸ (by omega)
    have forwardRoom : i.val < (s.arrs 228).length := h.capacity.symm ▸ i.isLt
    let u := s.writeArr 229 p.length i.val
    let v := u.setReg 151 (p.length+1)
    let t := v.writeArr 228 i.val (p.length+1)
    have countU : (Expr.reg 151).eval w u = some p.length := count
    have inc : (Expr.op .add (.reg 151) (.const 1)).eval w u = some (p.length+1) :=
      (eval_op countU (eval_const (by omega))).trans (binop_add (by omega))
    have posV : (Expr.reg 152).eval w v = some i.val := by
      rw [Expr.eval, show v.regs 152 = s.regs 152 by simp [v, u]]
      exact pos
    have countV : (Expr.reg 151).eval w v = some (p.length+1) := by
      simp [v, show p.length+1 < 2^w by omega]
    have roomV : i.val < (v.arrs 228).length := by simpa [v, u] using forwardRoom
    have back := Exec.write (a := 229) count pos inverseRoom
    have front := Exec.write (a := 228) posV countV roomV
    rw [bit] at flag
    have run : Exec w compactStep s t 12 :=
      Exec.ite_true flag (by decide) (back.seq ((Exec.assign inc).seq front))
    let z := t.setReg 152 (i.val+1)
    have forwardSet : z.arrs 228 = (s.arrs 228).set i.val (p.length+1) := by simp [z, t, v, u]
    have backward : PrefixAt z 229 N ((survivingPrefix flags (i.val+1)).map Fin.val) := by
      have free : ((survivingPrefix flags i.val).map Fin.val).length < N := by
        rw [List.length_map]; exact plen.trans_lt i.isLt
      have wrote := h.inverse.write_end free i.val
      rw [nextPrefix, List.map_append, List.map_cons, List.map_nil]
      apply wrote.of_arr_eq
      simp [z, t, v, u, p]
    refine ⟨t, 12, run, le_rfl, ⟨?_, ?_, by simp, ?_, ?_, backward, ?_, ?_⟩, ?_⟩
    · simpa [z, t, v, u] using h.order
    · intro a
      simpa [z, t, v, u] using h.input a
    · simp [t, v, u, nextPrefix]
    · change (z.arrs 228).length = N
      rw [forwardSet, List.length_set]
      exact h.capacity
    · intro j a ha
      rw [nextPrefix] at ha
      rw [forwardSet]
      by_cases old : j < p.length
      · rw [List.getElem?_append_left old] at ha
        have before := survivingPrefix_member (List.mem_of_getElem? ha)
        rw [List.getElem?_set_ne (Nat.ne_of_gt before)]
        exact h.forward j a ha
      · have bound := (List.getElem?_eq_some_iff.mp ha).choose
        simp only [List.length_append, List.length_cons, List.length_nil] at bound
        have here : j = p.length := by omega
        subst j
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at ha
        have eq : i = a := by simpa using ha
        subst a
        exact List.getElem?_set_self forwardRoom
    · intro a ha
      have neq : a.val ≠ i.val := by
        intro eq
        have same : a = i := Fin.ext eq
        subst a
        rcases ha with bad | after
        · rw [bit] at bad
          contradiction
        · omega
      rw [forwardSet, List.getElem?_set_ne neq.symm]
      exact h.zero a (ha.imp id Nat.le_of_succ_le)
    · simpa [t, v, u] using h.cursor

theorem ram_compact {N w : ℕ} {s : State} (flags : Fin N → Bool)
    (order : s.regs 30 = N) (input : ∀ i, (s.arrs 227)[i.val]? = some (flags i).toNat)
    (fit : N+10 < 2^w) :
    ∃ t k, Exec w compact s t k ∧ k ≤ 21*N+9 ∧
      t.regs 151 = (survivors flags).length ∧
      (∀ j : Fin (survivors flags).length,
        let i := (survivors flags)[j.val]
        (t.arrs 229)[j.val]? = some i.val ∧ (t.arrs 228)[i.val]? = some (j.val+1)) ∧
      (∀ i, flags i = false → (t.arrs 228)[i.val]? = some 0) ∧
      (t.arrs 228).length = N ∧ (t.arrs 229).length = N ∧
      (∀ j, j ≠ 228 → j ≠ 229 → t.arrs j = s.arrs j) ∧
      ∀ j, j < 151 ∨ 155 < j → t.regs j = s.regs j := by
  let a := s.setArr 228 (List.replicate N 0)
  let b := a.setArr 229 (List.replicate N 0)
  let c := b.setReg 151 0
  let start := c.setReg 152 0
  have initial : CompactAt flags 0 start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [start, c, b, a] using order
    · intro i
      simpa [start, c, b, a] using input i
    · simp [start]
    · simp [start, c, survivingPrefix]
    · simp [start, c, b, a]
    · simp [PrefixAt, start, c, b, a, survivingPrefix]
    · simp [survivingPrefix]
    · intro v _
      simp [start, c, b, a, v.isLt]
  have step : ∀ i < N, ⦃CompactAt flags i⦄[w] compactStep
      ⦃fun t => CompactAt flags (i+1) (t.setReg 152 (i+1)) ∧ t.regs 152 = i⦄ ≤ fun _ => 12 :=
    fun i hi _ h => compact_step flags ⟨i, hi⟩ fit h
  have bound : N < 2^w := by omega
  have test (i : ℕ) (_ : i ≤ N) (t : State) (h : CompactAt flags i t) :
      t.regs 152 = i ∧ (Expr.reg 30).eval w t = some N :=
    ⟨h.cursor, by simp [h.order, bound]⟩
  obtain ⟨t, k, loop, cost, final⟩ :=
    Triple.forUp_const (CompactAt flags) N 12 (by omega) bound test step _ initial
  have readA : (Expr.reg 30).eval w s = some N := by simp [order, bound]
  have readB : (Expr.reg 30).eval w a = some N := readA
  have initCount := exec_setc (s := b) (dst := 151) (show 0 < 2^w by omega)
  have initCursor := exec_setc (s := c) (dst := 152) (show 0 < 2^w by omega)
  have run : Exec w compact s t ((1+N) + ((1+N) + (2 + (2+k)))) :=
    (Exec.alloc (a := 228) readA).seq ((Exec.alloc (a := 229) readB).seq
      (initCount.seq (initCursor.seq loop)))
  have full : survivingPrefix flags N = survivors flags := by
    simp [survivingPrefix, survivors, List.take_of_length_le]
  have inverse := final.inverse
  rw [full] at inverse
  change k ≤ 3 + N * 19 at cost
  refine ⟨t, _, run, by omega, final.count.trans (congrArg List.length full), ?_,
    fun i hi => final.zero i (.inl hi), final.capacity, inverse.1, ?_, ?_⟩
  · intro j
    dsimp only
    have eq : (survivingPrefix flags N)[j.val]? = some (survivors flags)[j.val] := by
      rw [full, List.getElem?_eq_getElem j.isLt]
    refine ⟨?_, final.forward j.val _ eq⟩
    have row := inverse.getElem? (i := j.val) (by simp)
    rwa [List.getElem?_map, List.getElem?_eq_getElem j.isLt] at row
  · intro j nf ni
    apply run.arrs_eq_of_not_mem_writtenArrs
    simp [compact, compactStep, forUp, nf, ni]
  · intro j outside
    have nb : j ≠ 151 := fun eq => by subst j; simp at outside
    have nc : j ≠ 152 := fun eq => by subst j; simp at outside
    apply run.regs_eq_of_not_mem_writtenRegs
    simp [compact, compactStep, forUp, nb, nc]

end DFlat.Ram.Physical
