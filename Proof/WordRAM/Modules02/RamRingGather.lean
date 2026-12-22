import TransferRam
import DFlat.Simultaneous.Move

/-! Gather a bounded ring's colors and component labels in ring order. -/

namespace DFlat.Ram.Pattern
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

private def ringVertex : Expr := .read 403 (.op .add (.reg 478) (.reg 94))

private def gatherOne (src out : Arr) : Cmd :=
  .seq (.alloc out (.reg 479)) (Parts.transfer (.reg 479) (.reg 94) (.read src ringVertex) out)

def ringGather : Cmd :=
  .seq (gatherOne 401 460) (.seq (gatherOne 413 461) (.seq (gatherOne 414 462) (gatherOne 415 463)))

private theorem gather_one {N w : Nat} {s : State} {xs : List (Fin N)} {src out : Arr}
    (words : Fin N → Nat) (srcNe : src ≠ out) (vertexNe : 403 ≠ out)
    (short : xs.length ≤ 18) (count : s.regs 479 = xs.length)
    (boundary : ∀ i : Fin xs.length, (s.arrs 403)[s.regs 478+i.val]? = some xs[i.val].val)
    (source : ∀ x, (s.arrs src)[x.val]? = some (words x)) (wordFits : ∀ x, words x < 2^w)
    (fit : N+40+s.regs 478 < 2^w) :
    ∃ t time, Exec w (gatherOne src out) s t time ∧ time ≤ 600 ∧ t.arrs out = xs.map words ∧
      (∀ a : Arr, a ≠ out → t.arrs a = s.arrs a) ∧ ∀ r : Reg, r ≠ 94 → t.regs r = s.regs r := by
  let a := s.setArr out (List.replicate xs.length 0)
  have bound : xs.length < 2^w := by omega
  have readCount : (Expr.reg 479).eval w s = some xs.length := by simp [count,bound]
  have alloc : Exec w (.alloc out (.reg 479)) s a (1+xs.length) := .alloc readCount
  have readLength (u : State) (frame : Parts.Frame out a u) :
      (Expr.reg 479).eval w u = some xs.length := by
    simp [frame.2.2 479 (by decide),a,count,bound]
  have args (i : Fin xs.length) (u : State) (frame : Parts.Frame out a u) (cur : u.regs 94 = i.val) :
      (Expr.reg 94).eval w u = some i.val ∧ (Expr.read src ringVertex).eval w u = some (words xs[i.val]) := by
    have idx : (Expr.reg 94).eval w u = some i.val := by
      simp [cur, i.isLt.trans bound]
    have offset : (Expr.reg 478).eval w u = some (s.regs 478) := by
      simp [frame.2.2 478 (by decide),a,show s.regs 478 < 2^w by omega]
    have address : (Expr.op .add (.reg 478) (.reg 94)).eval w u = some (s.regs 478+i.val) :=
      (eval_op offset idx).trans (binop_add (by have := i.isLt; omega))
    have located : (u.arrs 403)[s.regs 478+i.val]? = some xs[i.val].val := by
      rw [frame.1 403 vertexNe, State.setArr_arrs_ne _ _ vertexNe]
      exact boundary i
    have vertex := eval_read address located (xs[i.val].isLt.trans (by omega))
    have word : (u.arrs src)[xs[i.val].val]? = some (words xs[i.val]) := by
      rw [frame.1 src srcNe, State.setArr_arrs_ne _ _ srcNe]
      exact source _
    exact ⟨idx, eval_read vertex word (wordFits _)⟩
  obtain ⟨t,k,copy,cost,frame,cells,_⟩ := Parts.transfer_spec (target := out) (a := a)
    (count := .reg 479) (index := .reg 94) (value := .read src ringVertex)
    Fin.val (fun i => words xs[i.val]) bound (by omega) (fun i => by simp [a])
    Fin.val_injective (by decide) (by change (7 : Nat) ≤ 14; decide) readLength args
  have full : (t.arrs out).length = xs.length := by simpa [a] using frame.2.1
  refine ⟨t,_,alloc.seq copy,by omega,?_,?_,fun r h => frame.2.2 r h⟩
  · apply List.ext_getElem?
    intro i
    by_cases hi : i < xs.length
    · rw [List.getElem?_map, List.getElem?_eq_getElem hi]
      exact cells ⟨i,hi⟩
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  · intro j h
    exact (frame.1 j h).trans (State.setArr_arrs_ne _ _ h)

theorem ram_ring_gather {N w : Nat} {s : State} (xs : List (Fin N)) (paint : Fin N → Outside.Color)
    (lab : Fin 3 → Fin N → Nat) (short : xs.length ≤ 18) (count : s.regs 479 = xs.length)
    (boundary : ∀ i : Fin xs.length, (s.arrs 403)[s.regs 478+i.val]? = some xs[i.val].val)
    (colors : ∀ x, (s.arrs 401)[x.val]? = some (paint x).val)
    (labels : ∀ t x, (s.arrs (413+t.val))[x.val]? = some (lab t x))
    (labFit : ∀ t x, lab t x < N) (fit : N+40+s.regs 478 < 2^w) :
    ∃ t time, Exec w ringGather s t time ∧ time ≤ 5000 ∧ t.arrs 460 = (xs.map paint).map Fin.val ∧
      (∀ j : Fin 3, t.arrs (461+j.val) = xs.map (lab j)) ∧
      (∀ a : Arr, (a < 460 ∨ 463 < a) → t.arrs a = s.arrs a) ∧
      ∀ r : Reg, r ≠ 94 → t.regs r = s.regs r := by
  let Kept (u : State) := (∀ a : Arr, a < 460 → u.arrs a = s.arrs a) ∧
    ∀ r : Reg, r ≠ 94 → u.regs r = s.regs r
  have gather (u : State) (src out : Arr) (words : Fin N → Nat) (fromLow : src < 460)
      (toHigh : 460 ≤ out) (kept : Kept u) (source : ∀ x, (s.arrs src)[x.val]? = some (words x))
      (wordsFit : ∀ x, words x < 2^w) :
      ∃ t time, Exec w (gatherOne src out) u t time ∧ time ≤ 600 ∧ t.arrs out = xs.map words ∧
        (∀ a : Arr, a ≠ out → t.arrs a = u.arrs a) ∧ Kept t := by
    have offset := kept.2 478 (by decide)
    have length := (kept.2 479 (by decide)).trans count
    have location (i : Fin xs.length) : (u.arrs 403)[u.regs 478+i.val]? = some xs[i.val].val := by
      rw [offset, kept.1 403 (by decide)]
      exact boundary i
    have input (x : Fin N) : (u.arrs src)[x.val]? = some (words x) := by
      rw [kept.1 src fromLow]
      exact source x
    obtain ⟨t,time,run,cost,values,arrs,regs⟩ := gather_one words (fromLow.trans_le toHigh).ne
      ((show (403 : Arr) < 460 by decide).trans_le toHigh).ne
      short length location input wordsFit (by rw [offset]; exact fit)
    exact ⟨t,time,run,cost,values,arrs,fun a h => (arrs a (h.trans_le toHigh).ne).trans (kept.1 a h),
      fun r h => (regs r h).trans (kept.2 r h)⟩
  have paintFit (x : Fin N) : (paint x).val < 2^w := by have := (paint x).isLt; omega
  have componentFit (j : Fin 3) (x : Fin N) : lab j x < 2^w := (labFit j x).trans (by omega)
  obtain ⟨a,ka,runA,timeA,color,frameA,keepA⟩ :=
    gather s 401 460 (fun x => (paint x).val) (by decide) (by decide)
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩ colors paintFit
  obtain ⟨b,kb,runB,timeB,tag0,frameB,keepB⟩ :=
    gather a 413 461 (lab 0) (by decide) (by decide) keepA (labels 0) (componentFit 0)
  obtain ⟨c,kc,runC,timeC,tag1,frameC,keepC⟩ :=
    gather b 414 462 (lab 1) (by decide) (by decide) keepB (labels 1) (componentFit 1)
  obtain ⟨t,kd,runD,timeD,tag2,frameD,keepD⟩ :=
    gather c 415 463 (lab 2) (by decide) (by decide) keepC (labels 2) (componentFit 2)
  refine ⟨t,_,runA.seq (runB.seq (runC.seq runD)),by omega,?_,?_,?_,keepD.2⟩
  · rw [frameD 460 (by decide), frameC 460 (by decide), frameB 460 (by decide), color, List.map_map]
    rfl
  · intro j
    fin_cases j
    · change t.arrs 461 = xs.map (lab 0)
      rw [frameD 461 (by decide), frameC 461 (by decide)]
      exact tag0
    · change t.arrs 462 = xs.map (lab 1)
      rw [frameD 462 (by decide)]
      exact tag1
    · exact tag2
  · intro j h
    have ne (a : Arr) (lo : 460 ≤ a) (hi : a ≤ 463) : j ≠ a :=
      h.elim (fun small => (small.trans_le lo).ne) (fun big => (hi.trans_lt big).ne.symm)
    exact (frameD j (ne 463 (by decide) (by decide))).trans
      ((frameC j (ne 462 (by decide) (by decide))).trans
        ((frameB j (ne 461 (by decide) (by decide))).trans (frameA j (ne 460 (by decide) (by decide)))))

end DFlat.Ram.Pattern
