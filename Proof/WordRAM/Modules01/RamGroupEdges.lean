import RamEdgeBucketView
import RamBridge
import GraphMinor.Compute.PlanarityRamSolveList

/-! Key each original edge by an endpoint's owner, preferring the first
endpoint when it lies off all rings. Group the resulting edge IDs without
changing the vertex buckets. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical Plane Plane.Rotation

variable {n e f w : ℕ} {G : Rotation n e f} {s : State}

open Classical in
noncomputable def edgeKey (G : Rotation n e f) (off : Fin (n+1) → Prop)
    (own : Fin (n+1) → Fin (n+1)) (i : Fin e) : Fin (n+1) :=
  if off (G.tail (i,false)) then own (G.tail (i,false)) else own (G.tail (i,true))

private def firstEnd : Expr := .read 36 (.reg 633)
private def secondEnd : Expr := .read 37 (.reg 633)
private def markWord : Expr := .read 602 firstEnd
private def keyStep : Cmd :=
  .ite markWord (.write 630 (.reg 633) (.read 629 secondEnd))
    (.write 630 (.reg 633) (.read 629 firstEnd))

def edgeKeyProgram : Cmd :=
  .seq (.alloc 630 (.reg 37))
    (.seq (.assign 633 (.const 0)) (forUp 633 (.reg 37) keyStep))

def groupEdgesProgram : Cmd :=
  .seq edgeKeyProgram (.seq (.assign 620 (.reg 37)) edgeBucketProgram)

private theorem readReg {u : State} {r x : ℕ} (eq : u.regs r = x) (fit : x < 2^w) :
    (Expr.reg r).eval w u = some x := by simp [eq,fit]

private theorem store_key (off : Fin (n+1) → Prop) (own : Fin (n+1) → Fin (n+1))
    (i : Fin e) (ends : Endpoints s G) (loc : s.regs 633 = i.val)
    (cap : (s.arrs 630).length = e)
    (mark : ∃ v, (s.arrs 602)[(G.tail (i,false)).val]? = some v ∧ v < 2^w ∧
      (v = 0 ↔ off (G.tail (i,false))))
    (owners : ∀ x, (s.arrs 629)[x.val]? = some (own x).val)
    (fit : n+1+e+100 < 2^w) :
    Exec w keyStep s (s.writeArr 630 i.val (edgeKey G off own i).val) 8 := by
  have addr := readReg loc (show i.val < 2^w by omega)
  let x := G.tail (i,false)
  let y := G.tail (i,true)
  have nFit : n+1 < 2^w := by omega
  have left : firstEnd.eval w s = some x.val := eval_read addr (ends.2 (i,false)) (x.isLt.trans nFit)
  have right : secondEnd.eval w s = some y.val := eval_read addr (ends.2 (i,true)) (y.isLt.trans nFit)
  have keyLeft : (Expr.read 629 firstEnd).eval w s = some (own x).val :=
    eval_read left (owners x) ((own x).isLt.trans nFit)
  have keyRight : (Expr.read 629 secondEnd).eval w s = some (own y).val :=
    eval_read right (owners y) ((own y).isLt.trans nFit)
  obtain ⟨tag,read,tagFit,zero⟩ := mark
  have guard : markWord.eval w s = some tag := eval_read left read tagFit
  have room : i.val < (s.arrs 630).length := cap.symm ▸ i.isLt
  by_cases isOff : off x
  · have empty := zero.mpr isOff
    rw [empty] at guard
    have exactKey : edgeKey G off own i = own x := ite_eq_left isOff
    rw [exactKey]
    exact Exec.ite_false guard (.write addr keyLeft room)
  · have nonzero := mt zero.mp isOff
    have exactKey : edgeKey G off own i = own y := ite_eq_right isOff
    rw [exactKey]
    exact Exec.ite_true guard nonzero (.write addr keyRight room)

theorem ram_edge_keys (off : Fin (n+1) → Prop) (own : Fin (n+1) → Fin (n+1))
    (ends : Endpoints s G)
    (marks : ∀ x, ∃ v, (s.arrs 602)[x.val]? = some v ∧ v < 2^w ∧ (v = 0 ↔ off x))
    (owners : ∀ x, (s.arrs 629)[x.val]? = some (own x).val)
    (fit : n+1+e+100 < 2^w) :
    ∃ t time, Exec w edgeKeyProgram s t time ∧ time ≤ 16*e+6 ∧
      (t.arrs 630).length = e ∧ (∀ i : Fin e, (t.arrs 630)[i.val]? = some (edgeKey G off own i).val) ∧
      (∀ j, j ≠ 630 → t.arrs j = s.arrs j) ∧ ∀ j, j ≠ 633 → t.regs j = s.regs j := by
  let a := s.setArr 630 (List.replicate e 0)
  let init := a.setReg 633 0
  let I (k : ℕ) (u : State) :=
    u.regs 633 = k ∧ Endpoints u G ∧ (u.arrs 630).length = e ∧
    (∀ i : Fin e, i.val < k → (u.arrs 630)[i.val]? = some (edgeKey G off own i).val) ∧
    u.arrs 602 = s.arrs 602 ∧ u.arrs 629 = s.arrs 629
  have start : I 0 init := by
    refine ⟨by simp [init], ⟨ends.1,?_⟩, by simp [init,a], by simp, ?_,?_⟩
    · rintro ⟨i,b⟩
      cases b
      · simpa [init,a] using ends.2 (i,false)
      · simpa [init,a] using ends.2 (i,true)
    · simp [init,a]
    · simp [init,a]
  have eFit : e < 2^w := by omega
  have test (k : ℕ) (_ : k ≤ e) (u : State) (h : I k u) :
      u.regs 633 = k ∧ (Expr.reg 37).eval w u = some e :=
    ⟨h.1,readReg h.2.1.1 eFit⟩
  have step : ∀ k < e, ⦃I k⦄[w] keyStep
      ⦃fun t => I (k+1) (t.setReg 633 (k+1)) ∧ t.regs 633 = k⦄ ≤ fun _ => 8 := by
    rintro k hk u ⟨pos,endsU,cap,done,mark,ownArr⟩
    let i : Fin e := ⟨k,hk⟩
    let t := u.writeArr 630 k (edgeKey G off own i).val
    have run := store_key off own i endsU pos cap
      (by rw [mark]; exact marks _) (fun x => by rw [ownArr]; exact owners x) fit
    refine ⟨t,8,run,le_rfl,⟨by simp,⟨?_,?_⟩,?_,?_,?_,?_⟩,pos⟩
    · simpa [t] using endsU.1
    · rintro ⟨j,b⟩
      cases b
      · simpa [t] using endsU.2 (j,false)
      · simpa [t] using endsU.2 (j,true)
    · simpa [t] using cap
    · intro j hj
      simp only [t,State.setReg_arrs,State.writeArr_arrs_self]
      by_cases earlier : j.val < k
      · rw [List.getElem?_set_ne (Nat.ne_of_gt earlier)]
        exact done j earlier
      · have same : j = i := Fin.ext (show j.val = i.val by dsimp [i]; omega)
        subst j
        exact List.getElem?_set_self (cap.symm ▸ hk)
    · simpa [t] using mark
    · simpa [t] using ownArr
  obtain ⟨t,k,loop,cost,_,_,cap,keys,_,_⟩ :=
    Triple.forUp_const I e 8 (by omega) eFit test step _ start
  have alloc : Exec w (.alloc 630 (.reg 37)) s a (1+e) := .alloc (readReg ends.1 eFit)
  have boot : Exec w (.assign 633 (.const 0)) a init 2 := exec_setc (by omega)
  have run : Exec w edgeKeyProgram s t (1+e+(2+k)) := alloc.seq (boot.seq loop)
  change k ≤ 3+e*15 at cost
  refine ⟨t,_,run,by omega,cap,fun i => keys i i.isLt,?_ ,?_⟩
  · intro j ne
    apply run.arrs_eq_of_not_mem_writtenArrs
    simp [edgeKeyProgram,keyStep,forUp,ne]
  · intro j ne
    apply run.regs_eq_of_not_mem_writtenRegs
    simp [edgeKeyProgram,keyStep,forUp,ne]

theorem ram_group_edges (off : Fin (n+1) → Prop) (own : Fin (n+1) → Fin (n+1))
    (order : s.regs 30 = n+1) (ends : Endpoints s G)
    (marks : ∀ x, ∃ v, (s.arrs 602)[x.val]? = some v ∧ v < 2^w ∧ (v = 0 ↔ off x))
    (owners : ∀ x, (s.arrs 629)[x.val]? = some (own x).val)
    (width : n+1+e+100 < 2^w) :
    ∃ t time, Exec w groupEdgesProgram s t time ∧ time ≤ 125*(n+1+e+1) ∧
      (t.arrs 630).length = e ∧ (∀ i : Fin e, (t.arrs 630)[i.val]? = some (edgeKey G off own i).val) ∧
      EdgeGrouped (edgeKey G off own) t ∧
      (∀ j, j < 630 ∨ 635 < j → t.arrs j = s.arrs j) ∧
      ∀ j, j < 620 ∨ 639 < j → t.regs j = s.regs j := by
  obtain ⟨u,k,first,ka,cap,keys,arrs,regs⟩ := ram_edge_keys off own ends marks owners width
  let ready := u.setReg 620 e
  have size : u.regs 37 = e := (regs 37 (by decide)).trans ends.1
  have boot : Exec w (.assign 620 (.reg 37)) u ready 2 :=
    .assign (readReg size (by omega))
  have orderR : ready.regs 30 = n+1 := by
    exact (State.setReg_regs_ne _ _ (by decide)).trans ((regs 30 (by decide)).trans order)
  obtain ⟨t,l,second,kb,grouped,other,otherRegs⟩ :=
    ram_edge_buckets (edgeKey G off own) orderR (by simp [ready]) keys width
  refine ⟨t,_,first.seq (boot.seq second),by omega,?_,?_,grouped,?_,?_⟩
  · rw [other 630 (by decide)]
    exact cap
  · intro i
    rw [other 630 (by decide)]
    exact keys i
  · intro j outside
    have ne : j ≠ 630 := by
      rcases outside with h | h
      · exact h.ne
      · exact ((by decide : 630 < 635).trans h).ne.symm
    exact (other j (outside.imp (fun lo => lo.trans (by decide : 630 < 631)) id)).trans (arrs j ne)
  · intro j outside
    have ne (r : ℕ) (lo : 620 ≤ r) (hi : r ≤ 639) : j ≠ r := by
      rcases outside with low | high
      · exact (low.trans_le lo).ne
      · exact (hi.trans_lt high).ne.symm
    exact (otherRegs j (outside.imp (fun lo => lo.trans (by decide : 620 < 621))
      (fun hi => (by decide : 625 < 639).trans hi))).trans
      ((State.setReg_regs_ne _ _ (ne 620 le_rfl (by decide))).trans
        (regs j (ne 633 (by decide) (by decide))))

end DFlat.Ram.Peel
