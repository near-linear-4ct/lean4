import RamCycleMembership

/-! Decode the selected short cycles, then index their boundary vertices
in the original numbering. -/

namespace DFlat.Ram.CycleUnpack
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical Local Plane Plane.Rotation

variable {n e f w : ℕ} {G : Rotation n e f} {s : State}

private def readCycles (b : Arr) : Cmd :=
  .seq (.assign 600 (.reg 145))
    (.seq (.alloc 600 (.reg 600))
      (.seq (.alloc 601 (.op .mul (.const 5) (.reg 600)))
        (.seq (.assign 491 (.const 0))
          (.seq (.assign 601 (.const 0)) (forUp 601 (.reg 600) (parseCycle b))))))

def unpackCycles (b : Arr) : Cmd := .seq (readCycles b) markMembers

private theorem marks_short (t : G.Triangulated) (r : G.Rows) (l : List (Plane.Dart e))
    (short : l.length ≤ 5) (low : ∀ x ∈ l.map G.tail, t.graph.degree x ≤ 12) :
    (cycleEntry r l).marks.length ≤ 65 := by
  change ((l.map G.tail).flatMap (neighbourhood r)).length ≤ 65
  have bound : ((l.map G.tail).flatMap (neighbourhood r)).length ≤ 13*(l.map G.tail).length := by
    apply Charge.flatBound
    intro x hx
    have := low x hx
    simp [neighbourhood,r.size t]
    omega
  simp only [List.length_map] at bound
  omega

private theorem read_cycles (r : G.Rows) (ds : List (List (Plane.Dart e))) (b : Arr)
    (bLarge : 700 < b) (wire : Written s b (ds.map (cycleEntry r)))
    (short : ∀ l ∈ ds, l.length ≤ 5) (marks : ∀ l ∈ ds, (cycleEntry r l).marks.length ≤ 65)
    (width : 5*ds.length+2*e+50 < 2^w) (words : s.regs 147 < 2^w) :
    ∃ t time, Exec w (readCycles b) s t time ∧ time ≤ 1213*ds.length+13 ∧
      Rings G ds t ∧ (∀ j, j ≠ 600 → j ≠ 601 → t.arrs j = s.arrs j) ∧
      ∀ j, j ≠ 491 → j ≠ 492 → j ≠ 600 → j ≠ 601 → t.regs j = s.regs j := by
  let stream (l : List (List (Plane.Dart e))) := l.flatMap (fun l => emitOne (cycleEntry r l))
  let extra := (s.arrs b).drop (s.regs 147)
  have count : s.regs 145 = ds.length := by simpa using wire.1
  have used : s.regs 147 = (stream ds).length := by
    simpa [stream,List.flatMap_map,Function.comp_def] using wire.2.1
  have output : (s.arrs b).take (s.regs 147) = stream ds := by
    simpa [stream,List.flatMap_map,Function.comp_def] using wire.2.2
  have ne600 : b ≠ 600 := Nat.ne_of_gt ((by decide : 600 < 700).trans bLarge)
  have ne601 : b ≠ 601 := Nat.ne_of_gt ((by decide : 601 < 700).trans bLarge)
  let Inv (i : ℕ) (u : State) :=
    u.regs 601 = i ∧ u.regs 600 = ds.length ∧
    u.regs 491+(stream (ds.drop i)).length = s.regs 147 ∧
    (u.arrs b).drop (u.regs 491) = stream (ds.drop i) ++ extra ∧
    (u.arrs 600).length = ds.length ∧ (u.arrs 601).length = 5*ds.length ∧
    (∀ j : Fin ds.length, j.val < i → (u.arrs 600)[j.val]? = some (ds.get j).length) ∧
    (∀ (j : Fin ds.length), j.val < i → ∀ k : Fin (ds.get j).length,
      (u.arrs 601)[5*j.val+k.val]? = some (idx ((ds.get j).get k))) ∧
    (∀ j, j ≠ 600 → j ≠ 601 → u.arrs j = s.arrs j) ∧
    ∀ j, j ≠ 491 → j ≠ 492 → j ≠ 600 → j ≠ 601 → u.regs j = s.regs j
  let a := s.setReg 600 ds.length
  let v := a.setArr 600 (List.replicate ds.length 0)
  let c := v.setArr 601 (List.replicate (5*ds.length) 0)
  let u := c.setReg 491 0
  let init := u.setReg 601 0
  have start : Inv 0 init := by
    refine ⟨by simp [init], by simp [init,u,c,v,a], by simpa [init,u] using used.symm,
      ?_, by simp [init,u,c,v], by simp [init,u,c], by simp, by simp, ?_, ?_⟩
    · simp only [init,u,State.setReg_arrs,State.setReg_regs_ne _ _ (by decide : (491:ℕ) ≠ 601),
        State.setReg_regs_self,List.drop_zero]
      rw [show c.arrs b = s.arrs b by simp [c,v,a,ne600,ne601], ← output]
      exact (List.take_append_drop _ _).symm
    · intro j h₁ h₂; simp [init,u,c,v,a,h₁,h₂]
    · intro j h₁ _ h₃ h₄; simp [init,u,c,v,a,h₁,h₃,h₄]
  have fitM : ds.length < 2^w := by omega
  have test (i : ℕ) (_ : i ≤ ds.length) (u : State) (h : Inv i u) :
      u.regs 601 = i ∧ (Expr.reg 600).eval w u = some ds.length :=
    ⟨h.1, by simp [h.2.1,fitM]⟩
  have body : ∀ i < ds.length, ⦃Inv i⦄[w] parseCycle b
      ⦃fun t => Inv (i+1) (t.setReg 601 (i+1)) ∧ t.regs 601 = i⦄ ≤ fun _ => 1200 := by
    rintro i hi u ⟨cursor, total, off, data, sizeL, sizeD, lengths, darts, arrays, registers⟩
    let ix : Fin ds.length := ⟨i,hi⟩
    let l := ds.get ix
    have tail : ds.drop i = l :: ds.drop (i+1) := List.drop_eq_getElem_cons hi
    rw [tail] at off data
    simp only [stream,List.flatMap_cons,List.length_append,List.append_assoc] at off data
    obtain ⟨t,k,run,cost,ptr,outL,outD,new,other,arr,regs⟩ := parse_cycle (w := w)
      bLarge r l (stream (ds.drop (i+1)) ++ extra) i cursor (by omega) (by omega)
      (short _ (ds.get_mem ix)) (marks _ (ds.get_mem ix)) data (by omega) (by omega)
    refine ⟨t,k,run,cost,⟨by simp, ?_, ?_, ?_, ?_, outD.trans sizeD, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa using (regs 600 (by decide) (by decide)).trans total
    · rw [State.setReg_regs_ne _ _ (by decide), ptr, Nat.add_assoc, off]
    · rw [State.setReg_arrs, State.setReg_regs_ne _ _ (by decide), arr b ne600 ne601,
        ptr, ← List.drop_drop, data, List.drop_left]
    · rw [State.setReg_arrs,outL,List.length_set,sizeL]
    · intro j hj
      rw [State.setReg_arrs,outL]
      by_cases same : j.val = i
      · have eq : j = ix := Fin.ext same
        subst j
        exact List.getElem?_set_self (sizeL.symm ▸ hi)
      · rw [List.getElem?_set_ne (Ne.symm same)]
        exact lengths j (by omega)
    · intro j hj k
      rw [State.setReg_arrs]
      by_cases earlier : j.val < i
      · have small := short _ (ds.get_mem j)
        rw [other (5*j.val+k.val) (.inl (by omega))]
        exact darts j earlier k
      · have eq : j = ix := Fin.ext (show j.val = ix.val by dsimp [ix]; omega)
        subst j
        exact new k.val k.isLt
    · intro j h₁ h₂
      exact (arr j h₁ h₂).trans (arrays j h₁ h₂)
    · intro j h₁ h₂ h₃ h₄
      rw [State.setReg_regs_ne _ _ h₄, regs j h₁ h₂]
      exact registers j h₁ h₂ h₃ h₄
    · exact (regs 601 (by decide) (by decide)).trans cursor
  obtain ⟨t,tL,loop,cost,_,countT,_,_,_,_,lens,darts,arrays,registers⟩ :=
    Triple.forUp_const Inv ds.length 1200 (by omega) fitM test body _ start
  have load : Exec w (.assign 600 (.reg 145)) s a 2 :=
    .assign (by simp [count,fitM])
  have readA : (Expr.reg 600).eval w a = some ds.length := by simp [a,fitM]
  have readV : (Expr.reg 600).eval w v = some ds.length := readA
  have allocL : Exec w (.alloc 600 (.reg 600)) a v (1+ds.length) := .alloc readA
  have allocD : Exec w (.alloc 601 (.op .mul (.const 5) (.reg 600))) v c (3+5*ds.length) :=
    .alloc ((eval_op (eval_const (show 5 < 2^w by omega)) readV).trans
      (checkWord_of_lt (by omega)))
  have zeroP : Exec w (.assign 491 (.const 0)) c u 2 := exec_setc (by omega)
  have zeroI : Exec w (.assign 601 (.const 0)) u init 2 := exec_setc (by omega)
  have run : Exec w (readCycles b) s t (2+((1+ds.length)+((3+5*ds.length)+(2+(2+tL))))) :=
    load.seq (allocL.seq (allocD.seq (zeroP.seq (zeroI.seq loop))))
  change tL ≤ 3+ds.length*1207 at cost
  exact ⟨t,_,run,by omega,⟨countT,fun i => lens i i.isLt,fun i => darts i i.isLt⟩,arrays,registers⟩

theorem ram_cycle_unpack (r : G.Rows) (tri : G.Triangulated) (ds : List (List (Plane.Dart e)))
    (good : ∀ l ∈ ds, G.Obstructing l ∧ G.Chordless l ∧
      ∀ x ∈ l.map G.tail, tri.graph.degree x ≤ 12)
    (apart : Laminar.Apart G ds) (ends : Endpoints s G) (order : s.regs 30 = n+1)
    {b : Arr} (bLarge : 700 < b) (wire : Written s b (ds.map (cycleEntry r)))
    (width : 20*(n+1)+2*e+100 < 2^w) (words : s.regs 147 < 2^w) :
    ∃ t time, Exec w (unpackCycles b) s t time ∧ time ≤ 2000*(n+1) ∧ Tables G ds t ∧
      (∀ j, j ≠ 600 → j ≠ 601 → j ≠ 602 → t.arrs j = s.arrs j) ∧
      ∀ j, j ≠ 491 → j ≠ 492 → j ≠ 600 → j ≠ 601 → j ≠ 603 → j ≠ 604 →
        t.regs j = s.regs j := by
  have count := cycle_count_le (fun l hl => (good l hl).1) apart
  have short (l) (hl : l ∈ ds) := (good l hl).1.2.1
  have marks (l) (hl : l ∈ ds) := marks_short tri r l (short l hl) (good l hl).2.2
  obtain ⟨u,a,read,ta,rings,arrU,regsU⟩ :=
    read_cycles (w := w) r ds b bLarge wire short marks (by omega) words
  have stored : Endpoints u G := by
    refine ⟨(regsU 37 (by decide) (by decide) (by decide) (by decide)).trans ends.1, ?_⟩
    rintro ⟨i,bit⟩
    cases bit
    · change (u.arrs 36)[i.val]? = _
      rw [arrU 36 (by decide) (by decide)]
      exact ends.2 (i,false)
    · change (u.arrs 37)[i.val]? = _
      rw [arrU 37 (by decide) (by decide)]
      exact ends.2 (i,true)
  obtain ⟨t,c,mark,tc,out,arrT,regsT⟩ :=
    mark_members (w := w) rings short apart stored
      ((regsU 30 (by decide) (by decide) (by decide) (by decide)).trans order) (by omega)
  exact ⟨t,_,read.seq mark,by omega,out,
    fun j h₀ h₁ h₂ => (arrT j h₂).trans (arrU j h₀ h₁),
    fun j h₀ h₁ h₂ h₃ h₄ h₅ => (regsT j h₃ h₄ h₅).trans (regsU j h₀ h₁ h₂ h₃)⟩

end DFlat.Ram.CycleUnpack
