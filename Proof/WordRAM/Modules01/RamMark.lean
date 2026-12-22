import RamPacket

/-! Mark the interior vertices of an accepted record. The first packet
lists vertex IDs, and its closing tag determines where the scan ends. -/

namespace DFlat.Ram.Local
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

private def markBody (a : Arr) : Cmd :=
  .seq (.write 225 (.read a (.op .add (.reg 139) (.const 1))) (.const 1))
    (.assign 139 (.op .add (.reg 139) (.const 2)))

private def markLoop (a : Arr) : Cmd := .while (.read a (.reg 139)) (markBody a)

/-- A nonempty scratch array represents one acceptance, including when
the packet of vertex IDs is empty. -/
def markProgram (a : Arr) : Cmd :=
  .ite (.len a)
    (.seq (.assign 139 (.const 0))
      (.seq (markLoop a) (.assign 138 (.op .add (.reg 138) (.const 1)))))
    .skip

private theorem packet_length (xs : List ℕ) : (packet xs).length = 2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (1 :: x :: packet xs).length = _
    simp only [List.length_cons,ih]
    omega

private theorem mark_loop {a : Arr} (different : a ≠ 225) {w : ℕ} {s : State}
    {marks data : List ℕ}
    (layout : (s.arrs a).drop (s.regs 139) = packet marks ++ data)
    (scratchFits : (s.arrs a).length + 10 < 2^w)
    (marksFit : (s.arrs 225).length + 10 < 2^w)
    (valid : ∀ x ∈ marks, x < (s.arrs 225).length) :
    ∃ t k, Exec w (markLoop a) s t k ∧ k ≤ 12*marks.length+2 ∧
      (t.arrs 225).length = (s.arrs 225).length ∧
      ∀ j < (s.arrs 225).length,
        (t.arrs 225)[j]? = if j ∈ marks then some 1 else (s.arrs 225)[j]? := by
  have lengthEq (qs : List ℕ) (t : State)
      (h : (t.arrs a).drop (t.regs 139) = packet qs ++ data) :
      (t.arrs a).length - t.regs 139 = 2*qs.length+1+data.length := by
    simpa only [List.length_drop,List.length_append,packet_length] using congrArg List.length h
  induction marks generalizing s with
  | nil =>
    have bound := lengthEq [] s layout
    have cursor : (Expr.reg 139).eval w s = some (s.regs 139) :=
      eval_reg (by omega)
    have first : (s.arrs a)[s.regs 139]? = some 0 := by
      have h := congrArg (fun ws : List ℕ => ws[0]?) layout
      rw [List.getElem?_drop,Nat.add_zero] at h
      exact h
    have cond := eval_read cursor first (show 0 < 2^w by omega)
    exact ⟨s,2,Exec.while_false cond,by simp,rfl,by simp⟩
  | cons x xs ih =>
    have bound := lengthEq (x :: xs) s layout
    have index : s.regs 139 + 2 < (s.arrs a).length := by
      simp only [List.length_cons] at bound
      omega
    have cursor : (Expr.reg 139).eval w s = some (s.regs 139) :=
      eval_reg (by omega)
    have first : (s.arrs a)[s.regs 139]? = some 1 := by
      have h := congrArg (fun ws : List ℕ => ws[0]?) layout
      rw [List.getElem?_drop,Nat.add_zero] at h
      exact h
    have second : (s.arrs a)[s.regs 139+1]? = some x := by
      have h := congrArg (fun ws : List ℕ => ws[1]?) layout
      rw [List.getElem?_drop] at h
      exact h
    have xBound := valid x List.mem_cons_self
    have address : (Expr.op .add (.reg 139) (.const 1)).eval w s = some (s.regs 139+1) :=
      (eval_op cursor (eval_const (by omega))).trans (binop_add (by omega))
    have cond := eval_read cursor first (show 1 < 2^w by omega)
    have write := Exec.write (a := 225) (eval_read address second (by omega))
      (eval_const (n := 1) (show 1 < 2^w by omega)) xBound
    let u := (s.writeArr 225 x 1).setReg 139 (s.regs 139+2)
    have advance : (Expr.op .add (.reg 139) (.const 2)).eval w (s.writeArr 225 x 1) =
        some (s.regs 139+2) :=
      (eval_op cursor (eval_const (by omega))).trans (binop_add (by omega))
    have body : Exec w (markBody a) s u 10 := write.seq (Exec.assign advance)
    have source : u.arrs a = s.arrs a := State.writeArr_arrs_ne _ _ _ different
    have len : (u.arrs 225).length = (s.arrs 225).length := by simp [u]
    have next : (u.arrs a).drop (u.regs 139) = packet xs ++ data := by
      rw [source,show u.regs 139 = s.regs 139+2 from State.setReg_regs_self _ _ _,
        ← List.drop_drop,layout]
      rfl
    obtain ⟨t,k,loop,cost,tLen,pointwise⟩ := ih next (by rwa [source]) (by rwa [len])
      (fun v h => len.symm ▸ valid v (List.mem_cons_of_mem _ h))
    refine ⟨t,_,Exec.while_true cond (by decide) body loop,?_,tLen.trans len,?_⟩
    · change 2+10+k ≤ 12*(x :: xs).length+2
      simp only [List.length_cons]
      omega
    · intro j hj
      rw [pointwise j (by rwa [len])]
      change (if j ∈ xs then some 1 else ((s.arrs 225).set x 1)[j]?) = _
      by_cases eq : x = j
      · subst j
        simp [List.getElem?_set_self xBound]
      · rw [List.getElem?_set_ne eq]
        simp [List.mem_cons,Ne.symm eq]

theorem ram_mark {a : Arr} (above : 225 < a) {w : ℕ} {s : State} {marks data : List ℕ}
    (layout : s.arrs a = packet marks ++ packet data)
    (scratchFits : (s.arrs a).length + 10 < 2^w)
    (marksFit : (s.arrs 225).length + 10 < 2^w)
    (countFits : s.regs 138 + 1 < 2^w)
    (valid : ∀ x ∈ marks, x < (s.arrs 225).length) :
    ∃ t k, Exec w (markProgram a) s t k ∧ k ≤ 100*((s.arrs a).length+1) ∧
      t.regs 138 = s.regs 138+1 ∧ (t.arrs 225).length = (s.arrs 225).length ∧
      (∀ j < (s.arrs 225).length,
        (t.arrs 225)[j]? = if j ∈ marks then some 1 else (s.arrs 225)[j]?) ∧
      (∀ j, j ≠ 225 → t.arrs j = s.arrs j) ∧
      ∀ j : ℕ, j ≠ 138 → j ≠ 139 → t.regs j = s.regs j := by
  have different : a ≠ 225 := Nat.ne_of_gt above
  have size : (s.arrs a).length = (2*marks.length+1) + (2*data.length+1) := by
    rw [layout,List.length_append,packet_length,packet_length]
  have guard : (Expr.len a).eval w s = some (s.arrs a).length := by
    simp [checkWord_of_lt (show (s.arrs a).length < 2^w by omega)]
  have init := exec_setc (s := s) (dst := 139) (show 0 < 2^w by omega)
  have start : ((s.setReg 139 0).arrs a).drop ((s.setReg 139 0).regs 139) =
      packet marks ++ packet data := by simpa using layout
  obtain ⟨u,k,loop,cost,len,marked⟩ := mark_loop different start scratchFits marksFit valid
  have count : u.regs 138 = s.regs 138 := by
    exact loop.regs_eq_of_not_mem_writtenRegs (by simp [markLoop,markBody])
  have inc : (Expr.op .add (.reg 138) (.const 1)).eval w u = some (s.regs 138+1) := by
    exact (eval_op (by rw [← count]; exact eval_reg (by omega))
      (eval_const (by omega))).trans (binop_add countFits)
  let t := u.setReg 138 (s.regs 138+1)
  have run : Exec w (markProgram a) s t (1+(2+(k+4))) :=
    Exec.ite_true guard (by omega) (init.seq (loop.seq (Exec.assign inc)))
  refine ⟨t,_,run,by omega,rfl,len,marked,?_,?_⟩
  · intro j h
    exact run.arrs_eq_of_not_mem_writtenArrs (by simp [markProgram,markLoop,markBody,h])
  · intro j h₁ h₂
    exact run.regs_eq_of_not_mem_writtenRegs (by simp [markProgram,markLoop,markBody,h₁,h₂])

/-- A rejected candidate leaves the entire machine state unchanged. -/
theorem ram_mark_empty {a : Arr} {w : ℕ} {s : State} (layout : s.arrs a = [])
    (scratchFits : (s.arrs a).length + 10 < 2^w) : Exec w (markProgram a) s s 2 := by
  exact Exec.ite_false (by simp [layout,checkWord_of_lt (show 0 < 2^w by omega)]) (.skip s)

#print axioms ram_mark
#print axioms ram_mark_empty

end DFlat.Ram.Local
