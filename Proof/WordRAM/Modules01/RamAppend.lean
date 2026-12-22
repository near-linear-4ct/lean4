import GraphMinor.Compute.Logic
import GraphMinor.Compute.PlanarityRamPrefix
import GraphMinor.Compute.PlanarityRamSolveList

/-! Append an entire scratch array at the cursor in a preallocated array. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

private def appendStep (a b : Arr) : Cmd :=
  .seq (.write b (.reg 136) (.read a (.reg 137)))
    (.assign 136 (.op .add (.reg 136) (.const 1)))

/-- Copy the source in order, advancing the cursor in register 136. -/
def appendProgram (a b : Arr) : Cmd :=
  .seq (.assign 137 (.const 0)) (forUp 137 (.len a) (appendStep a b))

theorem ram_append {a b : Arr} (ne : a ≠ b) {w : ℕ} {s : State}
    (room : s.regs 136 + (s.arrs a).length ≤ (s.arrs b).length)
    (small : (s.arrs b).length + 2 < 2^w)
    (fits : ∀ x ∈ s.arrs a, x < 2^w) :
    ∃ t k, Exec w (appendProgram a b) s t k ∧ k ≤ 40*((s.arrs a).length+1) ∧
      t.regs 136 = s.regs 136 + (s.arrs a).length ∧
      (t.arrs b).length = (s.arrs b).length ∧
      (t.arrs b).take (t.regs 136) = (s.arrs b).take (s.regs 136) ++ s.arrs a ∧
      (∀ j, j ≠ b → t.arrs j = s.arrs j) ∧
      ∀ j : ℕ, j ≠ 136 → j ≠ 137 → t.regs j = s.regs j := by
  let src := s.arrs a
  let cap := (s.arrs b).length
  let offset := s.regs 136
  let pref := (s.arrs b).take offset
  have enough : offset + src.length ≤ cap := room
  have capFit : cap + 2 < 2^w := small
  have lengthFit : src.length < 2^w := by omega
  have lengthPref : pref.length = offset := by
    simp [pref,List.length_take,Nat.min_eq_left (show offset ≤ cap by omega),cap]
  let I (i : ℕ) (t : State) : Prop :=
    t.regs 137 = i ∧ t.regs 136 = offset+i ∧ t.arrs a = src ∧
      PrefixAt t b cap (pref ++ src.take i)
  have start : I 0 (s.setReg 137 0) := by
    refine ⟨rfl,rfl,rfl,?_⟩
    simp only [List.take_zero,List.append_nil]
    exact ⟨rfl,by omega,by rw [lengthPref]; rfl⟩
  have step : ∀ i < src.length, ⦃I i⦄[w] appendStep a b
      ⦃fun t => I (i+1) (t.setReg 137 (i+1)) ∧ t.regs 137 = i⦄ ≤ fun _ => 8 := by
    rintro i hi t ⟨index,cursor,data,written⟩
    have evalIndex : (Expr.reg 137).eval w t = some i :=
      by simp [index,show i < 2^w by omega]
    have evalCursor : (Expr.reg 136).eval w t = some (offset+i) :=
      by simp [cursor,show offset+i < 2^w by omega]
    have evalValue : (Expr.read a (.reg 137)).eval w t = some src[i] :=
      eval_read evalIndex (by rw [data,List.getElem?_eq_getElem hi])
        (fits _ (List.getElem_mem hi))
    have space : offset+i < (t.arrs b).length := by rw [written.1]; omega
    have write := Exec.write evalCursor evalValue space
    let u := t.writeArr b (offset+i) src[i]
    have nextValue : (Expr.op .add (.reg 136) (.const 1)).eval w u =
        some (offset+i+1) :=
      (eval_op evalCursor (eval_const (show 1 < 2^w by omega))).trans
        (binop_add (show offset+i+1 < 2^w by omega))
    have currentLen : (pref ++ src.take i).length = offset+i := by
      simp [lengthPref,List.length_take,Nat.min_eq_left (Nat.le_of_lt hi)]
    have nextPrefix := written.write_end (by rw [currentLen]; omega) src[i]
    rw [currentLen,List.append_assoc,← List.take_succ_eq_append_getElem hi] at nextPrefix
    refine ⟨_,8,write.seq (Exec.assign nextValue),le_rfl,⟨rfl,?_,?_,nextPrefix⟩,index⟩
    · change offset+i+1 = offset+(i+1)
      omega
    · exact (State.writeArr_arrs_ne _ _ _ ne).trans data
  have test (i) (_ : i ≤ src.length) (t : State) (h : I i t) :
      t.regs 137 = i ∧ (Expr.len a).eval w t = some src.length :=
    ⟨h.1,by simp [h.2.2.1,lengthFit]⟩
  obtain ⟨t,k,loop,cost,_,cursor,_,prefAt⟩ :=
    Triple.forUp_const I src.length 8 (by omega) lengthFit test step _ start
  change k ≤ 3+src.length*15 at cost
  have boot := exec_setc (s := s) (dst := 137) (show 0 < 2^w by omega)
  have run : Exec w (appendProgram a b) s t (2+k) := boot.seq loop
  rw [List.take_length] at prefAt
  have fullLen : (pref ++ src).length = offset + src.length := by simp [lengthPref]
  refine ⟨t,_,run,by change 2+k ≤ 40*(src.length+1); omega,cursor,prefAt.1,?_,?_,?_⟩
  · rw [cursor,← fullLen]
    exact prefAt.2.2
  · intro j h
    apply run.arrs_eq_of_not_mem_writtenArrs
    simpa [appendProgram,appendStep,forUp] using h
  · intro j h₁ h₂
    apply run.regs_eq_of_not_mem_writtenRegs
    simp [appendProgram,appendStep,forUp,h₁,h₂]

#print axioms ram_append

end DFlat.Ram.Physical
