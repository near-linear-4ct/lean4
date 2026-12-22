import RamPaletteSelect
import RamRebase

/-! The palette search uses only fixed register assignments and reads
of the saved palette and the given boundary. -/
namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

private def rawColor (p : Fin 7) (j : ℕ) : Expr :=
  .read 690 (.op .add (.op .add (.op .mul (.const p.val) (.reg 690)) (.reg 677)) (.const j))

private def colorTerm (raw : Expr) (perm : Fin 4 → Fin 4) (x : Fin 4) : Expr :=
  .op .mul (.const (perm x).val) (.op .eq raw (.const x.val))

private def renamed (raw : Expr) (perm : Fin 4 → Fin 4) : Expr :=
  .op .add (.op .add (colorTerm raw perm 0) (colorTerm raw perm 1))
    (.op .add (colorTerm raw perm 2) (colorTerm raw perm 3))

private theorem eval_color_term (i : BoundaryMemory) (raw : Expr)
    (perm : Fin 4 → Fin 4) (x q : Fin 4) (word : raw.eval i.w i.words = some q.val) :
    (colorTerm raw perm x).eval i.w i.words = some (if q = x then (perm x).val else 0) := by
  have wide := i.above
  have cond := (eval_op (bop:=.eq) word (eval_const (x.isLt.trans (by omega)))).trans
    (binop_eq (show 1 < 2^i.w by omega))
  by_cases h : q = x
  · rw [ite_eq_left (congrArg Fin.val h)] at cond
    simpa [colorTerm,h] using LookupEval.mul
      (eval_const ((perm x).isLt.trans (show 4 < 2^i.w by omega))) cond
      (show (perm x).val*1 < 2^i.w by simpa using (perm x).isLt.trans (show 4 < 2^i.w by omega))
  · rw [ite_eq_right (fun eq => h (Fin.ext eq))] at cond
    simpa [colorTerm,h] using LookupEval.mul
      (eval_const ((perm x).isLt.trans (show 4 < 2^i.w by omega))) cond
      (show (perm x).val*0 < 2^i.w by omega)

private theorem eval_renamed (i : BoundaryMemory) (raw : Expr)
    (perm : Fin 4 → Fin 4) (q : Fin 4) (word : raw.eval i.w i.words = some q.val) :
    (renamed raw perm).eval i.w i.words = some (perm q).val := by
  have wide := i.above
  have val (x : Fin 4) : (if q = x then (perm x).val else 0) < 4 := by
    split
    · exact (perm x).isLt
    · decide
  have check := LookupEval.add
    (LookupEval.add (eval_color_term i raw perm 0 q word) (eval_color_term i raw perm 1 q word)
      (Nat.lt_trans (Nat.add_lt_add (val 0) (val 1)) (show 8 < 2^i.w by omega)))
    (LookupEval.add (eval_color_term i raw perm 2 q word) (eval_color_term i raw perm 3 q word)
      (Nat.lt_trans (Nat.add_lt_add (val 2) (val 3)) (show 8 < 2^i.w by omega)))
    (Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add (val 0) (val 1)) (Nat.add_lt_add (val 2) (val 3)))
      (show 16 < 2^i.w by omega))
  fin_cases q <;> simpa [renamed] using check

private def checkAt (p : Candidate) (j : ℕ) : Cmd :=
  .ite (.op .lt (.const j) (.reg 676))
    (.assign 680 (.op .eq (renamed (rawColor p.1 j) p.2) (.read 693 (.const j))))
    (.assign 680 (.const 1))

private theorem ram_check_at (i : BoundaryMemory) (p : Candidate) (j : ℕ)
    (jp : j < 5) (live : p.1.val < i.count) :
    let ok := !decide (j < i.length) || decide (p.2 (i.saved p.1.val j) = i.given j)
    ∃ time ≤ 270, Exec i.w (checkAt p j) i.words (i.words.setReg 680 ok.toNat) time := by
  dsimp only
  have wide := i.above
  have hsize := i.short
  have test := (eval_op (bop:=.lt) (eval_const (s:=i.words) (show j < 2^i.w by omega))
    (LookupEval.reg i.lengthAt (by omega))).trans (binop_lt (show 1 < 2^i.w by omega))
  by_cases h : j < i.length
  · rw [ite_eq_left h] at test
    have fit := i.fit
    have product := Nat.mul_le_mul_right i.stride p.1.isLt.le
    have address : (Expr.op .add (.op .add (.op .mul (.const p.1.val) (.reg 690)) (.reg 677)) (.const j)).eval
        i.w i.words = some (p.1.val*i.stride+i.start+j) :=
      LookupEval.add (LookupEval.add (LookupEval.mul (eval_const (p.1.isLt.trans (by omega)))
        (LookupEval.reg i.strideAt (by omega)) (by omega)) (LookupEval.reg i.startAt (by omega)) (by omega))
        (eval_const (by omega)) (by omega)
    have saved : (rawColor p.1 j).eval i.w i.words = some (i.saved p.1.val j).val :=
      eval_read address (i.savedAt _ _ live h) ((i.saved _ _).isLt.trans (by omega))
    have given : (Expr.read 693 (.const j)).eval i.w i.words = some (i.given j).val :=
      eval_read (eval_const (by omega)) (i.givenAt _ h) ((i.given j).isLt.trans (by omega))
    have agree := (eval_op (bop:=.eq) (eval_renamed i _ p.2 _ saved) given).trans
      (binop_eq (show 1 < 2^i.w by omega))
    have boolToNat (q : Bool) : q.toNat = if q then 1 else 0 := by cases q <;> rfl
    have out : (Expr.op .eq (renamed (rawColor p.1 j) p.2) (.read 693 (.const j))).eval i.w i.words =
        some ((!decide (j < i.length) || decide (p.2 (i.saved p.1.val j) = i.given j)).toNat) := by
      simpa [h,boolToNat,Fin.val_inj] using agree
    exact ⟨_,by simp [renamed,colorTerm,rawColor,Expr.cost],.ite_true test (by decide) (.assign out)⟩
  · rw [ite_eq_right h] at test
    have set : Exec i.w (.assign 680 (.const 1)) i.words
        (i.words.setReg 680 ((!decide (j < i.length) || decide (p.2 (i.saved p.1.val j) = i.given j)).toNat)) 2 := by
      simpa [h] using exec_setc (s:=i.words) (dst:=680) (show 1 < 2^i.w by omega)
    exact ⟨5,by decide,.ite_false test set⟩

private def checks (p : Candidate) : List Nat → Cmd
  | [] => .assign 680 (.const 1)
  | j::js => .seq (checkAt p j) (.ite (.reg 680) (checks p js) .skip)

private def allMatch (i : BoundaryMemory) (p : Candidate) (js : List Nat) : Bool :=
  js.all fun j => !decide (j < i.length) || decide (p.2 (i.saved p.1.val j) = i.given j)

private theorem set_twice (s : State) (r x y : ℕ) :
    (s.setReg r x).setReg r y = s.setReg r y := by
  apply State.ext
  · funext j
    by_cases eq : j = r <;> simp [eq]
  · rfl

private theorem ram_checks (p : Candidate) (js : List Nat) (small : ∀ j ∈ js, j < 5)
    (i : BoundaryMemory) (live : p.1.val < i.count) :
    ∃ time ≤ 275*js.length+2, Exec i.w (checks p js) i.words (i.words.setReg 680 (allMatch i p js).toNat) time := by
  induction js generalizing i with
  | nil => exact ⟨2,by simp,exec_setc (by have := i.above; omega)⟩
  | cons j js ih =>
    let ok := !decide (j < i.length) || decide (p.2 (i.saved p.1.val j) = i.given j)
    let a := i.words.setReg 680 ok.toNat
    obtain ⟨time,tm,run⟩ := ram_check_at i p j (small _ List.mem_cons_self) live
    let after := i.rebase a (PaletteFrame.setReg (by decide))
    cases h : ok
    · have guard : (Expr.reg 680).eval i.w a = some 0 := LookupEval.reg
        (by simp [a,h]) (by have := i.above; omega)
      have value : allMatch i p (j::js) = false := by
        change (ok && allMatch i p js) = false
        simp [h]
      refine ⟨time+2,by simp; omega,?_⟩
      rw [value]
      rw [← show a = i.words.setReg 680 false.toNat by simp [a,h]]
      exact run.seq (.ite_false guard (.skip a))
    · have alive : p.1.val < after.count := by simpa only [after,BoundaryMemory.rebase] using live
      obtain ⟨k,tk,go⟩ := ih (fun j hj => small j (.tail _ hj)) after alive
      have guard : (Expr.reg 680).eval i.w a = some 1 := LookupEval.reg
        (by simp [a,h]) (by have := i.above; omega)
      have value : allMatch i p (j::js) = allMatch i p js := by
        change (ok && allMatch i p js) = allMatch i p js
        simp [h]
      have go' : Exec i.w (checks p js) a (a.setReg 680 (allMatch i p js).toNat) k := by
        simpa only [after,BoundaryMemory.rebase,allMatch] using go
      rw [show a.setReg 680 (allMatch i p js).toNat = i.words.setReg 680 (allMatch i p js).toNat
        from set_twice i.words 680 _ _] at go'
      exact ⟨time+(1+k),by simp; omega,by rw [value]; exact run.seq (.ite_true guard (by decide) go')⟩

private def checkPalette (p : Candidate) : Cmd :=
  .ite (.op .lt (.const p.1.val) (.reg 695)) (checks p (List.range 5)) (.assign 680 (.const 0))

private theorem ram_check_palette (p : Candidate) (i : BoundaryMemory) :
    ∃ time ≤ 1400, Exec i.w (checkPalette p) i.words (i.words.setReg 680 (i.accepts p.1 p.2).toNat) time := by
  have wide := i.above
  have few := i.few
  have test := (eval_op (bop:=.lt) (eval_const (s:=i.words) (p.1.isLt.trans (show 7 < 2^i.w by omega)))
    (LookupEval.reg i.countAt (by omega))).trans (binop_lt (show 1 < 2^i.w by omega))
  by_cases h : p.1.val < i.count
  · rw [ite_eq_left h] at test
    obtain ⟨k,tk,run⟩ := ram_checks p (List.range 5) (fun _ hp => List.mem_range.mp hp) i h
    have value : i.accepts p.1 p.2 = allMatch i p (List.range 5) := by simp [BoundaryMemory.accepts,h,allMatch]
    rw [value]
    exact ⟨3+k,by simp at tk; omega,.ite_true test (by decide) run⟩
  · rw [ite_eq_right h] at test
    have value : i.accepts p.1 p.2 = false := by simp [BoundaryMemory.accepts,h]
    rw [value]
    exact ⟨5,by decide,.ite_false test (exec_setc (by omega))⟩

def fixedPaletteList : List Candidate → Cmd
  | [] => .assign 680 (.const 7)
  | p::ps => .seq (checkPalette p) (.ite (.reg 680) (publishPalette p) (fixedPaletteList ps))

theorem ram_fixed_palette_list (xs : List Candidate) (i : BoundaryMemory) :
    ∃ t time, Exec i.w (fixedPaletteList xs) i.words t time ∧ time ≤ 1412*xs.length+2 ∧
      PaletteSelection t (i.pick xs) ∧ PaletteFrame i.words t := by
  induction xs generalizing i with
  | nil =>
    exact ⟨i.words.setReg 680 7,2,exec_setc (by have := i.above; omega),by simp,
      by simp [BoundaryMemory.pick,PaletteSelection],PaletteFrame.setReg (by decide)⟩
  | cons candidate xs ih =>
    let a := i.words.setReg 680 (i.accepts candidate.1 candidate.2).toNat
    obtain ⟨time,tm,test⟩ := ram_check_palette candidate i
    have frame : PaletteFrame i.words a := PaletteFrame.setReg (by decide)
    let after := i.rebase a frame
    cases h : i.accepts candidate.1 candidate.2 with
    | false =>
      obtain ⟨t,k,run,tk,chosen,stable⟩ := ih after
      have guard : (Expr.reg 680).eval i.w a = some 0 :=
        LookupEval.reg (by simp [a,h]) (by have := i.above; omega)
      refine ⟨t,time+(1+k),test.seq (.ite_false guard run),by simp; omega,?_,frame.trans stable⟩
      rw [BoundaryMemory.pick,List.find?_cons,h]
      exact chosen
    | true =>
      obtain ⟨t,run,chosen,stable⟩ := ram_publish_palette after candidate
      have guard : (Expr.reg 680).eval i.w a = some 1 :=
        LookupEval.reg (by simp [a,h]) (by have := i.above; omega)
      exact ⟨t,time+11,test.seq (.ite_true guard (by decide) run),by simp; omega,
        by simpa [BoundaryMemory.pick,h] using chosen,frame.trans stable⟩

def fixedPalette : Cmd := fixedPaletteList paletteChoices
def fixedPaletteCost : ℕ := 1412*paletteChoices.length+2

theorem ram_fixed_palette (i : BoundaryMemory) :
    ∃ t time, Exec i.w fixedPalette i.words t time ∧ time ≤ fixedPaletteCost ∧
      PaletteSelection t (i.pick paletteChoices) ∧ PaletteFrame i.words t :=
  ram_fixed_palette_list paletteChoices i

theorem fixed_palette_safe (L : Rebase.Layout) (saved : (690 : Arr) ≠ L.arena)
    (given : (693 : Arr) ≠ L.arena) (regs : ∀ j, 680 ≤ j → j ≤ 684 → j ∉ L.reserved) :
    L.safe fixedPalette := by
  have writeRegs (j : ℕ) (a : 680 ≤ j) (b : j ≤ 684) : j ∉ L.reserved := regs j a b
  have one (p : Candidate) (j : ℕ) : L.safe (checkAt p j) := by
    simp [checkAt,Rebase.Layout.safe,renamed,colorTerm,rawColor,Rebase.Layout.exprSafe,saved,given,
      writeRegs 680 (by decide) (by decide)]
  have seq (p : Candidate) (xs : List Nat) : L.safe (checks p xs) := by
    induction xs with
    | nil => simp [checks,Rebase.Layout.safe,Rebase.Layout.exprSafe,writeRegs 680 (by decide) (by decide)]
    | cons j js ih => simp [checks,Rebase.Layout.safe,Rebase.Layout.exprSafe,one,ih]
  have all (xs : List Candidate) : L.safe (fixedPaletteList xs) := by
    induction xs with
    | nil => simp [fixedPaletteList,Rebase.Layout.safe,Rebase.Layout.exprSafe,writeRegs 680 (by decide) (by decide)]
    | cons j js ih =>
      simp [fixedPaletteList,checkPalette,publishPalette,Rebase.Layout.safe,Rebase.Layout.exprSafe,seq,ih,
        writeRegs 680 (by decide) (by decide),writeRegs 681 (by decide) (by decide),
        writeRegs 682 (by decide) (by decide),writeRegs 683 (by decide) (by decide),writeRegs 684 (by decide) (by decide)]
  exact all paletteChoices

theorem fixed_palette_writes {j : ℕ} (outside : j < 680 ∨ 684 < j) : j ∉ fixedPalette.writtenRegs := by
  have n (r : ℕ) (lo : 680 ≤ r) (hi : r ≤ 684) : j ≠ r := by omega
  have checked (p : Candidate) (xs : List ℕ) : j ∉ (checks p xs).writtenRegs := by
    induction xs with
    | nil => simp [checks,Cmd.writtenRegs,n 680 (by decide) (by decide)]
    | cons a xs ih =>
      simp [checks,checkAt,Cmd.writtenRegs,n 680 (by decide) (by decide),ih]
  have all (xs : List Candidate) : j ∉ (fixedPaletteList xs).writtenRegs := by
    induction xs with
    | nil => simp [fixedPaletteList,Cmd.writtenRegs,n 680 (by decide) (by decide)]
    | cons a xs ih =>
      simp [fixedPaletteList,checkPalette,Cmd.writtenRegs,checked,ih,publishPalette,
        n 680 (by decide) (by decide),n 681 (by decide) (by decide),n 682 (by decide) (by decide),
        n 683 (by decide) (by decide),n 684 (by decide) (by decide)]
  exact all paletteChoices

end DFlat.Ram.Peel
