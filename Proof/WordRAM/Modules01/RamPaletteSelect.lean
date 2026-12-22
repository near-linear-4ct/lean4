import RamPaletteCompare

/-! Bounded search over the saved palettes and the 24 color permutations. -/
namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam DFlat.Ram.Probe
  Plane.Rotation.Laminar

abbrev Candidate := Fin 7 × (Fin 4 → Fin 4)

def paletteChoices : List Candidate :=
  (List.finRange 7).flatMap fun p => colorPermutations.map fun f => (p,f)

def BoundaryMemory.pick (i : BoundaryMemory) (xs : List Candidate) : Option Candidate :=
  xs.find? fun c => i.accepts c.1 c.2

def PaletteSelection (s : State) (c : Option Candidate) : Prop :=
  match c with
  | none => s.regs 680 = 7
  | some x =>
    s.regs 680 = x.1.val ∧ ∀ c : Fin 4, s.regs (681+c.val) = (x.2 c).val

def PaletteFrame (s t : State) : Prop :=
  t.arrs = s.arrs ∧ ∀ j : ℕ, j < 680 ∨ 684 < j → t.regs j = s.regs j

theorem PaletteFrame.setReg {s : State} {j x : ℕ} (h : 680 ≤ j ∧ j ≤ 684) :
    PaletteFrame s (s.setReg j x) :=
  ⟨rfl,fun k f => State.setReg_regs_ne _ _ (show k ≠ j by omega)⟩

theorem PaletteFrame.trans {s t u : State} (a : PaletteFrame s t) (b : PaletteFrame t u) :
    PaletteFrame s u :=
  ⟨b.1.trans a.1,fun j h => (b.2 j h).trans (a.2 j h)⟩

def BoundaryMemory.rebase (i : BoundaryMemory) (t : State) (h : PaletteFrame i.words t) :
    BoundaryMemory where
  words := t
  w := i.w
  count := i.count
  length := i.length
  stride := i.stride
  start := i.start
  saved := i.saved
  given := i.given
  few := i.few
  short := i.short
  fit := i.fit
  above := i.above
  countAt := (h.2 695 (by decide)).trans i.countAt
  lengthAt := (h.2 676 (by decide)).trans i.lengthAt
  strideAt := (h.2 690 (by decide)).trans i.strideAt
  startAt := (h.2 677 (by decide)).trans i.startAt
  savedAt j k hj hk := by rw [h.1]; exact i.savedAt j k hj hk
  givenAt j hj := by rw [h.1]; exact i.givenAt j hj

def publishPalette (p : Candidate) : Cmd :=
  .seq (.assign 680 (.const p.1.val))
    (.seq (.assign 681 (.const (p.2 0).val))
      (.seq (.assign 682 (.const (p.2 1).val))
        (.seq (.assign 683 (.const (p.2 2).val)) (.assign 684 (.const (p.2 3).val)))))

theorem ram_publish_palette_words {w : ℕ} {s : State} (fit : 10 < 2^w) (p : Candidate) :
    ∃ t, Exec w (publishPalette p) s t 10 ∧ PaletteSelection t (some p) ∧ PaletteFrame s t := by
  let a := s.setReg 680 p.1.val
  let b := a.setReg 681 (p.2 0).val
  let c := b.setReg 682 (p.2 1).val
  let d := c.setReg 683 (p.2 2).val
  let t := d.setReg 684 (p.2 3).val
  have atP : Exec w (.assign 680 (.const p.1.val)) s a 2 :=
    exec_setc (p.1.isLt.trans (by omega))
  have atColor (s : State) (j : Reg) (x : Fin 4) :
      Exec w (.assign j (.const (p.2 x).val)) s (s.setReg j (p.2 x).val) 2 :=
    exec_setc ((p.2 x).isLt.trans (by omega))
  refine ⟨t,atP.seq ((atColor a 681 0).seq ((atColor b 682 1).seq ((atColor c 683 2).seq (atColor d 684 3)))),
    ⟨by simp [t,d,c,b,a],?_⟩,?_⟩
  · intro j
    fin_cases j <;> simp [t,d,c,b,a]
  · exact (PaletteFrame.setReg (j:=680) (by decide)).trans
      ((PaletteFrame.setReg (j:=681) (by decide)).trans ((PaletteFrame.setReg (j:=682) (by decide)).trans
        ((PaletteFrame.setReg (j:=683) (by decide)).trans (PaletteFrame.setReg (j:=684) (by decide)))))

theorem ram_publish_palette (i : BoundaryMemory) (p : Candidate) :
    ∃ t, Exec i.w (publishPalette p) i.words t 10 ∧ PaletteSelection t (some p) ∧ PaletteFrame i.words t :=
  ram_publish_palette_words ((by decide : 10 < 30).trans i.above) p

theorem ram_choose_palette_list (xs : List Candidate) :
    ∃ cmd cost, ∀ i : BoundaryMemory, ∃ t time, Exec i.w cmd i.words t time ∧ time ≤ cost ∧
      PaletteSelection t (i.pick xs) ∧ PaletteFrame i.words t := by
  induction xs with
  | nil =>
    refine ⟨.assign 680 (.const 7),2,fun i => ⟨i.words.setReg 680 7,2,?_,le_rfl,?_,?_⟩⟩
    · exact exec_setc (by have := i.above; omega)
    · simp [BoundaryMemory.pick,PaletteSelection]
    · exact PaletteFrame.setReg (by decide)
  | cons candidate xs ih =>
    obtain ⟨next,nextTime,tail⟩ := ih
    obtain ⟨test,testTime,accept⟩ := (BoundaryMemory.known_accepts candidate.1 candidate.2).store 680
    refine ⟨.seq test (.ite (.reg 680) (publishPalette candidate) next),testTime+11+nextTime,?_⟩
    intro i
    obtain ⟨a,k,tested,tm,eq⟩ := accept i trivial
    have frame : PaletteFrame i.words a := by
      rw [eq]
      exact PaletteFrame.setReg (by decide)
    cases h : i.accepts candidate.1 candidate.2 with
    | false =>
      obtain ⟨t,kt,nextRun,tm',choose,rest⟩ := tail (i.rebase a frame)
      have branch : (Expr.reg 680).eval i.w a = some 0 :=
        LookupEval.reg (by simp [eq,h]) (by have := i.above; omega)
      refine ⟨t,k+(1+kt),tested.seq (.ite_false branch nextRun),by omega,?_,frame.trans rest⟩
      rw [BoundaryMemory.pick,List.find?_cons,h]
      exact choose
    | true =>
      obtain ⟨t,emit,choose,rest⟩ := ram_publish_palette (i.rebase a frame) candidate
      have branch : (Expr.reg 680).eval i.w a = some 1 :=
        LookupEval.reg (by simp [eq,h]) (by have := i.above; omega)
      exact ⟨t,k+11,tested.seq (.ite_true branch (by decide) emit),by omega,
        by simpa [BoundaryMemory.pick,h] using choose,frame.trans rest⟩

theorem ram_choose_palette :
    ∃ cmd cost, ∀ i : BoundaryMemory, ∃ t time, Exec i.w cmd i.words t time ∧ time ≤ cost ∧
      PaletteSelection t (i.pick paletteChoices) ∧ PaletteFrame i.words t :=
  ram_choose_palette_list paletteChoices

end DFlat.Ram.Peel
