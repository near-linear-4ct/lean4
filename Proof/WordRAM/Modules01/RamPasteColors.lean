import RamPaletteSelect
import RamBoardScatter

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical

private def tableWrites : List Board.Write :=
  (List.finRange 4).map (fun i => ⟨694,.const i.val,.reg (681+i.val)⟩)

private def installPermutation : Cmd :=
  .seq (.alloc 694 (.const 4)) (Board.scatter tableWrites)

private theorem ram_install_permutation {w : ℕ} {s : State} {c : Candidate}
    (chosen : PaletteSelection s (some c)) (word : 10 < 2^w) :
    ∃ t time, Exec w installPermutation s t time ∧ time ≤ 18 ∧ t.regs = s.regs ∧
      (∀ j : Fin 4, (t.arrs 694)[j.val]? = some (c.2 j).val) ∧ ∀ a : Arr, a ≠ 694 → t.arrs a = s.arrs a := by
  let a := s.setArr 694 (List.replicate 4 0)
  let edits := (List.finRange 4).map fun i => (⟨694,i.val,(c.2 i).val⟩ : Board.Edit)
  have alloc : Exec w (.alloc 694 (.const 4)) s a 5 := .alloc (eval_const (by omega))
  have all : ∀ inds : List (Fin 4), List.Forall₂
      (fun (p : Board.Write) (x : Board.Edit) => p.array = x.array ∧ ¬ False ∧
        x.index < (a.arrs x.array).length ∧
        ∀ t : State, t.regs = a.regs → (∀ q : Arr, False → t.arrs q = a.arrs q) →
          p.index.eval w t = some x.index ∧ p.value.eval w t = some x.value)
      (inds.map fun i => ⟨694,.const i.val,.reg (681+i.val)⟩)
      (inds.map fun i => ⟨694,i.val,(c.2 i).val⟩) := by
    intro inds
    induction inds with
    | nil => exact .nil
    | cons j js ih =>
      refine .cons ⟨rfl,id,by simp [a],?_⟩ ih
      intro u same _
      exact ⟨eval_const (j.isLt.trans (by omega)),LookupEval.reg
        ((congrFun same (681+j.val)).trans (chosen.2 j)) ((c.2 j).isLt.trans (by omega))⟩
  have run := Board.scatter_exec (fun _ => False) (all (List.finRange 4))
  let t := Board.applyEdits a edits
  refine ⟨t,5+Board.scatterCost tableWrites,alloc.seq run,by decide,Board.edits_regs edits a,?_,?_⟩
  · intro j
    apply Board.edits_written edits a 694 j.val (c.2 j).val
    · simp [a]
    · exact ⟨⟨694,j.val,(c.2 j).val⟩,List.mem_map_of_mem (List.mem_finRange j),rfl,rfl⟩
    · intro y mem _ eq
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
      exact congrArg (fun i => (c.2 i).val) (Fin.ext eq)
  · intro dst ne
    exact (Board.edits_frame edits a dst (fun x mem => by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
      exact ne)).trans (State.setArr_arrs_ne _ _ ne)

private def ownerIndexWord : Expr := .read 622 (.op .add (.reg 689) (.reg 94))
private def savedColorWord : Expr := .read 690 (.op .add (.reg 685) (.reg 94))
private def renamedColorWord : Expr := .read 694 savedColorWord

def pasteCellColors (out : Arr) : Cmd :=
  .seq installPermutation
    (.seq (.assign 685 (.op .add (.op .mul (.reg 680) (.reg 690)) (.reg 689)))
      (Parts.transfer (.reg 687) ownerIndexWord renamedColorWord out))

theorem ram_paste_cell_colors {w N amount start stride : ℕ} {s : State} {c : Candidate}
    (out : Arr) (fresh : out ≠ 622 ∧ out ≠ 690 ∧ out ≠ 694)
    (chosen : PaletteSelection s (some c)) (order : s.regs 687 = amount)
    (base : s.regs 689 = start) (bank : s.regs 690 = stride)
    (fit : N + 7*stride + start + amount + 30 < 2^w) (cap : (s.arrs out).length = N)
    (vertices : Fin amount → Fin N) (distinct : Function.Injective vertices) (paint : Fin amount → Fin 4)
    (owned : ∀ i : Fin amount, (s.arrs 622)[start+i.val]? = some (vertices i).val)
    (saved : ∀ i : Fin amount, (s.arrs 690)[c.1.val*stride+start+i.val]? = some (paint i).val) :
    ∃ t time, Exec w (pasteCellColors out) s t time ∧ time ≤ 40*(amount+1) ∧
      (t.arrs out).length = N ∧ (∀ i : Fin amount, (t.arrs out)[(vertices i).val]? = some (c.2 (paint i)).val) ∧
      (∀ x, (∀ i : Fin amount, (vertices i).val ≠ x) → (t.arrs out)[x]? = (s.arrs out)[x]?) ∧
      (∀ j : Arr, j ≠ out → j ≠ 694 → t.arrs j = s.arrs j) ∧
      ∀ j : ℕ, j ≠ 94 → j ≠ 685 → t.regs j = s.regs j := by
  obtain ⟨a,x,setup,setupCost,regs,permutation,tables⟩ := ram_install_permutation chosen (by omega : 10 < 2^w)
  let offset := c.1.val*stride+start
  let b := a.setReg 685 offset
  have pa := Nat.mul_le_mul_right stride c.1.isLt.le
  have setupBase : Exec w (.assign 685 (.op .add (.op .mul (.reg 680) (.reg 690)) (.reg 689))) a b 6 :=
    .assign (LookupEval.add (LookupEval.mul (LookupEval.reg ((congrFun regs 680).trans chosen.1)
      (c.1.isLt.trans (by omega))) (LookupEval.reg ((congrFun regs 690).trans bank) (by omega))
      (by omega)) (LookupEval.reg ((congrFun regs 689).trans base) (by omega)) (by omega))
  have regB (j : ℕ) (h : j ≠ 685) : b.regs j = s.regs j :=
    (State.setReg_regs_ne _ _ h).trans (congrFun regs j)
  have stable (j : Arr) (h : j ≠ 694) : b.arrs j = s.arrs j := tables j h
  have limit (t : State) (h : Parts.Frame out b t) : (Expr.reg 687).eval w t = some amount :=
    LookupEval.reg ((h.2.2 687 (by decide)).trans ((regB 687 (by decide)).trans order)) (by omega)
  have words (i : Fin amount) (u : State) (h : Parts.Frame out b u) (j : u.regs 94 = i.val) :
      ownerIndexWord.eval w u = some (vertices i).val ∧ renamedColorWord.eval w u = some (c.2 (paint i)).val := by
    have here := LookupEval.reg (w:=w) j (i.isLt.trans (by omega))
    have startWord := LookupEval.reg (w:=w) ((h.2.2 689 (by decide)).trans ((regB 689 (by decide)).trans base)) (by omega)
    have offWord := LookupEval.reg (w:=w) ((h.2.2 685 (by decide)).trans (show b.regs 685 = offset by simp [b]))
      (by dsimp [offset]; omega)
    have fetch : savedColorWord.eval w u = some (paint i).val := eval_read
      (LookupEval.add offWord here (by dsimp [offset]; have := i.isLt; omega))
      (by rw [h.1 690 fresh.2.1.symm,stable 690 (by decide)]; exact saved i) ((paint i).isLt.trans (by omega))
    exact ⟨eval_read (LookupEval.add startWord here (by have := i.isLt; omega))
      (by rw [h.1 622 fresh.1.symm,stable 622 (by decide)]; exact owned i) ((vertices i).isLt.trans (by omega)),
      eval_read fetch (by rw [h.1 694 fresh.2.2.symm]; exact permutation (paint i)) ((c.2 (paint i)).isLt.trans (by omega))⟩
  obtain ⟨t,y,run,tm,frame,written,left⟩ := Parts.transfer_spec (fun i => (vertices i).val) (fun i => (c.2 (paint i)).val)
    (by omega) (by omega) (fun i => by rw [stable out fresh.2.2,cap]; exact (vertices i).isLt)
    (fun i j eq => distinct (Fin.ext eq)) (by decide) (by decide) limit words
  refine ⟨t,x+(6+y),setup.seq (setupBase.seq run),by omega,frame.2.1.trans ?_,written,?_,?_,?_⟩
  · rw [stable out fresh.2.2]; exact cap
  · intro j h
    exact (left j h).trans (by rw [stable out fresh.2.2])
  · intro j h₁ h₂
    exact (frame.1 j h₁).trans (stable j h₂)
  · intro j n94 n685
    exact (frame.2.2 j n94).trans (regB j n685)

end DFlat.Ram.Peel
