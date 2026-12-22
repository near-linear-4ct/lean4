import RamCellSave
import RamBoolProbe
import DFlat.Plane.CellPalette

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam DFlat.Ram.Probe

structure BoundaryMemory where
  words : State
  w : ℕ
  count : ℕ
  length : ℕ
  stride : ℕ
  start : ℕ
  saved : Nat → Nat → Fin 4
  given : Nat → Fin 4
  few : count ≤ 7
  short : length ≤ 5
  fit : 7*stride+start+30 < 2^w
  above : 30 < 2^w
  countAt : words.regs 695 = count
  lengthAt : words.regs 676 = length
  strideAt : words.regs 690 = stride
  startAt : words.regs 677 = start
  savedAt : ∀ i j, i < count → j < length →
    (words.arrs 690)[i*stride+start+j]? = some (saved i j).val
  givenAt : ∀ j, j < length → (words.arrs 693)[j]? = some (given j).val

def BoundaryMemory.model : Model BoundaryMemory where
  s := BoundaryMemory.words
  w := BoundaryMemory.w
  wide i := (by decide : 1 < 30).trans i.above

def BoundaryMemory.accepts (i : BoundaryMemory) (palette : Fin 7) (perm : Fin 4 → Fin 4) : Bool :=
  decide (palette.val < i.count) && (List.range 5).all fun j =>
    !decide (j < i.length) || decide (perm (i.saved palette.val j) = i.given j)

private theorem permuteWord {P : BoundaryMemory → Prop} {f : BoundaryMemory → Fin 4}
    (word : Word BoundaryMemory.model P (fun i => (f i).val)) (perm : Fin 4 → Fin 4) :
    Word BoundaryMemory.model P (fun i => (perm (f i)).val) := by
  have lit (v : Fin 4) : Word BoundaryMemory.model P (fun _ => v.val) :=
    Word.const v.val fun i _ => v.isLt.trans (show 4 < 2^i.w by have := i.above; omega)
  have eq (v : Fin 4) : Known BoundaryMemory.model P (fun i => decide (f i = v)) :=
    (Word.eq word (lit v)).congr (fun _ _ => by simp only [Fin.val_inj])
  have answer (v : Fin 4) (Q : BoundaryMemory → Prop) (h : ∀ i, Q i → f i = v) :
      Word BoundaryMemory.model Q (fun i => (perm (f i)).val) :=
    .leaf (.const (perm v).val) fun i hi => by
      change (Expr.const (perm v).val).eval i.w i.words = some (perm (f i)).val
      rw [h i hi]
      exact eval_const ((perm v).isLt.trans (by have := i.above; omega))
  refine (eq 0).branch (answer 0 _ (fun i h => of_decide_eq_true h.2)) ?_
  refine ((eq 1).mono (fun _ h => h.1)).branch (answer 1 _ (fun i h => of_decide_eq_true h.2)) ?_
  refine ((eq 2).mono (fun _ h => h.1.1)).branch (answer 2 _ (fun i h => of_decide_eq_true h.2)) ?_
  apply answer 3
  intro i hi
  have h0 : f i ≠ 0 := of_decide_eq_false hi.1.1.2
  have h1 : f i ≠ 1 := of_decide_eq_false hi.1.2
  have h2 : f i ≠ 2 := of_decide_eq_false hi.2
  generalize h : f i = x at h0 h1 h2 ⊢
  fin_cases x <;> simp_all

theorem BoundaryMemory.known_accepts (palette : Fin 7) (perm : Fin 4 → Fin 4) :
    Known BoundaryMemory.model (fun _ => True) (fun i => i.accepts palette perm) := by
  let M := BoundaryMemory.model
  let P := fun i : BoundaryMemory => palette.val < i.count
  have few := palette.isLt
  have size : Word M (fun _ => True) BoundaryMemory.count :=
    .leaf (.reg 695) (fun i _ => LookupEval.reg i.countAt
      (show i.count < 2^i.w by have := i.few; have := i.above; omega))
  have lim : Word M (fun _ => True) (fun _ => palette.val) :=
    Word.const _ (fun i _ => palette.isLt.trans (show 7 < 2^i.w by have := i.above; omega))
  have hasPal := Word.lt lim size
  have slots :
      Known M P (fun i => (List.range 5).all fun j =>
        !decide (j < i.length) || decide (perm (i.saved palette.val j) = i.given j)) := by
    apply Known.all
    intro j hj
    have ltJ := List.mem_range.mp hj
    let Q := fun i : BoundaryMemory => P i ∧ (!decide (j < i.length)) = false
    have limit : Word M P BoundaryMemory.length :=
      .leaf (.reg 676) (fun i _ => LookupEval.reg i.lengthAt
        (show i.length < 2^i.w by have := i.short; have := i.above; omega))
    have index : Word M P (fun _ => j) :=
      Word.const j (fun i _ => ltJ.trans (show 5 < 2^i.w by have := i.above; omega))
    have during (i : BoundaryMemory) (h : Q i) : j < i.length := by
      have m := h.2
      simpa using m
    have addr : Word M Q (fun i => palette.val*i.stride+i.start+j) := by
      refine .leaf (.op .add (.op .add (.op .mul (.const palette.val) (.reg 690)) (.reg 677)) (.const j)) ?_
      intro i h
      have cap := i.fit
      have product := Nat.mul_le_mul_right i.stride palette.isLt.le
      have width := i.above
      have value := LookupEval.add (LookupEval.add (LookupEval.mul (eval_const (s:=i.words) (show palette.val < 2^i.w by omega))
        (LookupEval.reg i.strideAt (show i.stride < 2^i.w by omega)) (by omega))
        (LookupEval.reg i.startAt (by omega)) (by omega)) (eval_const (show j < 2^i.w by omega)) (by omega)
      exact value
    have saved := Word.read addr 690 (fun i h => i.savedAt _ _ h.1 (during i h))
      (fun i _ => (i.saved _ _).isLt.trans (show 4 < 2^i.w by have := i.above; omega))
    have mapped := permuteWord saved perm
    have wanted := Word.read (index.mono (fun _ h => h.1)) 693
      (fun i h => i.givenAt _ (during i h)) (fun i _ => (i.given _).isLt.trans (show 4 < 2^i.w by have := i.above; omega))
    refine (Known.not (Word.lt index limit)).orElse ?_
    exact (Word.eq mapped wanted).congr (fun _ _ => by simp only [Fin.val_inj])
  exact hasPal.andThen (slots.mono (fun _ h => of_decide_eq_true h.2))

end DFlat.Ram.Peel
