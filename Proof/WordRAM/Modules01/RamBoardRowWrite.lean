import RamBoardScatter
import RamPieceLookupBase

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical

private def boardSlot (off : ℕ) : Expr :=
  .op .add (.op .mul (.const 3) (.reg 673)) (.const off)

private def boardWrites : List Board.Write :=
  [⟨700,boardSlot 0,.reg 667⟩,⟨700,boardSlot 1,.reg 664⟩,⟨700,boardSlot 2,.reg 672⟩]

def writeBoardRow : Cmd := Board.scatter boardWrites

theorem ram_write_board_row {w row kind first drop : ℕ} {s : State}
    (cursor : s.regs 673 = row) (kindAt : s.regs 667 = kind)
    (firstAt : s.regs 664 = first) (dropAt : s.regs 672 = drop)
    (bounds : 3*row+2 < (s.arrs 700).length)
    (fit : 3*row+kind+first+drop+20 < 2^w) :
    ∃ t time, Exec w writeBoardRow s t time ∧ time ≤ 25 ∧ t.regs = s.regs ∧
      (t.arrs 700).length = (s.arrs 700).length ∧
      (t.arrs 700)[3*row]? = some kind ∧ (t.arrs 700)[3*row+1]? = some first ∧
      (t.arrs 700)[3*row+2]? = some drop ∧
      (∀ a : Arr, a ≠ 700 → t.arrs a = s.arrs a) ∧
      ∀ j : ℕ, j < 3*row ∨ 3*row+2 < j → (t.arrs 700)[j]? = (s.arrs 700)[j]? := by
  let edits : List Board.Edit := [⟨700,3*row,kind⟩,⟨700,3*row+1,first⟩,⟨700,3*row+2,drop⟩]
  let I (p : Board.Write) (x : Board.Edit) :=
    p.array = x.array ∧ ¬ False ∧ x.index < (s.arrs x.array).length ∧
      ∀ t : State, t.regs = s.regs → (∀ a : Arr, False → t.arrs a = s.arrs a) →
        p.index.eval w t = some x.index ∧ p.value.eval w t = some x.value
  have one (off r word : ℕ) (offset : off ≤ 2) (atWord : s.regs r = word) (wordFit : word < 2^w) :
      I ⟨700,boardSlot off,.reg r⟩ ⟨700,3*row+off,word⟩ := by
    refine ⟨rfl,id,by dsimp; omega,?_⟩
    intro v regs _
    have read : (Expr.reg 673).eval w v = some row :=
      LookupEval.reg (by rw [regs]; exact cursor) (by omega)
    exact ⟨LookupEval.add (LookupEval.mul (eval_const (by omega)) read (by omega)) (eval_const (by omega)) (by omega),
      LookupEval.reg (by rw [regs]; exact atWord) wordFit⟩
  have zero : I ⟨700,boardSlot 0,.reg 667⟩ ⟨700,3*row,kind⟩ :=
    one 0 667 kind (by decide) kindAt (by omega)
  have data : List.Forall₂ I boardWrites edits :=
    .cons zero (.cons (one 1 664 first (by decide) firstAt (by omega))
      (.cons (one 2 672 drop (by decide) dropAt (by omega)) .nil))
  let t := Board.applyEdits s edits
  have exec := Board.scatter_exec (fun _ => False) data
  refine ⟨t,Board.scatterCost boardWrites,exec,by decide,Board.edits_regs edits s,Board.edits_length edits s 700,
    ?_,?_,?_,?_,?_⟩
  · apply Board.edits_written edits s 700 _ _ (by omega)
    · exact ⟨⟨700,3*row,kind⟩,List.mem_cons_self,rfl,rfl⟩
    · intro x h _ eq
      simp only [edits,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> first | rfl | dsimp at eq; omega
  · apply Board.edits_written edits s 700 _ _ (by omega)
    · exact ⟨⟨700,3*row+1,first⟩,List.mem_cons_of_mem _ List.mem_cons_self,rfl,rfl⟩
    · intro x h _ eq
      simp only [edits,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> first | rfl | dsimp at eq; omega
  · apply Board.edits_written edits s 700 _ _ bounds
    · exact ⟨⟨700,3*row+2,drop⟩,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),rfl,rfl⟩
    · intro x h _ eq
      simp only [edits,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> first | rfl | dsimp at eq; omega
  · intro a ne
    apply Board.edits_frame edits s a
    intro x mem
    simp [edits] at mem
    rcases mem with rfl|rfl|rfl <;> exact ne
  · intro j outside
    apply Board.edits_cell edits s 700 j
    intro x mem
    simp [edits] at mem
    rcases mem with rfl|rfl|rfl <;> exact .inr (by dsimp; omega)

end DFlat.Ram.Peel
