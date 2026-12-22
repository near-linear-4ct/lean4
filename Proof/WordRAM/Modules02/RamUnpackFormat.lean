import RamGroups
import RamProgress

/-! The fixed layout shared by the selection decoder, the Kempe rounds,
and the final coloring step. -/

namespace DFlat.Ram.Unpack
open Local

def row {n : ℕ} (B : Book) (p : MatchAt n) (j : Fin 40) : ℕ :=
  if j.val = 0 then p.1.val
  else if j.val = 1 then (B p.1).g.ring
  else if j.val-2 < (B p.1).g.ring+(B p.1).g.inner then (p.2 (j.val-2)).val
  else 0

def format {n : ℕ} (B : Book) : Batch.Format (MatchAt n) (n+1) 8202 :=
  ⟨Prod.fst, fun p => (List.range (B p.1).g.ring).map p.2, row B⟩

variable {n w : ℕ} (B : Book) (p : MatchAt n)

@[simp] theorem row_kind : row B p 0 = p.1.val := rfl
@[simp] theorem row_ring : row B p 1 = (B p.1).g.ring := rfl

theorem row_vertex (j : ℕ) (inside : j < (B p.1).g.ring+(B p.1).g.inner)
    (y : Fin 40) (slot : y.val = 2+j) : row B p y = (p.2 j).val := by
  simp [row, slot, show 2+j ≠ 1 by omega, show 2+j-2 = j by omega, inside]

theorem row_padding (y : Fin 40) (pad : 2+(B p.1).g.ring+(B p.1).g.inner ≤ y.val) :
    row B p y = 0 := by
  simp [row,show y.val ≠ 0 by omega,show y.val ≠ 1 by omega,
    show ¬ y.val-2 < (B p.1).g.ring+(B p.1).g.inner by omega]

theorem conforms (small : (B p.1).g.ring ≤ 18) (fit : n+8203 < 2^w) :
    Batch.Conforms (format B) (fun i => (B i).g.ring) w p := by
  have length : ((format B).ring p).length = (B p.1).g.ring := by simp [format]
  refine ⟨rfl, length.symm, length, ?_, ?_⟩
  · intro j y slot
    have mem : j.val < (B p.1).g.ring := j.isLt.trans_le length.le
    rw [show ((format B).ring p).get j = p.2 j.val by
      change ((List.range (B p.1).g.ring).map p.2)[j.val] = _
      rw [List.getElem_map, List.getElem_range]]
    exact row_vertex B p j.val (by omega) y slot
  · intro y
    change row B p y < 2^w
    unfold row
    have id := p.1.isLt
    have bound := (p.2 (y.val-2)).isLt
    split_ifs <;> omega

end DFlat.Ram.Unpack
