import RamRimFrame
import RamQuotientFrame

/-! The current cell's bounded rim and quotient have the same save and
restore protocol on both the recursive and bounded-color paths. -/

namespace DFlat.Ram.Board
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Physical Dispatch

structure RimAt (s : State) (locals names : List Nat) (kind : Nat) : Prop where
  localAt : s.arrs 709 = locals
  namesAt : s.arrs 710 = names
  count : s.regs 711 = locals.length
  code : s.regs 712 = kind
  same : locals.length = names.length
  short : locals.length ≤ 5

def saveCellCall : Cmd := .seq saveRim saveQuotient
def restoreCellCall : Cmd := .seq restoreQuotient restoreRim

theorem ram_save_cell_call {n e f N w cap localSize kind : Nat} {S : Rotation n e f}
    {old locals names : List Nat} {s : State} (map : Fin N → Fin (n+1))
    (packed : Child.Packed s S) (boardSize : s.regs 708 = N) (pieceSize : s.regs 650 = localSize)
    (read : ∀ x, (s.arrs 708)[x.val]? = some (map x).val) (rim : RimAt s locals names kind)
    (stack : held cap old s)
    (room : ((old ++ rimFrame locals names kind) ++ quotientFrame S map localSize).length ≤ cap)
    (fit : cap+100 < 2^w) (width : n+1+localSize+20 < 2^w)
    (words : ∀ x ∈ locals ++ names ++ [kind], x < 2^w) :
    ∃ t time, Exec w saveCellCall s t time ∧ time ≤ 180*(e+N+1)+500 ∧
      held cap ((old ++ rimFrame locals names kind) ++ quotientFrame S map localSize) t ∧
      (∀ a, a ≠ buf → t.arrs a = s.arrs a) ∧ ∀ r, r ≠ sp → r ≠ 94 → t.regs r = s.regs r := by
  have space : old.length+(rimFrame locals names kind).length ≤ cap := by
    simp only [List.length_append] at room
    omega
  obtain ⟨u,ku,ru,tu,stk,arr,regs⟩ := ram_save_rim (w := w) stack rim.same rim.short rim.count rim.code
    (by simp [rim.localAt]) (by simp [rim.namesAt]) space (by omega) words
  have base : Child.Packed u S := by
    refine ⟨(regs 151 (by decide) (by decide)).trans packed.order,
      (regs 153 (by decide) (by decide)).trans packed.edges,?_,?_,?_⟩
    · intro d; rw [arr _ (by split <;> decide)]; exact packed.tail d
    · intro d; rw [arr 231 (by decide)]; exact packed.around d
    · intro d; rw [arr 232 (by decide)]; exact packed.step d
  obtain ⟨t,kt,rt,tt,heldT,arrT,regsT⟩ := ram_save_quotient (w := w) map base
    ((regs 708 (by decide) (by decide)).trans boardSize)
    ((regs 650 (by decide) (by decide)).trans pieceSize)
    (fun x => by rw [arr 708 (by decide)]; exact read x) stk (by simpa [Nat.add_assoc] using room) fit width
  exact ⟨t,ku+kt,ru.seq rt,by omega,heldT,
    fun a h => (arrT a h).trans (arr a h),fun r h p => (regsT r h p).trans (regs r h p)⟩

theorem ram_restore_cell_call {n e f N w cap localSize kind : Nat} {S : Rotation n e f}
    {old locals names : List Nat} {s : State} (map : Fin N → Fin (n+1))
    (stack : held cap ((old ++ rimFrame locals names kind) ++ quotientFrame S map localSize) s)
    (shape : locals.length = names.length) (short : locals.length ≤ 5)
    (fit : cap+100 < 2^w) (width : n+1+localSize+20 < 2^w)
    (words : ∀ x ∈ locals ++ names ++ [kind], x < 2^w) :
    ∃ t time, Exec w restoreCellCall s t time ∧ time ≤ 180*(e+N+1)+500 ∧
      held cap old t ∧ t.regs 30 = n+1 ∧ Endpoints t S ∧ t.regs 650 = localSize ∧ t.regs 708 = N ∧
      (∀ i, (t.arrs 708)[i.val]? = some (map i).val) ∧ RimAt t locals names kind ∧
      ∀ a, a ≠ 36 → a ≠ 37 → a ≠ 708 → a ≠ 709 → a ≠ 710 → t.arrs a = s.arrs a := by
  obtain ⟨u,ku,ru,tu,stk,order,ends,pieceSize,boardSize,keys,arr⟩ :=
    ram_restore_quotient (w := w) map stack fit width
  obtain ⟨t,kt,rt,tt,stkT,localAt,namesAt,rimCount,code,arrT,regsT⟩ :=
    ram_restore_rim (w := w) stk shape short (by omega) words
  have endsT : Endpoints t S := by
    refine ⟨(regsT 37 (by decide) (by decide) (by decide) (by decide)).trans ends.1,?_⟩
    intro d
    rw [arrT _ (by split <;> decide) (by split <;> decide)]
    exact ends.2 d
  exact ⟨t,ku+kt,ru.seq rt,by omega,stkT,
    (regsT 30 (by decide) (by decide) (by decide) (by decide)).trans order,endsT,
    (regsT 650 (by decide) (by decide) (by decide) (by decide)).trans pieceSize,
    (regsT 708 (by decide) (by decide) (by decide) (by decide)).trans boardSize,
    fun i => by rw [arrT 708 (by decide) (by decide)]; exact keys i,
    ⟨localAt,namesAt,rimCount,code,shape,short⟩,
    fun a x y z p q => (arrT a p q).trans (arr a x y z)⟩

end DFlat.Ram.Board
