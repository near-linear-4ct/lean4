import RamRebase
import RamStackMeta

/-! Start a view from the words parked in the caller's stack. A
translated operation can update its own slices and keep the older prefix. -/

namespace DFlat.Ram.Rebase
open GraphMinor.Compute Dispatch
variable {L : Layout} {s v t : State} {w cap floor : Nat} {tape old own : List Nat}

theorem held_word (h : held cap tape s) {i : Nat} (inside : i < tape.length) :
    (s.arrs buf)[i]? = tape[i]? := by
  simpa only [List.getElem?_take,inside,ite_true] using
    congrArg (fun xs : List Nat => xs[i]?) h.2.2

theorem view_of_held (h : held cap tape s) (arena : L.arena = buf) (fit : cap < 2^w)
    (regs : v.regs = s.regs)
    (ordinary : ∀ a, a ≠ L.arena → L.slot a = none → s.arrs a = v.arrs a)
    (parked : ∀ a p, L.slot a = some p → ∃ before after : List Nat,
      tape = before ++ v.arrs a ++ after ∧ s.regs p.1 = before.length ∧
      floor ≤ before.length ∧ s.regs p.2 = (v.arrs a).length)
    (separate : ∀ a b p q, a ≠ b → L.slot a = some p → L.slot b = some q →
      s.regs p.1+s.regs p.2 ≤ s.regs q.1 ∨ s.regs q.1+s.regs q.2 ≤ s.regs p.1) :
    View L w floor v s := by
  refine ⟨regs,by rwa [arena,h.1],ordinary,?_,separate⟩
  intro a p slot
  obtain ⟨before,after,word,base,low,len⟩ := parked a p slot
  have room := reserve_length h
  rw [word,List.length_append,List.length_append] at room
  refine ⟨base.symm ▸ low,len.symm,?_,?_⟩
  · rw [arena,h.1,base,len]
    omega
  · intro i inside
    rw [arena,base,held_word h (show before.length+i < tape.length by rw [word]; simp; omega),word,
      List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

/-- The old part can be recovered by its length alone. The updated
frame has the same number of words as the previously parked frame. -/
theorem Preserves.held_after (kept : Preserves L old.length s t) (arena : L.arena = buf)
    (hold : held cap (old++own) s) (pointer : t.regs sp = s.regs sp) :
    ∃ fresh : List Nat, fresh.length = own.length ∧ held cap (old++fresh) t := by
  have size := reserve_length hold
  have len : (t.arrs buf).length = cap := by rw [← arena,kept.1,arena,hold.1]
  have prefixOld : (t.arrs buf).take old.length = old := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < old.length
    · rw [List.getElem?_take,ite_eq_left hi,← arena,kept.2 i hi,arena]
      rw [held_word hold (hi.trans_le (by simp)),List.getElem?_append_left hi]
    · rw [List.getElem?_take,ite_eq_right hi,List.getElem?_eq_none (Nat.le_of_not_gt hi)]
  let xs := (t.arrs buf).take (old++own).length
  have takeOld : xs.take old.length = old := by
    rw [List.take_take,Nat.min_eq_left (by simp)]
    exact prefixOld
  have lenXS : xs.length = (old++own).length := by
    change ((t.arrs buf).take (old++own).length).length = _
    rw [List.length_take,len,Nat.min_eq_left size]
  let fresh := xs.drop old.length
  have append : old++fresh = xs := by
    rw [← takeOld]
    exact List.take_append_drop _ _
  have same : fresh.length = own.length := by
    simp [fresh,lenXS]
  exact ⟨fresh,same,len,by rw [pointer,hold.2.1]; simp [same],
    by rw [append,lenXS]⟩

theorem View.resume_append {next : State} {left right : List Nat}
    (h : View L w floor v s) (arena : L.arena = buf)
    (previous : held cap (tape++left) s) (returned : held cap (tape++right) t)
    (restore : ∀ r ∈ L.reserved, t.regs r = s.regs r)
    (inFrame : ∀ a p, L.slot a = some p → s.regs p.1+s.regs p.2 ≤ tape.length)
    (same : ∀ a p, L.slot a = some p → next.arrs a = v.arrs a)
    (ordinary : ∀ a, a ≠ L.arena → L.slot a = none → t.arrs a = next.arrs a)
    (regs : next.regs = t.regs) :
    View L w floor next t := by
  have equal := h.capacity
  rw [arena,previous.1] at equal
  refine ⟨regs,by rwa [arena,returned.1],ordinary,?_,?_⟩
  · intro a p slot
    obtain ⟨floorBound,len,span,values⟩ := h.slices a p slot
    obtain ⟨b,l⟩ := L.slot_regs a p slot
    have addr := restore p.1 b
    have size := restore p.2 l
    have word := same a p slot
    refine ⟨addr.symm ▸ floorBound,by rw [word,size]; exact len,?_,?_⟩
    · rwa [addr,size,arena,returned.1,← previous.1,← arena]
    · intro i hi
      rw [arena,addr,word]
      have valid : s.regs p.1+i < tape.length := by
        have span := inFrame a p slot
        rw [word,len] at hi
        omega
      rw [held_word returned (valid.trans_le (by simp)),List.getElem?_append_left valid,
        ← List.getElem?_append_left (l₂ := left) valid,← held_word previous (valid.trans_le (by simp)),← arena]
      exact values i (word ▸ hi)
  · intro a b p q ne pa qb
    obtain ⟨pi,pj⟩ := L.slot_regs a p pa
    obtain ⟨qi,qj⟩ := L.slot_regs b q qb
    rw [restore p.1 pi,restore p.2 pj,restore q.1 qi,restore q.2 qj]
    exact h.separated a b p q ne pa qb

theorem View.resume {next : State} (h : View L w floor v s) (arena : L.arena = buf)
    (previous : held cap tape s) (returned : held cap tape t)
    (restore : ∀ r ∈ L.reserved, t.regs r = s.regs r)
    (inFrame : ∀ a p, L.slot a = some p → s.regs p.1+s.regs p.2 ≤ tape.length)
    (same : ∀ a p, L.slot a = some p → next.arrs a = v.arrs a)
    (ordinary : ∀ a, a ≠ L.arena → L.slot a = none → t.arrs a = next.arrs a)
    (regs : next.regs = t.regs) :
    View L w floor next t :=
  h.resume_append arena (left := []) (right := []) (by simpa using previous) (by simpa using returned)
    restore inFrame same ordinary regs

end DFlat.Ram.Rebase
