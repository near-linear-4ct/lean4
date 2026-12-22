import RamPieceDartQuery

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation Physical

def reverseIndex (r : Reg) : Expr :=
  .op .add (.op .mul (.const 2) (dartHalf r)) (.op .sub (.const 1) (dartBit r))

theorem eval_reverse {w k : ℕ} {u : State} {r : Reg} {a : Plane.Dart k}
    (fit : 2*k+3 < 2^w) (cursor : u.regs r = idx a) :
    (reverseIndex r).eval w u = some (idx (Plane.rev a)) := by
  have edge := a.1.isLt
  have hi := Add.bound (Plane.rev a)
  have value : 2*a.1.val+(1-a.2.toNat) = idx (Plane.rev a) := by
    cases h : a.2 <;> simp [idx,Plane.rev,h]
  rw [← value] at hi ⊢
  exact LookupEval.add (LookupEval.mul (eval_const (by omega)) (eval_dart_half fit cursor) (by omega))
    (LookupEval.sub (eval_const (by omega)) (eval_dart_bit fit cursor)) (by omega)

def pieceWriteDart : Cmd :=
  .seq (.ite (dartBit 657) (.write 637 (dartHalf 657) (.reg 654)) (.write 636 (dartHalf 657) (.reg 654)))
    (.seq (.write 639 (.reg 657) (.reg 660)) (.write 638 (reverseIndex 657) (.reg 660)))

theorem ram_piece_write {w m k l : ℕ} {H : Rotation m k l} {u : State} {a : Plane.Dart k}
    (fit : m+1+2*k+20 < 2^w) (cursor : u.regs 657 = idx a)
    (tail : u.regs 654 = (H.tail a).val) (next : u.regs 660 = idx (H.step a))
    (capLeft : (u.arrs 636).length = k) (capRight : (u.arrs 637).length = k)
    (capAround : (u.arrs 638).length = 2*k) (capStep : (u.arrs 639).length = 2*k) :
    ∃ time ≤ 40, Exec w pieceWriteDart u (storeDart H a u) time ∧
      (storeDart H a u).regs = u.regs := by
  let dst : Arr := if a.2 then 637 else 636
  let q := u.writeArr dst a.1.val (H.tail a).val
  let v := q.writeArr 639 (idx a) (idx (H.step a))
  have flag := eval_dart_bit (by omega : 2*k+3 < 2^w) cursor
  have edge := eval_dart_half (by omega : 2*k+3 < 2^w) cursor
  have tailWord := LookupEval.reg tail ((H.tail a).isLt.trans (show m+1 < 2^w by omega))
  have limit : a.1.val < (u.arrs dst).length := by
    cases bit : a.2 <;> simp [dst,bit,capLeft,capRight]
  have save : Exec w (.ite (dartBit 657) (.write 637 (dartHalf 657) (.reg 654))
      (.write 636 (dartHalf 657) (.reg 654))) u q 8 := by
    have put := Exec.write edge tailWord limit
    cases bit : a.2
    · rw [bit] at flag
      have step : Exec w (.write 636 (dartHalf 657) (.reg 654)) u q 5 := by
        simpa [q,dst,bit,dartHalf,Expr.cost] using put
      exact .ite_false flag step
    · rw [bit] at flag
      have step : Exec w (.write 637 (dartHalf 657) (.reg 654)) u q 5 := by
        simpa [q,dst,bit,dartHalf,Expr.cost] using put
      exact .ite_true flag (by decide) step
  have dst638 : (638 : Arr) ≠ dst := by cases bit : a.2 <;> simp [dst,bit]
  have dst639 : (639 : Arr) ≠ dst := by cases bit : a.2 <;> simp [dst,bit]
  have atQ : q.regs 657 = idx a := cursor
  have nextQ : q.regs 660 = idx (H.step a) := next
  have nextV : v.regs 660 = idx (H.step a) := next
  have valFit : idx (H.step a) < 2^w := (Add.bound _).trans (by omega)
  have stepBound : idx a < (q.arrs 639).length := by simpa [q,dst639,capStep] using Add.bound a
  have writeStep : Exec w (.write 639 (.reg 657) (.reg 660)) q v 3 :=
    .write (LookupEval.reg atQ ((Add.bound _).trans (by omega))) (LookupEval.reg nextQ valFit)
      stepBound
  have reverseWord := eval_reverse (by omega : 2*k+3 < 2^w) (show v.regs 657 = idx a from cursor)
  have aroundBound : idx (Plane.rev a) < (v.arrs 638).length := by
    simpa [v,q,dst638,capAround] using Add.bound (Plane.rev a)
  have writeAround : Exec w (.write 638 (reverseIndex 657) (.reg 660)) v (storeDart H a u) 13 :=
    .write reverseWord (LookupEval.reg nextV valFit) aroundBound
  exact ⟨24,by decide,save.seq (writeStep.seq writeAround),rfl⟩

end DFlat.Ram.Peel
