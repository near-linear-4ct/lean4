import RamPieceLookupBase

/-! Translate a local position into its original vertex or edge number. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane

private def bucketCount (kind : LookupKind) : Expr := .read kind.counts (.reg 640)
private def piecePosition (kind : LookupKind) : Expr :=
  .op .add (.read kind.starts (.reg 640)) (.reg 641)
private def setParent : Cmd := .assign 645 (.op .sub (.read 628 (.reg 640)) (.const 1))

def lookupForward (kind : LookupKind) : Cmd :=
  .seq (.assign 643 (bucketCount kind))
    (.ite (.op .lt (.reg 641) (.reg 643)) (.assign 642 (.read kind.items (piecePosition kind)))
      (.seq setParent (.seq (.assign 646 (.op .sub (.reg 641) (.reg 643)))
        (.seq (readBoundary kind) (.assign 642 (.reg 649))))))

variable {n e f : ℕ} {G : Rotation n e f} {kind : LookupKind}

theorem lookup_forward (v : LookupView kind G) (j : Fin v.items.length)
    (componentAt : v.s.regs 640 = v.component.val) (query : v.s.regs 641 = j.val) :
    ∃ t time, Exec v.w (lookupForward kind) v.s t time ∧ time ≤ 40 ∧
      t.regs 642 = v.items[j.val] ∧ t.arrs = v.s.arrs ∧
      ∀ r, r < 642 ∨ 649 < r → t.regs r = v.s.regs r := by
  let a := v.s.setReg 643 v.bucket.length
  have fit := v.fit
  have short := v.short
  have length : v.items.length = v.bucket.length+v.boundary.length := by simp [LookupView.items]
  have limit : j.val < v.bucket.length+v.boundary.length := j.isLt.trans_le length.le
  have idx := LookupEval.reg (w := v.w) componentAt (v.component.isLt.trans (by omega))
  have countRead := eval_read idx v.count (show v.bucket.length < 2^v.w by omega)
  have load : Exec v.w (.assign 643 (bucketCount kind)) v.s a 3 := .assign countRead
  have keyA : (Expr.reg 640).eval v.w a = some v.component.val := idx
  have posA : (Expr.reg 641).eval v.w a = some j.val := by
    exact LookupEval.reg (by simpa [a] using query) (by omega)
  have sizeA : (Expr.reg 643).eval v.w a = some v.bucket.length := by
    exact LookupEval.reg (by simp [a]) (by omega)
  have test := (eval_op (bop := .lt) posA sizeA).trans (binop_lt (show 1 < 2^v.w by omega))
  have raw : ∃ t time, Exec v.w (lookupForward kind) v.s t time ∧ time ≤ 40 ∧
      t.regs 642 = v.items[j.val] := by
    by_cases early : j.val < v.bucket.length
    · rw [ite_eq_left early] at test
      have startRead := eval_read keyA v.beginAt (show v.start < 2^v.w by omega)
      have address := LookupEval.add startRead posA (show v.start+j.val < 2^v.w by omega)
      have value := eval_read address (v.item j.val early) (v.bucketFit _ (List.getElem_mem early))
      have eq : v.items[j.val] = v.bucket[j.val] := List.getElem_append_left early
      refine ⟨_,12,load.seq (.ite_true test (by decide) (.assign value)),by decide,?_⟩
      rw [eq]; simp
    · rw [ite_eq_right early] at test
      let b := a.setReg 645 (v.parentCode-1)
      let c := b.setReg 646 (j.val-v.bucket.length)
      have parent := eval_read keyA v.incoming (show v.parentCode < 2^v.w by omega)
      have parentRun : Exec v.w setParent a b 5 := .assign
        (LookupEval.sub parent (eval_const (show 1 < 2^v.w by omega)))
      have posB : (Expr.reg 641).eval v.w b = some j.val := posA
      have sizeB : (Expr.reg 643).eval v.w b = some v.bucket.length := sizeA
      have localRun : Exec v.w (.assign 646 (.op .sub (.reg 641) (.reg 643))) b c 4 :=
        .assign (LookupEval.sub posB sizeB)
      have suffixFit : j.val-v.bucket.length < v.boundary.length := by omega
      obtain ⟨t,time,run,cost,out,_,_⟩ :=
        read_boundary v (u := c) rfl (by simp [c,b]) (j.val-v.bucket.length) (by simp [c]) suffixFit
      have value : v.items[j.val] = kind.project G v.boundary[j.val-v.bucket.length] := by
        have here : j.val < (v.bucket ++ v.boundary.map (kind.project G)).length := by
          simpa only [List.length_append,List.length_map] using limit
        change (v.bucket ++ v.boundary.map (kind.project G))[j.val]'here = _
        rw [List.getElem_append_right (Nat.le_of_not_gt early), List.getElem_map]
      have give : Exec v.w (.assign 642 (.reg 649)) t
          (t.setReg 642 (kind.project G v.boundary[j.val-v.bucket.length])) 2 := by
        apply Exec.assign
        cases kind with
        | vertex =>
          exact LookupEval.reg out ((G.tail v.boundary[j.val-v.bucket.length]).isLt.trans (by omega))
        | edge => exact LookupEval.reg out (v.boundary[j.val-v.bucket.length].1.isLt.trans (by omega))
      refine ⟨_,3+(3+(5+(4+(time+2)))),load.seq (.ite_false test
        (parentRun.seq (localRun.seq (run.seq give)))),by omega,?_⟩
      rw [value]; simp
  obtain ⟨t,time,run,cost,value⟩ := raw
  refine ⟨t,time,run,cost,value,?_ ,?_⟩
  · funext a
    apply run.arrs_eq_of_not_mem_writtenArrs
    cases kind <;> simp [lookupForward,setParent,readBoundary]
  · intro r h
    have ne (x : ℕ) (lo : 642 ≤ x) (hi : x ≤ 649) : r ≠ x := by
      rcases h with h|h
      · exact (h.trans_le lo).ne
      · exact (hi.trans_lt h).ne.symm
    apply run.regs_eq_of_not_mem_writtenRegs
    cases kind <;> simp [lookupForward,setParent,readBoundary,ne 642 le_rfl (by decide),
      ne 643 (by decide) (by decide),ne 645 (by decide) (by decide),
      ne 646 (by decide) (by decide),ne 647 (by decide) (by decide),ne 649 (by decide) le_rfl]

end DFlat.Ram.Peel
