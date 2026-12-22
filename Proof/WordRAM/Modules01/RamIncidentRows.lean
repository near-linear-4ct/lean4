import RamIncidentList
import RamBoardRows

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation Physical

variable {n e f w : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s u : State} {o : Ordered G ds s}

private def childBucketItem : Expr :=
  .read 682 (.op .add (.reg 677) (.op .sub (.reg 673) (.reg 676)))

def incidentIDAt : Cmd :=
  .ite (.op .lt (.reg 673) (.reg 676)) (.assign 663 (.op .sub (.reg 675) (.const 1)))
    (.assign 663 childBucketItem)

private noncomputable def incomingValue (p : PieceLookup o w) := p.incomingRing.elim 0 (fun i => i.val+1)

structure IncidentRows (p : PieceLookup o w) (s : State) : Prop where
  code : s.regs 675 = incomingValue p
  parentCount : s.regs 676 = p.incomingRing.toList.length
  start : s.regs 677 = Buckets.start o.tree.parent p.component
  count : s.regs 700 = p.incidentIDs.length

def seedIncidentRows : Cmd :=
  .seq (.assign 675 (.read 628 (.reg 640)))
    (.seq (.assign 676 (.op .lt (.const 0) (.reg 675)))
      (.seq (.assign 677 (.read 681 (.reg 640)))
        (.assign 700 (.op .add (.read 680 (.reg 640)) (.reg 676)))))

theorem ram_seed_incident_rows (p : PieceLookup o w) (groups : ChildGrouped o.tree u)
    (parent : PieceParentFrame s u) (key : u.regs 640 = p.component.val) :
    ∃ t time, Exec w seedIncidentRows u t time ∧ time ≤ 16 ∧ IncidentRows p t ∧
      t.arrs = u.arrs ∧ ∀ j : ℕ, j ≠ 675 → j ≠ 676 → j ≠ 677 → j ≠ 700 → t.regs j = u.regs j := by
  let a := u.setReg 675 (incomingValue p)
  let b := a.setReg 676 p.incomingRing.toList.length
  let c := b.setReg 677 (Buckets.start o.tree.parent p.component)
  let t := c.setReg 700 p.incidentIDs.length
  have wide := p.fit
  have room := Buckets.bucket_room o.tree.parent p.component
  have code : incomingValue p ≤ ds.length := by
    cases h : p.incomingRing with
    | none => simp [incomingValue,h]
    | some i => simp [incomingValue,h,i.isLt]
  have hstart : Buckets.start o.tree.parent p.component < 2^w := by omega
  have atWord : (u.arrs 628)[p.component.val]? = some (incomingValue p) := by
    have h : (s.arrs 628)[p.component.val]? = some (p.view .vertex).parentCode := (p.view .vertex).incoming
    rw [parent.1 628 (by decide)]
    simpa only [p.incoming_code,incomingValue] using h
  have load : Exec w (.assign 675 (.read 628 (.reg 640))) u a 3 := .assign
    (eval_read (LookupEval.reg key (p.component.isLt.trans (by omega)))
      atWord (by omega))
  have test := (eval_op (bop:=.lt) (eval_const (s:=a) (show 0 < 2^w by omega))
    (LookupEval.reg (show a.regs 675 = incomingValue p by simp [a]) (by omega))).trans
    (binop_lt (show 1 < 2^w by omega))
  have math : (if 0 < incomingValue p then 1 else 0) = p.incomingRing.toList.length := by
    cases h : p.incomingRing <;> simp [incomingValue,h]
  have parentCount : Exec w (.assign 676 (.op .lt (.const 0) (.reg 675))) a b 4 :=
    .assign (math ▸ test)
  have loadStart : Exec w (.assign 677 (.read 681 (.reg 640))) b c 3 :=
    .assign (eval_read (LookupEval.reg (show b.regs 640 = p.component.val from key)
      (p.component.isLt.trans (by omega))) (groups.start p.component) hstart)
  have size := eval_read (LookupEval.reg (w:=w) (show c.regs 640 = p.component.val from key)
    (p.component.isLt.trans (by omega))) (groups.count p.component)
    (show (Buckets.bucket o.tree.parent p.component).length < 2^w by omega)
  have prefixSmall : p.incomingRing.toList.length ≤ 1 := by cases p.incomingRing <;> simp
  have ll : (Buckets.bucket o.tree.parent p.component).length+p.incomingRing.toList.length =
      p.incidentIDs.length := by simp [PieceLookup.incidentIDs,Nat.add_comm]
  have sum : Exec w (.assign 700 (.op .add (.read 680 (.reg 640)) (.reg 676))) c t 5 :=
    .assign (ll ▸ (LookupEval.add size (LookupEval.reg (show c.regs 676 = p.incomingRing.toList.length by simp [c,b])
      (by omega)) (by omega)))
  exact ⟨t,15,load.seq (parentCount.seq (loadStart.seq sum)),by decide,⟨by simp [t,c,b,a],by simp [t,c,b],
    by simp [t,c],by simp [t]⟩,rfl,fun j n675 n676 n677 n700 => by simp [t,c,b,a,n675,n676,n677,n700]⟩

theorem ram_incident_id_at (p : PieceLookup o w) (groups : ChildGrouped o.tree u)
    (layout : IncidentRows p u) (j : Fin p.incidentIDs.length) (cursor : u.regs 673 = j.val) :
    ∃ t time, Exec w incidentIDAt u t time ∧ time ≤ 11 ∧ t.regs 663 = (p.incidentIDs.get j).val ∧
      t.arrs = u.arrs ∧ ∀ r : ℕ, r ≠ 663 → t.regs r = u.regs r := by
  have width := p.fit
  have room := Buckets.bucket_room o.tree.parent p.component
  have prefixSmall : p.incomingRing.toList.length ≤ 1 := by cases p.incomingRing <;> simp
  have jbound : j.val < ds.length := j.isLt.trans_le p.incident_bound
  have jReg := LookupEval.reg (w:=w) cursor (by omega)
  have parentCount := LookupEval.reg (w:=w) layout.parentCount (by omega)
  have test := (eval_op (bop:=.lt) jReg parentCount).trans (binop_lt (show 1 < 2^w by omega))
  by_cases early : j.val < p.incomingRing.toList.length
  · rw [ite_eq_left early] at test
    cases h : p.incomingRing with
    | none => simp [h] at early
    | some i =>
      have small : i.val+1 < 2^w := (Nat.succ_le_of_lt i.isLt).trans_lt (by omega)
      have hit : j.val = 0 := by simpa [h] using early
      have equal : p.incidentIDs.get j = i := by
        change (p.incomingRing.toList ++ Buckets.bucket o.tree.parent p.component)[j.val] = _
        rw [List.getElem_append_left early]
        simp [hit,h]
      have load := LookupEval.sub (LookupEval.reg (w:=w)
        (show u.regs 675 = i.val+1 by simpa [incomingValue,h] using layout.code) small)
        (eval_const (show 1 < 2^w by omega))
      refine ⟨u.setReg 663 i.val,7,.ite_true test (by decide) (.assign ?_),by decide,?_,rfl,?_⟩
      · simpa only [Nat.add_sub_cancel] using load
      · rw [State.setReg_regs_self,equal]
      · intro r ne
        exact State.setReg_regs_ne _ _ ne
  · rw [ite_eq_right early] at test
    let a := Buckets.bucket o.tree.parent p.component
    have valid : j.val-p.incomingRing.toList.length < a.length := by
      have hj := j.isLt
      change j.val < (p.incomingRing.toList ++ a).length at hj
      rw [List.length_append] at hj
      omega
    let i : Fin a.length := ⟨_,valid⟩
    have eq : p.incidentIDs.get j = a.get i := by
      change (p.incomingRing.toList ++ a)[j.val] = _
      rw [List.getElem_append_right (Nat.le_of_not_gt early)]
      rfl
    have addr : (Expr.op .add (.reg 677) (.op .sub (.reg 673) (.reg 676))).eval w u =
        some (Buckets.start o.tree.parent p.component+i.val) :=
      LookupEval.add (LookupEval.reg layout.start (by omega)) (LookupEval.sub jReg parentCount)
        (by have := i.isLt; dsimp [a] at *; omega)
    have read : childBucketItem.eval w u = some (a.get i).val :=
      eval_read addr (groups.read p.component i) ((a.get i).isLt.trans (by omega))
    exact ⟨u.setReg 663 (a.get i).val,10,.ite_false test (.assign read),by decide,
      by rw [State.setReg_regs_self,eq],rfl,fun r ne => State.setReg_regs_ne _ _ ne⟩

end DFlat.Ram.Peel
