import RamCellOrder

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
  Plane.Rotation.Laminar Physical

def selectCell : Cmd :=
  .ite (.op .lt (.reg 793) (.reg 600))
    (.seq (.assign 689 (.read 613 (.reg 793))) (.assign 640 (.read 614 (.reg 793))))
    (.seq (.assign 689 (.reg 600)) (.assign 640 (.reg 610)))

noncomputable def Ordered.cellSlot {n e f : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s : State} (o : Ordered G ds s) (j : ℕ) : ℕ :=
  if h : j < o.output.output.length then (o.output.output.get ⟨j,h⟩).val else ds.length

noncomputable def Ordered.cellLabel {n e f : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s : State} (o : Ordered G ds s) (j : ℕ) : Fin (n+1) :=
  if h : j < o.output.output.length then o.tree.child (o.output.output.get ⟨j,h⟩) else o.tree.root

variable {n e f w : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))} {s u : State}
    (o : Ordered G ds s)

theorem Ordered.cell_postorder_length : o.cellPostorder.length = ds.length+1 := by
  have len := o.all.length_eq
  simp [Ordered.cellPostorder,List.length_finRange] at len ⊢
  omega

theorem Ordered.cell_slot_key (j : Fin o.cellPostorder.length) :
    (∀ h : o.cellSlot j.val < ds.length,
      (o.cellPostorder.get j).key = some (ringAt ds ⟨o.cellSlot j.val,h⟩)) ∧
      (ds.length ≤ o.cellSlot j.val → (o.cellPostorder.get j).key = none) := by
  have length : o.output.output.length = ds.length := by simpa using o.all.length_eq
  by_cases h : j.val < o.output.output.length
  · have eq : o.cellSlot j.val = (o.output.output.get ⟨j.val,h⟩).val := dite_eq_left h
    have key : (o.cellPostorder.get j).key = some (ringAt ds (o.output.output.get ⟨j.val,h⟩)) := by
      change ((o.output.output.map (fun i => o.cellFor (some (ringAt ds i))) ++ [o.cellFor none])[j.val]).key = _
      rw [List.getElem_append_left (by simpa using h),List.getElem_map,o.cellFor_key]
      rfl
    exact ⟨fun _ => key.trans (congrArg (fun i => some (ringAt ds i)) (Fin.ext eq.symm)),
      fun he => False.elim ((o.output.output.get ⟨j.val,h⟩).isLt.not_ge (eq ▸ he))⟩
  · have eq : o.cellSlot j.val = ds.length := dite_eq_right h
    have whole : j.val < ds.length+1 := (Fin.cast o.cell_postorder_length j).isLt
    have atLast : j.val = o.output.output.length := by omega
    refine ⟨fun hp => False.elim ((Nat.lt_irrefl _) (eq ▸ hp)),fun _ => ?_⟩
    change ((o.output.output.map (fun i => o.cellFor (some (ringAt ds i))) ++ [o.cellFor none])[j.val]).key = _
    rw [List.getElem_append_right (by simp [atLast])]
    simp [atLast]

theorem Ordered.cell_slot_bound (j : ℕ) : o.cellSlot j ≤ ds.length := by
  unfold Ordered.cellSlot
  split
  · exact (o.output.output.get _).isLt.le
  · exact le_rfl

theorem Ordered.cell_slot_injective :
    Function.Injective (fun j : Fin o.cellPostorder.length => o.cellSlot j.val) := by
  intro a b equal
  have len : o.output.output.length = ds.length := by simpa using o.all.length_eq
  have nd : o.output.output.Nodup := o.all.nodup_iff.mpr (List.nodup_finRange _)
  have bound (i : Fin o.cellPostorder.length) : i.val ≤ ds.length := by
    exact Nat.lt_succ_iff.mp (show i.val < ds.length+1 from (Fin.cast o.cell_postorder_length i).isLt)
  change o.cellSlot a.val = o.cellSlot b.val at equal
  unfold Ordered.cellSlot at equal
  split at equal <;> rename_i ha <;> split at equal <;> rename_i hb
  · have eq := nd.get_inj_iff.mp (Fin.ext equal)
    exact Fin.ext (congrArg (fun i : Fin o.output.output.length => i.val) eq)
  · exact False.elim (((o.output.output.get ⟨a.val,ha⟩).isLt.ne) equal)
  · exact False.elim (((o.output.output.get ⟨b.val,hb⟩).isLt.ne) equal.symm)
  · exact Fin.ext (by have := bound a; have := bound b; omega)

theorem Ordered.cell_label_injective :
    Function.Injective (fun j : Fin o.cellPostorder.length => o.cellLabel j.val) := by
  intro a b equal
  have len : o.output.output.length = ds.length := by simpa using o.all.length_eq
  have nd : o.output.output.Nodup := o.all.nodup_iff.mpr (List.nodup_finRange _)
  have bound (i : Fin o.cellPostorder.length) : i.val ≤ ds.length := by
    exact Nat.lt_succ_iff.mp (show i.val < ds.length+1 from (Fin.cast o.cell_postorder_length i).isLt)
  change o.cellLabel a.val = o.cellLabel b.val at equal
  unfold Ordered.cellLabel at equal
  split at equal <;> rename_i ha <;> split at equal <;> rename_i hb
  · have eq := nd.get_inj_iff.mp (o.tree.child_injective equal)
    exact Fin.ext (congrArg (fun i : Fin o.output.output.length => i.val) eq)
  · exact (o.tree.root_not_child _ equal).elim
  · exact (o.tree.root_not_child _ equal.symm).elim
  · exact Fin.ext (by have := bound a; have := bound b; omega)

theorem Ordered.cellFor_label (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (j : Fin o.cellPostorder.length) :
    ∃ z ∈ (o.cellPostorder.get j).own, offRings G ds z ∧ o.labels.root z = o.cellLabel j.val := by
  have hc := (o.cell_postorder_perm apart).mem_iff.mp (List.get_mem o.cellPostorder j)
  obtain ⟨z,hz,off,_,_⟩ := o.decomposition.cell_representative tri obs free apart hc
  refine ⟨z,hz,off,?_⟩
  have rel := o.names _ hc z hz off
  by_cases h : j.val < o.output.output.length
  · rw [Ordered.cellLabel,dite_eq_left h]
    apply (rel.2 _).1.mpr
    change ((o.output.output.map (fun i => o.cellFor (some (ringAt ds i))) ++ [o.cellFor none])[j.val]).key = _
    rw [List.getElem_append_left (by simpa using h),List.getElem_map,o.cellFor_key]
    rfl
  · rw [Ordered.cellLabel,dite_eq_right h]
    apply rel.1.mpr
    have jlt := j.isLt
    simp only [Ordered.cellPostorder,List.length_append,List.length_map,List.length_cons,List.length_nil,zero_add] at jlt
    have same : j.val = o.output.output.length := by omega
    change ((o.output.output.map (fun i => o.cellFor (some (ringAt ds i))) ++ [o.cellFor none])[j.val]).key = _
    rw [List.getElem_append_right (by simp [same])]
    simp [same]

theorem ram_select_cell {j : ℕ} (fit : n+1+ds.length+20 < 2^w)
    (cursor : u.regs 793 = j) (inBounds : j ≤ ds.length)
    (arrays : u.arrs 613 = s.arrs 613 ∧ u.arrs 614 = s.arrs 614)
    (count : u.regs 600 = ds.length) (root : u.regs 610 = o.tree.root.val) :
    ∃ t time, Exec w selectCell u t time ∧ time ≤ 10 ∧ t.regs 689 = o.cellSlot j ∧
      t.regs 640 = (o.cellLabel j).val ∧ t.arrs = u.arrs ∧
      ∀ k : ℕ, k ≠ 689 → k ≠ 640 → t.regs k = u.regs k := by
  have length : o.output.output.length = ds.length := by simpa using o.all.length_eq
  have left := LookupEval.reg (w:=w) cursor (by omega)
  have right := LookupEval.reg (w:=w) count (by omega)
  have test := (eval_op (bop:=.lt) left right).trans (binop_lt (show 1 < 2^w by omega))
  by_cases early : j < ds.length
  · have bound : j < o.output.output.length := length.symm ▸ early
    let i : Fin o.output.output.length := ⟨j,bound⟩
    let e := o.output.output.get i
    let a := u.setReg 689 e.val
    let t := a.setReg 640 (o.tree.child e).val
    rw [ite_eq_left early] at test
    have edge : Exec w (.assign 689 (.read 613 (.reg 793))) u a 3 :=
      .assign (eval_read left (by rw [arrays.1]; exact o.memory.edge i) (e.isLt.trans (by omega)))
    have child : Exec w (.assign 640 (.read 614 (.reg 793))) a t 3 :=
      .assign (eval_read left (by rw [show a.arrs = u.arrs from rfl,arrays.2]; exact o.memory.child i)
        ((o.tree.child e).isLt.trans (by omega)))
    refine ⟨t,9,.ite_true test (by decide) (edge.seq child),by decide,?_,?_,rfl,?_⟩
    · simp [t,a,Ordered.cellSlot,bound,e,i]
    · simp [t,Ordered.cellLabel,bound,e,i]
    · intro k h₁ h₂; simp [t,a,h₁,h₂]
  · have bound : ¬ j < o.output.output.length := by rwa [length]
    rw [ite_eq_right early] at test
    let a := u.setReg 689 ds.length
    let t := a.setReg 640 o.tree.root.val
    have first : Exec w (.assign 689 (.reg 600)) u a 2 := .assign right
    have second : Exec w (.assign 640 (.reg 610)) a t 2 :=
      .assign (LookupEval.reg root (o.tree.root.isLt.trans (by omega)))
    exact ⟨t,7,.ite_false test (first.seq second),by decide,
      by simp [t,a,Ordered.cellSlot,bound],by simp [t,Ordered.cellLabel,bound],rfl,fun k h₁ h₂ => by simp [t,a,h₁,h₂]⟩

end DFlat.Ram.Peel
