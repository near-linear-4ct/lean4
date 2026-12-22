import RamPieceBuild
import RamKempeGraph

/-! Bucket the original ring identifiers by parent component. Each cell
can then list its child rings by visiting only its own bucket. -/
namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical.KempeGraph
  Plane Plane.Rotation Plane.Rotation.Laminar

private def switchBucket (j : ℕ) : ℕ :=
  if 620 ≤ j ∧ j ≤ 624 then j+60 else if 680 ≤ j ∧ j ≤ 684 then j-60 else j

private theorem switch_twice (j : ℕ) : switchBucket (switchBucket j) = j := by
  by_cases lo : 620 ≤ j ∧ j ≤ 624
  · have hi : 680 ≤ j+60 ∧ j+60 ≤ 684 := by omega
    have no : ¬ (620 ≤ j+60 ∧ j+60 ≤ 624) := by omega
    have first : switchBucket j = j+60 := ite_eq_left lo
    rw [first,switchBucket,ite_eq_right no,ite_eq_left hi]
    omega
  · by_cases hi : 680 ≤ j ∧ j ≤ 684
    · have lo' : 620 ≤ j-60 ∧ j-60 ≤ 624 := by omega
      have first : switchBucket j = j-60 := by rw [switchBucket,ite_eq_right lo,ite_eq_left hi]
      rw [first,switchBucket,ite_eq_left lo']
      omega
    · have first : switchBucket j = j := by rw [switchBucket,ite_eq_right lo,ite_eq_right hi]
      exact (congrArg switchBucket first).trans first

private def slot : Arr ≃ Arr := ⟨switchBucket,switchBucket,switch_twice,switch_twice⟩

private def childrenView (s : State) : State := relocateState (Equiv.refl _) slot s

private theorem children_twice (s : State) : childrenView (childrenView s) = s := by
  apply State.ext
  · rfl
  · funext j
    exact congrArg s.arrs (switch_twice j)

def ChildGrouped {N k : ℕ} (T : Tree N k) (s : State) : Prop := Buckets.Grouped T.parent (childrenView s)

def groupChildren : Cmd :=
  .seq (.assign 620 (.reg 600)) (relocateCmd (Equiv.refl _) slot (Buckets.groupProgram 625))

variable {N k w : ℕ} {T : Tree N k} {s : State}

theorem ChildGrouped.count (h : ChildGrouped T s) (x : Fin N) :
    (s.arrs 680)[x.val]? = some (Buckets.bucket T.parent x).length :=
  (show Buckets.Grouped T.parent (childrenView s) from h).count x

theorem ChildGrouped.start (h : ChildGrouped T s) (x : Fin N) :
    (s.arrs 681)[x.val]? = some (Buckets.start T.parent x) :=
  (show Buckets.Grouped T.parent (childrenView s) from h).starts x

theorem ChildGrouped.read (h : ChildGrouped T s) (x : Fin N)
    (i : Fin (Buckets.bucket T.parent x).length) :
    (s.arrs 682)[Buckets.start T.parent x+i.val]? = some ((Buckets.bucket T.parent x).get i).val :=
  (show Buckets.Grouped T.parent (childrenView s) from h).item x i

theorem ChildGrouped.transport {t : State} (h : ChildGrouped T s)
    (frame : ∀ i, 680 ≤ i → i ≤ 683 → t.arrs i = s.arrs i) : ChildGrouped T t := by
  have same (j : ℕ) (lo : 620 ≤ j) (hi : j ≤ 623) :
      (childrenView t).arrs j = (childrenView s).arrs j := by
    change t.arrs (switchBucket j) = s.arrs (switchBucket j)
    have region : 620 ≤ j ∧ j ≤ 624 := ⟨lo,by omega⟩
    rw [switchBucket,ite_eq_left region]
    exact frame (j+60) (show 680 ≤ j+60 by omega) (show j+60 ≤ 683 by omega)
  have g : Buckets.Grouped T.parent (childrenView s) := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [same 620 (by decide) (by decide)]; exact g.countLength
  · rw [same 621 (by decide) (by decide)]; exact g.startLength
  · rw [same 622 (by decide) (by decide)]; exact g.itemsLength
  · rw [same 623 (by decide) (by decide)]; exact g.inverseLength
  · intro i; rw [same 620 (by decide) (by decide)]; exact g.count i
  · intro i; rw [same 621 (by decide) (by decide)]; exact g.starts i
  · intro i j; rw [same 622 (by decide) (by decide)]; exact g.item i j
  · intro i j; rw [same 623 (by decide) (by decide)]; exact g.inverse i j

theorem ram_group_children (T : Tree N k) (order : s.regs 30 = N) (count : s.regs 600 = k)
    (parents : ∀ i : Fin k, (s.arrs 625)[i.val]? = some (T.parent i).val)
    (width : N+k+100 < 2^w) :
    ∃ t time, Exec w groupChildren s t time ∧ time ≤ 105*(N+k+1) ∧ ChildGrouped T t ∧
      (∀ j : ℕ, j < 680 ∨ 684 < j → t.arrs j = s.arrs j) ∧
      ∀ j : ℕ, j < 620 ∨ 625 < j → t.regs j = s.regs j := by
  let a := s.setReg 620 k
  have boot : Exec w (.assign 620 (.reg 600)) s a 2 :=
    .assign (LookupEval.reg count (by omega))
  let b := childrenView a
  have orderB : b.regs 30 = N := order
  have countB : b.regs 620 = k := by change a.regs 620 = k; simp [a]
  have parentsB (i : Fin k) : (b.arrs 625)[i.val]? = some (T.parent i).val := parents i
  obtain ⟨u,time,run,tm,grouped,arrs,regs⟩ :=
    Buckets.ram_buckets T.parent orderB countB parentsB (by decide) width
  have moved := relocate_exec (Equiv.refl _) slot run
  change Exec w (relocateCmd (Equiv.refl _) slot (Buckets.groupProgram 625))
    (childrenView (childrenView a)) (childrenView u) time at moved
  rw [children_twice] at moved
  refine ⟨childrenView u,2+time,boot.seq moved,by omega,?_,?_,?_⟩
  · change Buckets.Grouped T.parent (childrenView (childrenView u))
    rwa [children_twice]
  · intro j h
    change u.arrs (switchBucket j) = s.arrs j
    have outside : switchBucket j < 620 ∨ 624 < switchBucket j := by
      unfold switchBucket
      split
      · omega
      · split <;> omega
    exact (arrs _ outside).trans (congrArg a.arrs (switch_twice j))
  · intro j h
    exact (regs j (h.imp (fun h => h.trans (by decide : 620 < 621)) id)).trans
      (State.setReg_regs_ne _ _ (show j ≠ 620 by omega))

variable {n e f width : ℕ} {G : Rotation n e f}
    {ds : List (List (Plane.Dart e))} {o : Ordered G ds s}

theorem PieceLookup.child_bucket (p : PieceLookup o width) (i : Fin ds.length) :
    i ∈ Buckets.bucket o.tree.parent p.component ↔ ringAt ds i ∈ p.cell.kids := by
  rw [Buckets.bucket,List.mem_filter]
  simp only [List.mem_finRange,true_and]
  rw [beq_iff_eq]
  exact Iff.trans eq_comm ((o.names p.cell p.cellMem p.representative p.owns p.off).2 i).2

end DFlat.Ram.Peel
