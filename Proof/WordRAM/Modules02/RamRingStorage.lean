import RamRingPrelude
import RamParkMany
import RamCellBank

/-! Name the persistent ring tables. Only these slices are needed to
reconstruct a parent after a recursive call. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute Plane Physical Dispatch
variable {n e f : Nat} {G : Rotation n e f} {ds : List (List (Plane.Dart e))} {s t : State}

def ringTables : List Arr :=
  [36,37,220,221,600,601,602,603,610,611,612,613,614,615,
    620,621,622,623,625,626,627,628,629,631,632,633,634,
    680,681,682,683,685,686,687,688,690]

def ringLayout : Rebase.Layout := parkedLayout ringTables

def ringRegisters : List Reg :=
  [30,37,600,610,618,619,690,691,692,793,797,798] ++ slotRegs ringTables

theorem ring_tables_distinct : ringTables.Nodup := by decide
theorem ring_registers_distinct : ringRegisters.Nodup := by decide

def RingTablesAt (s t : State) : Prop :=
  (∀ a ∈ ringTables, a < 685 → a ≠ 36 → a ≠ 37 → a ≠ 220 → a ≠ 221 → t.arrs a = s.arrs a) ∧
  ∀ r ∈ ([600,610,618,619] : List Reg), t.regs r = s.regs r

private def orderedAt (o : Ordered G ds s) (keep : RingTablesAt s t) : Ordered G ds t := by
  have arr (a : Arr) (h : a ∈ ringTables) (high : 221 < a) (lo : a < 685 := by decide) :
      t.arrs a = s.arrs a :=
    keep.1 a h lo ((by decide : 36 ≤ 221).trans_lt high).ne.symm
      ((by decide : 37 ≤ 221).trans_lt high).ne.symm
      ((by decide : 220 ≤ 221).trans_lt high).ne.symm high.ne.symm
  have rings := transport o.rings (keep.2 600 (by decide))
    (arr 600 (by decide) (by decide)) (arr 601 (by decide) (by decide)) (arr 602 (by decide) (by decide))
  let labels : RingComponents.Labels G ds t :=
    ⟨o.labels.root,fun i => by rw [arr 603 (by decide) (by decide)]; exact o.labels.atLabel i,o.labels.component⟩
  have memory : Memory o.tree o.output t := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [keep.2 610 (by decide)]; exact o.memory.root
    · rw [arr 610 (by decide) (by decide)]; exact o.memory.degreeLength
    · rw [arr 611 (by decide) (by decide)]; exact o.memory.weightLength
    · rw [arr 610 (by decide) (by decide)]; exact o.memory.degree
    · rw [arr 611 (by decide) (by decide)]; exact o.memory.weight
    · rw [arr 612 (by decide) (by decide)]; exact o.memory.queueLength
    · rw [keep.2 618 (by decide)]; exact o.memory.head
    · rw [keep.2 619 (by decide)]; exact o.memory.tail
    · rw [arr 612 (by decide) (by decide)]; exact o.memory.pending
    · rw [arr 613 (by decide) (by decide)]; exact o.memory.edgeLength
    · rw [arr 614 (by decide) (by decide)]; exact o.memory.childLength
    · rw [arr 615 (by decide) (by decide)]; exact o.memory.parentLength
    · rw [arr 613 (by decide) (by decide)]; exact o.memory.edge
    · rw [arr 614 (by decide) (by decide)]; exact o.memory.child
    · rw [arr 615 (by decide) (by decide)]; exact o.memory.parent
  exact ⟨rings,labels,o.root,o.domains,o.cells,o.decomposition,o.tree,o.initial,o.names,
    o.output,memory,o.all,o.earlier⟩

/-- Retain the geometric data and read its indices from the current
virtual state. The endpoint and rotation arrays may have been trimmed
to the prefixes used by the original graph. -/
noncomputable def Prepared.recover (o : Prepared G ds s) (keep : RingTablesAt s t)
    (order : t.regs 30 = n+1) (endpoints : Endpoints t G) (arrays : Arrays t G) : Prepared G ds t := by
  let ordered := orderedAt o.ordered keep
  have arr (a : Arr) (h : a ∈ ringTables) (high : 221 < a) (lo : a < 685 := by decide) :
      t.arrs a = s.arrs a :=
    keep.1 a h lo ((by decide : 36 ≤ 221).trans_lt high).ne.symm
      ((by decide : 37 ≤ 221).trans_lt high).ne.symm
      ((by decide : 220 ≤ 221).trans_lt high).ne.symm high.ne.symm
  have owners : OwnerTables ordered.tree ordered.output (ringTable ordered) ordered.labels.root t := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
    · rw [arr 625 (by decide) (by decide)]; exact o.owners.parent
    · rw [arr 626 (by decide) (by decide)]; exact o.owners.child
    · rw [arr 627 (by decide) (by decide)]; exact o.owners.position
    · rw [arr 628 (by decide) (by decide)]; exact o.owners.incoming
    · rw [arr 628 (by decide) (by decide)]; exact o.owners.noIncoming
    · rw [arr 629 (by decide) (by decide)]; exact o.owners.owner
  have buckets {N k : Nat} {key : Fin k → Fin N} {u v : State}
      (q : Buckets.Grouped key u) (a₀ : v.arrs 620 = u.arrs 620) (a₁ : v.arrs 621 = u.arrs 621)
      (a₂ : v.arrs 622 = u.arrs 622) (a₃ : v.arrs 623 = u.arrs 623) : Buckets.Grouped key v := by
    exact ⟨by rw [a₀]; exact q.countLength,by rw [a₁]; exact q.startLength,
      by rw [a₂]; exact q.itemsLength,by rw [a₃]; exact q.inverseLength,
      by rw [a₀]; exact q.count,by rw [a₁]; exact q.starts,
      by rw [a₂]; exact q.item,by rw [a₃]; exact q.inverse⟩
  have verts : Buckets.Grouped (ownerKey ordered) t :=
    buckets o.vertices (arr 620 (by decide) (by decide)) (arr 621 (by decide) (by decide))
      (arr 622 (by decide) (by decide)) (arr 623 (by decide) (by decide))
  have edges : EdgeGrouped (pieceEdgeKey ordered) t :=
    buckets (show Buckets.Grouped (pieceEdgeKey o.ordered) (edgeBucketView s) from o.edges)
      (arr 631 (by decide) (by decide)) (arr 632 (by decide) (by decide))
      (arr 633 (by decide) (by decide)) (arr 634 (by decide) (by decide))
  have children : ChildGrouped ordered.tree t :=
    o.children.transport (fun j low hi => by
      interval_cases j
      · exact arr _ (by decide) (by decide)
      · exact arr _ (by decide) (by decide)
      · exact arr _ (by decide) (by decide)
      · exact arr _ (by decide) (by decide))
  exact ⟨ordered,owners,verts,edges,children,order,endpoints,arrays⟩

end DFlat.Ram.Peel
