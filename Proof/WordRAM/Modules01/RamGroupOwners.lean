import RamOwnerSpec
import RamBuckets

/-! Group the original vertices by the label of their owning cell. The
array interval for a cell is a permutation of its geometrical own list. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation Plane.Rotation.Laminar

variable {n m f w : ℕ} {G : Rotation n m f} {ds : List (List (Plane.Dart m))}
    {s t : State}

noncomputable def ownerKey (o : Ordered G ds s) : Fin (n+1) → Fin (n+1) :=
  owner o.tree (ringTable o) o.labels.root

def groupOwnersProgram : Cmd :=
  .seq ownerProgram (.seq (.assign 620 (.reg 30)) (Buckets.groupProgram 629))

theorem ram_group_owners (o : Ordered G ds s) (order : s.regs 30 = n+1)
    (obs : ∀ l ∈ ds, G.Obstructing l) (apart : Apart G ds)
    (width : 2*(n+1)+200 < 2^w) :
    ∃ t time, Exec w groupOwnersProgram s t time ∧ time ≤ 400*(n+2) ∧
      OwnerTables o.tree o.output (ringTable o) o.labels.root t ∧ Buckets.Grouped (ownerKey o) t ∧
      (∀ j, j < 620 ∨ 629 < j → t.arrs j = s.arrs j) ∧
      ∀ j, (j < 620 ∨ 625 < j) → (j < 633 ∨ 639 < j) → t.regs j = s.regs j := by
  have small := CycleUnpack.cycle_count_le obs apart
  obtain ⟨u,a,owners,ca,owned,arraysU,regsU⟩ :=
    ram_owner (w := w) o.memory o.all order o.rings.count small (by omega)
      (ringTable_words o) (fun x _ => o.labels.atLabel x)
  have orderU : u.regs 30 = n+1 := (regsU 30 (by decide)).trans order
  let start := u.setReg 620 (n+1)
  have init : Exec w (.assign 620 (.reg 30)) u start 2 := by
    apply Exec.assign
    simp [orderU,show n+1 < 2^w by omega]
  have rangeRead (x : Fin (n+1)) :
      (start.arrs 629)[x.val]? = some (ownerKey o x).val := owned.owner x
  obtain ⟨t,b,grouped,cb,store,arraysT,regsT⟩ :=
    Buckets.ram_buckets (w := w) (src := 629) (ownerKey o)
      (by simpa [start] using orderU) (by simp [start]) rangeRead (by decide) (by omega)
  have transfer : OwnerTables o.tree o.output (ringTable o) o.labels.root t := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
    · intro i
      rw [arraysT 625 (by decide)]
      exact owned.parent i
    · intro i
      rw [arraysT 626 (by decide)]
      exact owned.child i
    · intro i
      rw [arraysT 627 (by decide)]
      exact owned.position i
    · intro i
      rw [arraysT 628 (by decide)]
      exact owned.incoming i
    · intro x h
      rw [arraysT 628 (by decide)]
      exact owned.noIncoming x h
    · intro x
      rw [arraysT 629 (by decide)]
      exact owned.owner x
  refine ⟨t, a+(2+b), owners.seq (init.seq grouped), by omega, transfer,store, ?_,?_⟩
  · intro j h
    have ne (i : ℕ) (lo : 620 ≤ i) (hi : i ≤ 629) : j ≠ i := by
      rcases h with low | high
      · exact (low.trans_le lo).ne
      · exact (hi.trans_lt high).ne.symm
    have stable := arraysT j (h.imp id (fun hi => (by decide : 624 < 629).trans hi))
    exact stable.trans (arraysU j (ne 625 (by decide) (by decide)) (ne 626 (by decide) (by decide))
      (ne 627 (by decide) (by decide)) (ne 628 (by decide) (by decide)) (ne 629 (by decide) le_rfl))
  · intro j groups owners
    have ne : j ≠ 620 := by
      rcases groups with low | high
      · exact low.ne
      · exact ((by decide : 620 < 625).trans high).ne.symm
    have same := regsT j (groups.imp (fun lo => lo.trans (by decide : 620 < 621)) id)
    exact same.trans ((State.setReg_regs_ne _ _ ne).trans (regsU j owners))

/-- The owner and bucket passes leave the entire ordered decomposition
available in the output state. -/
def transport_ordered (o : Ordered G ds s)
    (arrays : ∀ j, j ≤ 619 → t.arrs j = s.arrs j)
    (regs : ∀ j, j ≤ 619 → t.regs j = s.regs j) : Ordered G ds t := by
  have rings := transport o.rings (regs 600 (by decide))
    (arrays 600 (by decide)) (arrays 601 (by decide)) (arrays 602 (by decide))
  let labels : DFlat.Ram.RingComponents.Labels G ds t :=
    ⟨o.labels.root,fun i => by rw [arrays 603 (by decide)]; exact o.labels.atLabel i,
      o.labels.component⟩
  have memory : Memory o.tree o.output t := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [regs 610 (by decide)]; exact o.memory.root
    · rw [arrays 610 (by decide)]; exact o.memory.degreeLength
    · rw [arrays 611 (by decide)]; exact o.memory.weightLength
    · rw [arrays 610 (by decide)]; exact o.memory.degree
    · rw [arrays 611 (by decide)]; exact o.memory.weight
    · rw [arrays 612 (by decide)]; exact o.memory.queueLength
    · rw [regs 618 (by decide)]; exact o.memory.head
    · rw [regs 619 (by decide)]; exact o.memory.tail
    · rw [arrays 612 (by decide)]; exact o.memory.pending
    · rw [arrays 613 (by decide)]; exact o.memory.edgeLength
    · rw [arrays 614 (by decide)]; exact o.memory.childLength
    · rw [arrays 615 (by decide)]; exact o.memory.parentLength
    · rw [arrays 613 (by decide)]; exact o.memory.edge
    · rw [arrays 614 (by decide)]; exact o.memory.child
    · rw [arrays 615 (by decide)]; exact o.memory.parent
  exact ⟨rings,labels,o.root,o.domains,o.cells,o.decomposition,o.tree,o.initial,o.names,
    o.output,memory,o.all,o.earlier⟩

theorem cell_bucket (o : Ordered G ds s) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (c : Part n ds) (hc : c ∈ o.cells) (z : Fin (n+1)) (hz : z ∈ c.own)
    (offZ : offRings G ds z) :
    (Buckets.bucket (ownerKey o) (o.labels.root z)).Perm c.own := by
  have nodup : (Buckets.bucket (ownerKey o) (o.labels.root z)).Nodup :=
    (List.nodup_finRange _).filter _
  apply (List.perm_ext_iff_of_nodup nodup (o.decomposition.own_nodup hc)).mpr
  intro x
  have mem : x ∈ Buckets.bucket (ownerKey o) (o.labels.root z) ↔
      ownerKey o x = o.labels.root z := by simp [Buckets.bucket]
  exact mem.trans (owner_cell o tri obs free apart (ringTable o) (ringTable_spec o) c hc z hz offZ x)

theorem cell_slice (o : Ordered G ds s) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (c : Part n ds) (hc : c ∈ o.cells) (z : Fin (n+1)) (hz : z ∈ c.own)
    (offZ : offRings G ds z) (grouped : Buckets.Grouped (ownerKey o) t) :
    (((t.arrs 622).drop (Buckets.start (ownerKey o) (o.labels.root z))).take c.own.length).Perm
      (c.own.map Fin.val) := by
  have same := cell_bucket o tri obs free apart c hc z hz offZ
  rw [← same.length_eq, grouped.slice]
  exact same.map Fin.val

end DFlat.Ram.Peel
