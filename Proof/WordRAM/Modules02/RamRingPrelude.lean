import RamCellOrder
import RamStackMeta

/-! Prepare the shared arrays for the two sweeps over a ring
decomposition. These tables are built once in each ring frame. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical
open Plane Plane.Rotation Plane.Rotation.Laminar
set_option maxRecDepth 2400

variable {n e f w : Nat} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s t : State}

structure Prepared (G : Rotation n e f) (ds : List (List (Plane.Dart e))) (s : State) where
  ordered : Ordered G ds s
  owners : OwnerTables ordered.tree ordered.output (ringTable ordered) ordered.labels.root s
  vertices : Buckets.Grouped (ownerKey ordered) s
  edges : EdgeGrouped (pieceEdgeKey ordered) s
  children : ChildGrouped ordered.tree s
  order : s.regs 30 = n+1
  endpoints : Endpoints s G
  arrays : Arrays s G

private theorem move_owner {N m : Nat} {T : Tree N m} {p : Status N m}
    {table : Fin N → Option (Fin m)} {label : Fin N → Fin N}
    (h : OwnerTables T p table label s) (arr : ∀ a : Arr, a ≤ 629 → t.arrs a = s.arrs a) :
    OwnerTables T p table label t :=
  ⟨⟨fun i => by rw [arr 625 (by decide)]; exact h.parent i,
    fun i => by rw [arr 626 (by decide)]; exact h.child i,
    fun i => by rw [arr 627 (by decide)]; exact h.position i,
    fun i => by rw [arr 628 (by decide)]; exact h.incoming i,
    fun i e => by rw [arr 628 (by decide)]; exact h.noIncoming i e⟩,
    fun i => by rw [arr 629 (by decide)]; exact h.owner i⟩

private theorem move_group {N k : Nat} {key : Fin k → Fin N}
    (h : Buckets.Grouped key s) (arr : ∀ a : Arr, 620 ≤ a → a ≤ 623 → t.arrs a = s.arrs a) :
    Buckets.Grouped key t :=
  ⟨(congrArg List.length (arr 620 le_rfl (by decide))).trans h.countLength,
    (congrArg List.length (arr 621 (by decide) (by decide))).trans h.startLength,
    (congrArg List.length (arr 622 (by decide) (by decide))).trans h.itemsLength,
    (congrArg List.length (arr 623 (by decide) le_rfl)).trans h.inverseLength,
    fun x => by rw [arr 620 le_rfl (by decide)]; exact h.count x,
    fun x => by rw [arr 621 (by decide) (by decide)]; exact h.starts x,
    fun x i => by rw [arr 622 (by decide) (by decide)]; exact h.item x i,
    fun x i => by rw [arr 623 (by decide) le_rfl]; exact h.inverse x i⟩

private theorem move_edges {N k : Nat} {key : Fin k → Fin N}
    (h : EdgeGrouped key s) (arr : ∀ a : Arr, a ≤ 634 → t.arrs a = s.arrs a) :
    EdgeGrouped key t := by
  apply move_group (show Buckets.Grouped key (edgeBucketView s) from h)
  intro a lo hi
  interval_cases a
  · exact arr 631 (by decide)
  · exact arr 632 (by decide)
  · exact arr 633 (by decide)
  · exact arr 634 le_rfl

def ringPrelude : Cmd := .seq orderProgram (.seq groupOwnersProgram (.seq groupEdgesProgram groupChildren))

theorem ram_ring_prelude (tri : G.Triangulated) (obs : ∀ d ∈ ds, G.Obstructing d)
    (free : ∀ d ∈ ds, G.Chordless d) (sep : Apart G ds)
    (tab : CycleUnpack.Tables G ds s) (order : s.regs 30 = n+1)
    (ends : Endpoints s G) (arr : Arrays s G) (width : wordSize 4 (n+1) ≤ w) :
    ∃ t k, Exec w ringPrelude s t k ∧ k ≤ 8500*(n+1) ∧ Nonempty (Prepared G ds t) ∧
      Dispatch.buf ∉ ringPrelude.writtenArrs ∧ Dispatch.sp ∉ ringPrelude.writtenRegs ∧
      Dispatch.phase ∉ ringPrelude.writtenRegs := by
  have hi := tri.order
  have edges := tri.size_exact
  have count := CycleUnpack.cycle_count_le obs sep
  have wide := Nat.lt_of_lt_of_le (pow_lt_two_pow_wordSize (by decide : 1 ≤ 4) (n+1))
    (Nat.pow_le_pow_right (by decide) width)
  have cube : 216 ≤ (n+1+2)^3 := Nat.pow_le_pow_left (by omega : 6 ≤ n+1+2) 3
  have bound := Nat.mul_le_mul_right (n+1+2) cube
  rw [show 4=3+1 from rfl,Nat.pow_succ] at wide
  obtain ⟨a,ka,runA,feeA,orderA,endsA,arraysA,_,⟨o⟩⟩ :=
    ram_order tri obs free sep tab order ends arr width
  obtain ⟨b,kb,runB,feeB,owners,vertex,memB,regsB⟩ :=
    ram_group_owners (w := w) o orderA obs sep (by omega)
  have endsB : Endpoints b G := by
    refine ⟨(regsB 37 (.inl (by decide)) (.inl (by decide))).trans endsA.1,?_⟩
    intro d; rw [memB _ (.inl (by split <;> decide))]; exact endsA.2 d
  have orderB := (regsB 30 (.inl (by decide)) (.inl (by decide))).trans orderA
  have marks (x : Fin (n+1)) : ∃ z, (b.arrs 602)[x.val]? = some z ∧ z < 2^w ∧
      (z = 0 ↔ offRings G ds x) := by
    rw [memB 602 (.inl (by decide))]
    exact flags o.rings (by omega) x
  obtain ⟨c,kc,runC,feeC,_,_,edge,memC,regsC⟩ := ram_group_edges (w := w)
    (offRings G ds) (ownerKey o) orderB endsB marks owners.owner (by omega)
  have orderC := (regsC 30 (.inl (by decide))).trans orderB
  have countC := (regsC 600 (.inl (by decide))).trans
    ((regsB 600 (.inl (by decide)) (.inl (by decide))).trans o.rings.count)
  have parents (i : Fin ds.length) : (c.arrs 625)[i.val]? = some (o.tree.parent i).val := by
    rw [memC 625 (.inl (by decide))]
    exact owners.parent i
  obtain ⟨t,kt,runT,feeT,children,memT,regsT⟩ :=
    ram_group_children (w := w) o.tree orderC countC parents (by omega)
  have arrB (a : Arr) (le : a ≤ 629) : t.arrs a = b.arrs a :=
    (memT a (.inl (le.trans_lt (by decide : 629 < 680)))).trans
      (memC a (.inl (le.trans_lt (by decide : 629 < 630))))
  have arrA (j : Arr) (le : j ≤ 619) : t.arrs j = a.arrs j :=
    (arrB j (le.trans (by decide : 619 ≤ 629))).trans
      (memB j (.inl (le.trans_lt (by decide : 619 < 620))))
  have regA (r : Reg) (le : r ≤ 619) : t.regs r = a.regs r := by
    have small := le.trans_lt (by decide : 619 < 620)
    exact (regsT r (.inl small)).trans ((regsC r (.inl small)).trans
      (regsB r (.inl small) (.inl (small.trans (by decide : 620 < 633)))))
  let oT := transport_ordered o arrA regA
  have endsT : Endpoints t G := by
    refine ⟨(regA 37 (by decide)).trans endsA.1,?_⟩
    intro x; rw [arrA _ (by split <;> decide)]; exact endsA.2 x
  have arraysT : Arrays t G := by
    intro x; rw [arrA 220 (by decide),arrA 221 (by decide)]; exact arraysA x
  have ownT : OwnerTables oT.tree oT.output (ringTable oT) oT.labels.root t := move_owner owners arrB
  have vertT : Buckets.Grouped (ownerKey oT) t := move_group vertex
    (fun j _ le => arrB j (le.trans (by decide : 623 ≤ 629)))
  have edgeT : EdgeGrouped (pieceEdgeKey oT) t := move_edges edge
    (fun j le => memT j (.inl (le.trans_lt (by decide : 634 < 680))))
  refine ⟨t,ka+(kb+(kc+kt)),runA.seq (runB.seq (runC.seq runT)),by omega,
    ⟨⟨oT,ownT,vertT,edgeT,children,(regA 30 (by decide)).trans orderA,endsT,arraysT⟩⟩,
    by decide,by decide,by decide⟩

end DFlat.Ram.Peel
