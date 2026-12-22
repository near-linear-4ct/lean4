import RamOuterRim
import RamRingStorage
import RamCellFrame

/-! Prepare a cell and its rim through the parked parent view. -/
namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical Plane Tile
open Rotation.Laminar CellModes
set_option maxRecDepth 5000

variable {n e f w floor : Nat} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {source v v' s t : State} {q : Prepared G ds source} {plans : Plans n ds}
    {cuts : ∀ i : Label ds, Cut G q.ordered.root i.val} {j : Fin q.ordered.cellPostorder.length}

def prepareInvocation : Cmd :=
  .seq (ringLayout.cmd prepareCell) (ringLayout.cmd snapshotOuterRim)

structure CallRim (p : PreparedCell q w cuts plans j t) where
  locals : List Nat
  names : List Nat
  kind : Nat
  atRim : Board.RimAt t locals names kind
  parent : ∀ h : q.ordered.cellSlot j.val < ds.length,
    let label := ringAt ds ⟨q.ordered.cellSlot j.val,h⟩
    ∃ idx : Fin p.rows.ordering.rings.length, idx.val = 0 ∧
      BoundaryFace p.restriction label.val (pieceSide p.lookup.cell (cuts label))
        (p.rows.ordering.rings.get idx) ∧
      RimSnapshot p.vertex t (p.layout.board.poly (p.rows.ordering.rings.get idx)) ∧
      locals = List.ofFn (fun i : Fin (rim (p.layout.board.kind (p.rows.ordering.rings.get idx))) =>
        (p.H.tail ((p.layout.board.poly (p.rows.ordering.rings.get idx)).dart i.val)).val) ∧
      names = List.ofFn (fun i : Fin (rim (p.layout.board.kind (p.rows.ordering.rings.get idx))) =>
        (p.vertex (p.H.tail ((p.layout.board.poly (p.rows.ordering.rings.get idx)).dart i.val))).val)
  root : ds.length ≤ q.ordered.cellSlot j.val → locals = [] ∧ names = [] ∧ kind = 0

private theorem array_words {N : Nat} {xs : List Nat} (size : xs.length = N)
    (value : Fin N → Nat) (read : ∀ i : Fin N, xs[i.val]? = some (value i)) :
    xs = List.ofFn value := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < N
  · rw [List.getElem?_ofFn,dite_eq_left h]
    exact read ⟨i,h⟩
  · rw [List.getElem?_ofFn,dite_eq_right h,List.getElem?_eq_none (by omega)]

private theorem transport_rim {m k l : Nat} {H : Rotation m k l} {vertex : Fin (m+1) → Fin (n+1)}
    {f : Fin (l+1)} {kind : Kind} {poly : Polygon H f kind}
    (view : Rebase.View ringLayout w floor v' t) (h : RimSnapshot vertex v' poly) : RimSnapshot vertex t poly := by
  have a₀ := view.ordinary 709 (by decide) (by decide)
  have a₁ := view.ordinary 710 (by decide) (by decide)
  exact ⟨(congrFun view.regs.symm 711).trans h.length,(congrFun view.regs.symm 712).trans h.code,
    (congrArg List.length a₀).trans h.localCount,(congrArg List.length a₁).trans h.nameCount,
    fun i => by rw [a₀]; exact h.original i,fun i => by rw [a₁]; exact h.names i⟩

private theorem transport_input (p : PreparedCell q w cuts plans j v')
    (a : State) (view : Rebase.View ringLayout w floor a t)
    (mem : ∀ x : Arr, x ≠ 709 → x ≠ 710 → a.arrs x = v'.arrs x)
    (regs : ∀ r : Reg, r < 641 ∨ (649 < r ∧ r ≠ 662 ∧ r ≠ 671 ∧ r ≠ 711 ∧ r ≠ 712) →
      a.regs r = v'.regs r) :
    Board.PiecePacked t p.H ∧ Board.FaceRows t p.rows.ordering p.rows.drop := by
  have actual (x : Arr) (ne : x ≠ Dispatch.buf) (empty : ringLayout.slot x = none)
      (n709 : x ≠ 709) (n710 : x ≠ 710) : t.arrs x = v'.arrs x :=
    (view.ordinary x ne empty).trans (mem x n709 n710)
  have actualReg (r : Reg) (h : r < 641 ∨ (649 < r ∧ r ≠ 662 ∧ r ≠ 671 ∧ r ≠ 711 ∧ r ≠ 712)) :
      t.regs r = v'.regs r :=
    (congrFun view.regs.symm r).trans (regs r h)
  have packed : Board.PiecePacked t p.H := by
    refine ⟨(actualReg 650 (by decide)).trans p.packed.order,
      (actualReg 651 (by decide)).trans p.packed.edges,?_,?_⟩
    · intro d
      cases h : d.2
      · change (t.arrs 636)[d.1.val]? = _
        rw [actual 636 (by decide) (by decide) (by decide) (by decide)]
        simpa [h] using p.packed.ends d
      · change (t.arrs 637)[d.1.val]? = _
        rw [actual 637 (by decide) (by decide) (by decide) (by decide)]
        simpa [h] using p.packed.ends d
    · intro d; rw [actual 639 (by decide) (by decide) (by decide) (by decide)]; exact p.packed.steps d
  have rows : Board.FaceRows t p.rows.ordering p.rows.drop := by
    refine ⟨(actualReg 700 (by decide)).trans p.input.count,?_,?_,?_,p.input.dropValid⟩
    · rw [actual 700 (by decide) (by decide) (by decide) (by decide)]; exact p.input.kind
    · rw [actual 700 (by decide) (by decide) (by decide) (by decide)]; exact p.input.first
    · rw [actual 700 (by decide) (by decide) (by decide) (by decide)]; exact p.input.dropAt
  exact ⟨packed,rows⟩

private theorem short_rim (kind : Kind) : rim kind ≤ 5 := by fin_cases kind <;> decide

theorem ram_prepare_invocation (q : Prepared G ds source) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (low : ∀ l ∈ ds, ∀ x ∈ l.map G.tail, tri.graph.degree x ≤ 12)
    (j : Fin q.ordered.cellPostorder.length) (cursor : v.regs 793 = j.val)
    (parent : PieceParentFrame source v) (groups : ChildGrouped q.ordered.tree v)
    (plans : Plans n ds)
    (valid : ∀ i ∈ (q.ordered.cellPostorder.get j).kids, (plans i).Valid G i.val)
    (star : ∀ i ∈ (q.ordered.cellPostorder.get j).kids, hub (plans i).kind = true → i.val.length = 5)
    (bank : ∀ i : Fin ds.length, ringAt ds i ∈ (q.ordered.cellPostorder.get j).kids → RequestAt plans v i)
    (fit : 2*(n+1)+3*e+5*ds.length+100 < 2^w) (view : Rebase.View ringLayout w floor v s) :
    ∃ (u t : State) (time : Nat) (p : PreparedCell q w (q.cuts tri obs free) plans j t),
      Exec w prepareInvocation s t time ∧ time ≤ 24000*(p.e+p.lookup.incidentIDs.length+1)+1110 ∧
      Rebase.View ringLayout w floor u t ∧ Nonempty (CallRim p) ∧ t.arrs Dispatch.buf = s.arrs Dispatch.buf := by
  obtain ⟨a,ka,p,runA,feeA,component,slot,memA,regsA⟩ := ram_prepare_cell q tri obs free apart low j cursor
    parent groups plans valid star bank fit
  have parentA : PieceParentFrame source a := parent.trans
    ⟨fun i h => memA i (.inl (piece_parent_bound i h))
      ((piece_parent_bound i h).trans (by decide : 636 < 700)).ne,
      fun i h => regsA i (.inl (piece_register_bound i h))⟩
  obtain ⟨b,kb,runB,feeB,outer,root,memB,regsB⟩ := ram_snapshot_prepared p parentA component slot
  obtain ⟨t,kt,run,fee,viewT,_⟩ := view.exec
    (by decide : ringLayout.safe (.seq prepareCell snapshotOuterRim)) (runA.seq runB)
  obtain ⟨packed,rows⟩ := transport_input p b viewT memB regsB
  let pT : PreparedCell q w (q.cuts tri obs free) plans j t := {p with packed := packed, input := rows}
  have keep := run.arrs_eq_of_not_mem_writtenArrs (a := Dispatch.buf) (by decide)
  refine ⟨b,t,kt,pT,run,?_,viewT,?_,keep⟩
  · change kt ≤ 24000*(p.e+p.lookup.incidentIDs.length+1)+1110
    omega
  refine ⟨?_⟩
  by_cases inside : q.ordered.cellSlot j.val < ds.length
  · have rim : Board.RimAt t (t.arrs 709) (t.arrs 710) (t.regs 712) := by
      obtain ⟨i,zero,on,data⟩ := outer inside
      have rt := transport_rim viewT data
      exact ⟨rfl,rfl,rt.length.trans rt.localCount.symm,rfl,rt.localCount.trans rt.nameCount.symm,
        rt.localCount.trans_le (short_rim _)⟩
    refine ⟨t.arrs 709,t.arrs 710,t.regs 712,rim,?_,fun no => (Nat.not_lt_of_ge no inside).elim⟩
    intro h
    obtain ⟨j,slot,on,snapshot⟩ := outer h
    have new := transport_rim viewT snapshot
    exact ⟨j,slot,on,new,array_words new.localCount _ new.original,
      array_words new.nameCount _ new.names⟩
  · obtain ⟨len,code,locals,names⟩ := root (Nat.le_of_not_gt inside)
    refine ⟨[],[],0,⟨?_,?_,?_,?_,rfl,by decide⟩,fun h => (inside h).elim,fun _ => ⟨rfl,rfl,rfl⟩⟩
    · exact (viewT.ordinary 709 (by decide) (by decide)).trans locals
    · exact (viewT.ordinary 710 (by decide) (by decide)).trans names
    · exact (congrFun viewT.regs.symm 711).trans len
    · exact (congrFun viewT.regs.symm 712).trans code

end DFlat.Ram.Peel
