import RamCellCursor
import RamCellBoard
import RamRingPrelude

/-! Prepare a cell for the filled-board reduction using the physical
postorder cursor and the requests already produced by its children. -/
namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
  Plane.Rotation.Laminar Plane.Rotation.Laminar.CellModes Physical

def prepareCell : Cmd := .seq selectCell (.seq pieceProgram cellBoardProgram)

variable {n e f w : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s u : State}

noncomputable def Prepared.cuts (q : Prepared G ds s) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (i : Label ds) :
    Cut G q.ordered.root i.val :=
  make tri (obs _ i.property) (free _ i.property) (q.ordered.decomposition.off _ i.property)

structure PreparedCell (q : Prepared G ds s) (w : ℕ)
    (cuts : ∀ i : Label ds, Cut G q.ordered.root i.val)
    (plans : Plans n ds) (j : Fin q.ordered.cellPostorder.length) (t : State) where
  lookup : PieceLookup q.ordered w
  cell : lookup.cell = q.ordered.cellPostorder.get j
  m : ℕ
  e : ℕ
  f : ℕ
  H : Rotation m e f
  vertex : Fin (m+1) → Fin (n+1)
  restriction : G.Restriction H vertex (G.inducedEdges vertex)
  names : PieceNames lookup restriction
  image : ∀ x, x ∈ piece q.ordered.domains lookup.cell ↔ ∃ i, vertex i = x
  simple : H.Simple
  spherical : H.Spherical
  adj : ∀ a b, H.H a b ↔ G.H (vertex a) (vertex b)
  faces : CellFaces q.ordered.domains lookup.cell cuts restriction
  placement : Placement G lookup.cell
  requests : Requests placement
  installed : ∀ i ∈ lookup.cell.kids, ofRequests requests i = plans i
  outer : ∀ i, lookup.cell.key = some i → requests.drop i = none ∧ (4 ≤ i.val.length → Tile.hub (placement.kind i) = true)
  childHub : ∀ i ∈ lookup.cell.kids, Tile.hub (placement.kind i) = true → i.val.length = 5
  layout : CellLayout placement restriction cuts
  rows : CellRows layout requests lookup.incidentIDs
  packed : Board.PiecePacked t H
  input : Board.FaceRows t rows.ordering rows.drop
  drops : Board.DropRows layout requests rows.drop

theorem ram_prepare_cell (q : Prepared G ds s) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (low : ∀ l ∈ ds, ∀ x ∈ l.map G.tail, tri.graph.degree x ≤ 12)
    (j : Fin q.ordered.cellPostorder.length) (cursor : u.regs 793 = j.val)
    (keep : PieceParentFrame s u) (groups : ChildGrouped q.ordered.tree u)
    (plans : Plans n ds)
    (valid : ∀ i ∈ (q.ordered.cellPostorder.get j).kids, (plans i).Valid G i.val)
    (star : ∀ i ∈ (q.ordered.cellPostorder.get j).kids, Tile.hub (plans i).kind = true → i.val.length = 5)
    (bank : ∀ i : Fin ds.length, ringAt ds i ∈ (q.ordered.cellPostorder.get j).kids → RequestAt plans u i)
    (fit : 2*(n+1)+3*e+5*ds.length+100 < 2^w) :
    ∃ (t : State) (time : ℕ) (p : PreparedCell q w (q.cuts tri obs free) plans j t),
      Exec w prepareCell u t time ∧ time ≤ 8000*(p.e+p.lookup.incidentIDs.length+1) ∧
      t.regs 640 = p.lookup.component.val ∧ t.regs 689 = q.ordered.cellSlot j.val ∧
      (∀ a : Arr, (a < 636 ∨ 639 < a) → a ≠ 700 → t.arrs a = u.arrs a) ∧
      ∀ k : ℕ, k < 640 ∨ 700 < k → t.regs k = u.regs k := by
  let o := q.ordered
  let c := o.cellPostorder.get j
  have hc := (o.cell_postorder_perm apart).mem_iff.mp (List.get_mem o.cellPostorder j)
  obtain ⟨z,hz,off,component⟩ := o.cellFor_label tri obs free apart j
  let p : PieceLookup o w := ⟨c,hc,z,hz,off,obs,q.vertices,q.edges,q.owners,q.endpoints,fit⟩
  have ringCount : u.regs 600 = ds.length := (keep.2 600 (by decide)).trans o.rings.count
  have root : u.regs 610 = o.tree.root.val := (keep.2 610 (by decide)).trans o.memory.root
  have atLimit : j.val < ds.length+1 := (Fin.cast o.cell_postorder_length j).isLt
  have jBounds : j.val ≤ ds.length := by omega
  obtain ⟨a,first,select,tmFirst,slot,atCell,arrA,regA⟩ :=
    ram_select_cell (w:=w) o (by omega) cursor jBounds ⟨keep.1 613 (by decide),keep.1 614 (by decide)⟩ ringCount root
  have parentA : PieceParentFrame s a :=
    ⟨fun k h => (congrFun arrA k).trans (keep.1 k h),fun k h =>
      (regA k (((piece_register_bound k h).trans (by decide : 640 < 689)).ne) (piece_register_bound k h).ne).trans (keep.2 k h)⟩
  have atKey : a.regs 640 = p.component.val := atCell.trans (congrArg Fin.val component.symm)
  obtain ⟨vertex,l,H,r,b,second,build,tmSecond,packed,frame,keyB,names,image,simple,sphere,adj,faces⟩ :=
    ram_build_cell_at p tri free apart low q.arrays parentA atKey
  obtain ⟨place,req,installed,cap,parent,childHub⟩ :=
    cell_install p plans (o.ring_id_injective apart) valid star
  obtain ⟨layout⟩ := faces.layout apart simple place
  obtain ⟨rows⟩ := cell_rows layout req faces adj p.incidentIDs p.incidentIDs_nodup
    (o.ring_id_injective apart) p.incident_complete
  have groupB : ChildGrouped o.tree b := groups.transport (fun k hk _ =>
    (frame.1 k (.inr ((by decide : 639 < 680).trans_le hk))).trans (congrFun arrA k))
  have bankB (i : Fin ds.length) (hi : ringAt ds i ∈ p.cell.kids) : RequestAt plans b i := by
    have read := bank i hi
    have old (j : Arr) (h : 639 < j) := (frame.1 j (.inr h)).trans (congrFun arrA j)
    unfold RequestAt at *
    rw [old 685 (by decide),old 686 (by decide),old 687 (by decide)]
    exact read
  obtain ⟨t,third,rowRun,tmThird,rowInput,drops,boardPacked,arrT,regT⟩ :=
    ram_cell_board_rows names tri free apart q.arrays faces rows
      (piece_vertices_nodup o tri obs free apart c hc z hz off)
      (piece_edges_nodup o tri obs free apart c hc z hz off)
      (parentA.trans frame.parent) packed groupB keyB
      plans bankB installed cap
  let result : PreparedCell q w (q.cuts tri obs free) plans j t :=
    ⟨p,rfl,_,_,l,H,vertex,r,names,image,simple,sphere,adj,faces,place,req,installed,parent,childHub,
      layout,rows,boardPacked,rowInput,drops⟩
  refine ⟨t,first+(second+third),result,select.seq (build.seq rowRun),?_,?_,?_,?_,?_⟩
  · change second ≤ 6600*((pieceEdges o c z).length+1) at tmSecond
    change first+(second+third) ≤ 8000*((pieceEdges o c z).length+p.incidentIDs.length+1)
    omega
  · exact (regT 640 (by decide)).trans keyB
  · exact (regT 689 (by decide)).trans ((frame.2 689 (by decide)).trans slot)
  · intro j h ne
    exact (arrT j ne).trans ((frame.1 j h).trans (congrFun arrA j))
  · intro j h
    have n689 : j ≠ 689 := by omega
    have n640 : j ≠ 640 := by omega
    have out : j < 640 ∨ 679 < j := h.imp id (fun h => (by decide : 679 < 700).trans h)
    exact (regT j (by omega)).trans ((frame.2 j out).trans (regA j n689 n640))

end DFlat.Ram.Peel
