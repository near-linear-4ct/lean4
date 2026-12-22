import RamPieceCounts
import RamPieceDartSeek
import RamPieceDartStore

/-! Build the rotation of the cell named by register 640 directly from
the original graph and its vertex and edge buckets. -/
namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
  Plane.Rotation.Laminar Plane.Restrict Physical

def buildPieceDart : Cmd :=
  .seq pieceLift (.seq pieceTail (.seq pieceNext pieceWriteDart))

def pieceProgram : Cmd := .seq pieceCounts (buildPiece buildPieceDart)

theorem PieceFrame.trans {s t u : State} (st : PieceFrame s t) (tu : PieceFrame t u) :
    PieceFrame s u :=
  ⟨fun j h => (tu.1 j h).trans (st.1 j h),fun j h => (tu.2 j h).trans (st.2 j h)⟩

variable {n e f w m k l : ℕ} {G : Rotation n e f} {H : Rotation m k l}
    {ds : List (List (Plane.Dart e))} {s u : State} {o : Ordered G ds s}
    {vertex : Fin (m+1) → Fin (n+1)} {r : G.Restriction H vertex (G.inducedEdges vertex)}

private theorem DartQueryFrame.piece {t : State} (h : DartQueryFrame u t) : PieceFrame u t :=
  ⟨fun j _ => congrFun h.1 j,fun j h' => h.2 j
    (h'.elim (fun h => .inl (h.trans (by decide : 640 < 641)))
      (fun h => .inr (.inr ((by decide : 656 < 679).trans h))))⟩

theorem ram_build_piece_dart {p : PieceLookup o w} (names : PieceNames p r) (ambient : Arrays s G)
    (vNodup : (pieceVertices o p.cell p.representative).Nodup)
    (eNodup : (pieceEdges o p.cell p.representative).Nodup)
    {a : Plane.Dart k} {steps : ℕ}
    (seek : SeekCost G.around (fun b => G.inducedEdges vertex b.1)
      (G.step (r.lift a)) (r.lift (H.step a)) steps) (bound : steps ≤ 12)
    (parent : PieceParentFrame s u) (input : PieceDartInput H a p.component.val u) :
    ∃ t time, Exec w buildPieceDart u t time ∧ time ≤ 3200 ∧ t.arrs = (storeDart H a u).arrs ∧
      t.regs 640 = u.regs 640 ∧ t.regs 650 = u.regs 650 ∧ t.regs 651 = u.regs 651 ∧
      t.regs 653 = u.regs 653 ∧ t.regs 657 = u.regs 657 ∧ t.regs 658 = u.regs 658 ∧
      ∀ j, j < 640 ∨ 679 < j → t.regs j = u.regs j := by
  have fit := p.fit
  have sizes := piece_sizes r
  obtain ⟨v,x,up,tmX,vFrame,liftAt,vAbs⟩ :=
    ram_piece_lift names parent input.component input.cursor
  obtain ⟨q,y,tail,tmY,qFrame,tailAt,qLift,qAbs⟩ := ram_piece_tail names vNodup
    (parent.trans vFrame.piece.parent) ((vFrame.2 640 (by decide)).trans input.component) liftAt
  have qKeep := vFrame.trans qFrame
  obtain ⟨b,z,next,tmZ,bArr,nextAt,bTail,bAbs,bKeep⟩ :=
    ram_piece_next names ambient eNodup seek (parent.trans qKeep.piece.parent)
      ((qKeep.2 640 (by decide)).trans input.component) (qLift.trans liftAt)
      (qAbs.trans (vAbs.trans input.absent))
  have same : b.arrs = u.arrs := bArr.trans qKeep.1
  have regs (j : ℕ) (outside : j < 641 ∨ (649 < j ∧ j < 654) ∨ 656 < j) (ne : j ≠ 660) : b.regs j = u.regs j :=
    (bKeep j outside ne).trans (qKeep.2 j outside)
  have printCursor : b.regs 657 = idx a := (regs 657 (by decide) (by decide)).trans input.cursor
  obtain ⟨cost,tmCost,put,tRegs⟩ := ram_piece_write (by omega : m+1+2*k+20 < 2^w)
    printCursor (bTail.trans tailAt) nextAt (by rw [same]; exact input.left)
    (by rw [same]; exact input.right) (by rw [same]; exact input.around) (by rw [same]; exact input.next)
  refine ⟨storeDart H a b,x+(y+(z+cost)),up.seq (tail.seq (next.seq put)),by omega,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [storeDart,State.writeArr,State.setArr,same]
  · rw [tRegs]; exact regs 640 (by decide) (by decide)
  · rw [tRegs]; exact regs 650 (by decide) (by decide)
  · rw [tRegs]; exact regs 651 (by decide) (by decide)
  · rw [tRegs,bAbs,input.absent]
  · rw [tRegs]; exact regs 657 (by decide) (by decide)
  · rw [tRegs]; exact regs 658 (by decide) (by decide)
  · intro j outside
    rw [tRegs]
    exact regs j (outside.elim (fun h => .inl (h.trans (by decide : 640 < 641)))
      (fun h => .inr (.inr ((by decide : 656 < 679).trans h))))
      (outside.elim (fun h => (h.trans (by decide : 640 < 660)).ne)
        (fun h => ((by decide : 660 < 679).trans h).ne.symm))

theorem ram_piece_program {p : PieceLookup o w} (names : PieceNames p r)
    (ambient : Arrays s G) (parent : PieceParentFrame s u) (component : u.regs 640 = p.component.val)
    (vNodup : (pieceVertices o p.cell p.representative).Nodup)
    (eNodup : (pieceEdges o p.cell p.representative).Nodup)
    (seek : ∀ a : Plane.Dart k, ∃ steps ≤ 12, SeekCost G.around (fun b => G.inducedEdges vertex b.1)
      (G.step (r.lift a)) (r.lift (H.step a)) steps) :
    ∃ t time, Exec w pieceProgram u t time ∧ time ≤ 6600*(k+1) ∧ PiecePacked t H ∧ PieceFrame u t ∧
      t.regs 640 = p.component.val := by
  have fit := p.fit
  have sizes := piece_sizes r
  obtain ⟨v,boot,counts,tmBoot,arrs,key,ord,edges,absent,regs⟩ := ram_piece_counts names parent component
  have keep : PieceFrame u v :=
    ⟨fun j _ => congrFun arrs j,fun j h => regs j (h.imp (fun h => h.trans (by decide : 640 < 650))
      (fun h => (by decide : 653 < 679).trans h))⟩
  obtain ⟨t,time,build,tmBuild,packed,frame,keyAt⟩ :=
    ram_build_piece (w:=w) H p.component.val buildPieceDart key ord edges absent (by omega) (C:=3200) (fun a u frame atA => by
      obtain ⟨steps,cost,run⟩ := seek a
      exact ram_build_piece_dart names ambient vNodup eNodup run cost (parent.trans (keep.trans frame).parent) atA)
  exact ⟨t,boot+time,counts.seq build,by omega,packed,keep.trans frame,keyAt⟩

theorem ram_build_cell_at (p : PieceLookup o w) (tri : G.Triangulated)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (low : ∀ l ∈ ds, ∀ x ∈ l.map G.tail, tri.graph.degree x ≤ 12)
    (ambient : Arrays s G) (parent : PieceParentFrame s u) (component : u.regs 640 = p.component.val) :
    let vs := pieceVertices o p.cell p.representative
    let es := pieceEdges o p.cell p.representative
    let cuts (i : Label ds) := make tri (p.obstructing _ i.property) (free _ i.property)
      (o.decomposition.off _ i.property)
    ∃ (vertex : Fin (vs.length-1+1) → Fin (n+1)) (l : ℕ)
      (H : Rotation (vs.length-1) es.length l) (r : G.Restriction H vertex (G.inducedEdges vertex))
      (t : State) (time : ℕ),
      Exec w pieceProgram u t time ∧ time ≤ 6600*(es.length+1) ∧
      PiecePacked t H ∧ PieceFrame u t ∧ t.regs 640 = p.component.val ∧ PieceNames p r ∧
      (∀ x, x ∈ piece o.domains p.cell ↔ ∃ j, vertex j = x) ∧
      H.Simple ∧ H.Spherical ∧ (∀ a b, H.H a b ↔ G.H (vertex a) (vertex b)) ∧
      CellFaces o.domains p.cell cuts r := by
  dsimp only
  obtain ⟨v,l,H,vertexAt,image,simple,sphere,adj,r,edgeAt,faces⟩ :=
    piece_map_exists o tri p.obstructing free apart p.cell p.cellMem p.representative p.owns p.off
  have vmem := (piece_vertices_perm o tri p.obstructing free apart p.cell p.cellMem
    p.representative p.owns p.off).mem_iff.mpr (own_subset_piece p.owns)
  have vpos := List.length_pos_of_mem vmem
  have vsLen : (pieceVertices o p.cell p.representative).length =
      (pieceVertices o p.cell p.representative).length-1+1 := by omega
  have names : PieceNames p r := by
    refine ⟨vsLen,rfl,?_,fun i => (edgeAt i).symm⟩
    intro j
    have eq := vertexAt j
    have valid : j.val < (pieceVertices o p.cell p.representative).length := (Fin.cast vsLen.symm j).isLt
    rw [List.getElem?_eq_getElem valid] at eq
    exact Option.some.inj eq
  have seek (a : Plane.Dart _) := cell_seek_bound o.decomposition tri
    (fun i => make tri (p.obstructing _ i.property) (free _ i.property) (o.decomposition.off _ i.property))
    apart p.cellMem image r low a
  obtain ⟨t,time,run,timing,packed,frame,keyAt⟩ := ram_piece_program names ambient parent component
    (piece_vertices_nodup o tri p.obstructing free apart p.cell p.cellMem p.representative p.owns p.off)
    (piece_edges_nodup o tri p.obstructing free apart p.cell p.cellMem p.representative p.owns p.off)
    (fun a => by obtain ⟨steps,run,le,_⟩ := seek a; exact ⟨steps,le,run⟩)
  exact ⟨v,l,H,r,t,time,run,timing,packed,frame,keyAt,names,image,simple,sphere,adj,faces⟩

theorem ram_build_cell (p : PieceLookup o w) (tri : G.Triangulated)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (low : ∀ l ∈ ds, ∀ x ∈ l.map G.tail, tri.graph.degree x ≤ 12)
    (ambient : Arrays s G) (component : s.regs 640 = p.component.val) :
    let vs := pieceVertices o p.cell p.representative
    let es := pieceEdges o p.cell p.representative
    let cuts (i : Label ds) := make tri (p.obstructing _ i.property) (free _ i.property)
      (o.decomposition.off _ i.property)
    ∃ (vertex : Fin (vs.length-1+1) → Fin (n+1)) (l : ℕ)
      (H : Rotation (vs.length-1) es.length l) (r : G.Restriction H vertex (G.inducedEdges vertex))
      (t : State) (time : ℕ),
      Exec w pieceProgram s t time ∧ time ≤ 6600*(es.length+1) ∧
      PiecePacked t H ∧ PieceFrame s t ∧ PieceNames p r ∧
      (∀ x, x ∈ piece o.domains p.cell ↔ ∃ j, vertex j = x) ∧
      H.Simple ∧ H.Spherical ∧ (∀ a b, H.H a b ↔ G.H (vertex a) (vertex b)) ∧
      CellFaces o.domains p.cell cuts r :=
  by
    obtain ⟨v,l,H,r,t,time,run,timing,packed,frame,_,names,image,simple,sphere,adj,faces⟩ :=
      ram_build_cell_at p tri free apart low ambient ⟨fun _ _ => rfl,fun _ _ => rfl⟩ component
    exact ⟨v,l,H,r,t,time,run,timing,packed,frame,names,image,simple,sphere,adj,faces⟩

end DFlat.Ram.Peel
