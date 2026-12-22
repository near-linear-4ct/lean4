import RamBoardRequests

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation Plane.Rotation.Laminar
  Plane.Rotation.Laminar.CellModes Plane.Tile Physical

def cellBoardRow : Cmd := .seq incidentIDAt (.seq readBoardRequest buildBoardRow)
def cellBoardProgram : Cmd := .seq seedIncidentRows (boardRowProgram cellBoardRow)

variable {n e f w m k l : ℕ} {G : Rotation n e f} {H : Rotation m k l}
    {ds : List (List (Plane.Dart e))} {s u : State} {o : Ordered G ds s}
    {v : Fin (m+1) → Fin (n+1)} {p : PieceLookup o w}
    {r : G.Restriction H v (G.inducedEdges v)}
    {cuts : ∀ i : Label ds, Cut G o.root i.val}
    {place : Placement G p.cell} {layout : CellLayout place r cuts} {q : Requests place}

theorem ram_cell_board_rows (names : PieceNames p r) (tri : G.Triangulated)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds) (ambient : Arrays s G)
    (faces : CellFaces o.domains p.cell cuts r) (rows : CellRows layout q p.incidentIDs)
    (vNd : (pieceVertices o p.cell p.representative).Nodup)
    (eNd : (pieceEdges o p.cell p.representative).Nodup)
    (parent : PieceParentFrame s u) (packed : PiecePacked u H)
    (groups : ChildGrouped o.tree u) (key : u.regs 640 = p.component.val)
    (plans : Plans n ds)
    (children : ∀ i : Fin ds.length, ringAt ds i ∈ p.cell.kids → RequestAt plans u i)
    (installed : ∀ i ∈ p.cell.kids, ofRequests q i = plans i)
    (cap : ∀ i : Fin ds.length, p.cell.key = some (ringAt ds i) →
      ofRequests q (ringAt ds i) = initialRingRequest p i) :
    ∃ t time, Exec w cellBoardProgram u t time ∧ time ≤ 1250*(p.incidentIDs.length+1) ∧
      Board.FaceRows t rows.ordering rows.drop ∧
      Board.DropRows layout q rows.drop ∧ Board.PiecePacked t H ∧
      (∀ j : Arr, j ≠ 700 → t.arrs j = u.arrs j) ∧
      ∀ j : ℕ, j < 641 ∨ (677 < j ∧ j ≠ 700) → t.regs j = u.regs j := by
  let order := rows.ordering
  have fit := p.fit
  have eSmall := (piece_sizes r).2
  have many := p.incident_bound
  have countBound : order.rings.length ≤ ds.length := rows.length ▸ many
  obtain ⟨a,boot,seed,bootCost,init,arrSeed,regSeed⟩ := ram_seed_incident_rows p groups parent key
  have count : a.regs 700 = order.rings.length := init.count.trans rows.length.symm
  have still (k : ℕ) (h : k < 641 ∨ (677 < k ∧ k ≠ 700) ∨ k = 650 ∨ k = 651) : a.regs k = u.regs k :=
    regSeed k (show k ≠ 675 by omega) (show k ≠ 676 by omega) (show k ≠ 677 by omega) (show k ≠ 700 by omega)
  have step (i : Fin order.rings.length) (b : State) (fr : boardRowFrame a b)
      (cursor : b.regs 673 = i.val) (capacity : (b.arrs 700).length = 3*order.rings.length) :
      ∃ t time, Exec w cellBoardRow b t time ∧ time ≤ 1150 ∧ t.regs 673 = i.val ∧ boardRowFrame b t ∧
        (t.arrs 700).length = (b.arrs 700).length ∧ RowWords order rows.drop t i ∧
        ∀ j : ℕ, j < 3*i.val → (t.arrs 700)[j]? = (b.arrs 700)[j]? := by
    let j := Fin.cast rows.length i
    let ir := p.incidentIDs.get j
    let face := order.rings.get i
    let polygon := layout.board.poly face
    let label := ringAt ds ir
    have inc : IncidentRing p.cell label := (p.incident_mem _).mp (List.get_mem _ j)
    have on : BoundaryFace r label.val (pieceSide p.cell (cuts label)) face := by simpa [j,ir,label,face,order] using rows.onFace j
    have sameArr (k : Arr) (h : k ≠ 700) : b.arrs k = u.arrs k :=
      (fr.1 k h).trans (congrFun arrSeed k)
    have readB (k : ℕ) (h : k < 641 ∨ k = 650 ∨ k = 651) : b.regs k = u.regs k :=
      (fr.2 k (show k < 641 ∨ 673 < k ∨ k = 650 ∨ k = 651 by omega)).trans
        (still k (by omega))
    have parentB : PieceParentFrame s b :=
      ⟨fun k h => (sameArr k (((piece_parent_bound k h).trans (by decide : 636 < 700)).ne)).trans (parent.1 k h),
        fun k h => (readB k (.inl ((piece_register_bound k h).trans (by decide : 640 < 641)))).trans (parent.2 k h)⟩
    have childBuckets : ChildGrouped o.tree b := groups.transport (fun k _ hi =>
      sameArr k ((hi.trans_lt (by decide : 683 < 700)).ne))
    have values : IncidentRows p b := ⟨(fr.2 675 (by decide)).trans init.code,
      (fr.2 676 (by decide)).trans init.parentCount,(fr.2 677 (by decide)).trans init.start,(fr.2 700 (by decide)).trans init.count⟩
    obtain ⟨d,time,pick,pickCost,ring,arrD,regD⟩ := ram_incident_id_at p childBuckets values j cursor
    have parentD : PieceParentFrame s d :=
      ⟨fun k h => (congrFun arrD k).trans (parentB.1 k h),
        fun k h => (regD k (((piece_register_bound k h).trans (by decide : 640 < 663)).ne)).trans (parentB.2 k h)⟩
    have child (h : ¬ i.val < p.incomingRing.toList.length) : RequestAt plans d ir := by
      have data := children ir ((p.incident_slot j).2 h)
      have same (k : Arr) (h : k ≠ 700) := (congrFun arrD k).trans (sameArr k h)
      unfold RequestAt at *
      rw [same 685 (by decide),same 686 (by decide),same 687 (by decide)]
      exact data
    obtain ⟨e,z,read,readCost,kindAt,startAt,dropAt,arrE,regE⟩ :=
      ram_read_board_request p plans ir parentD ring
        ((regD 676 (by decide)).trans values.parentCount) ((regD 673 (by decide)).trans cursor)
        (i.isLt.trans_le countBound) child
    have request : (if i.val < p.incomingRing.toList.length then initialRingRequest p ir else plans label) =
        ofRequests q label := by
      by_cases early : i.val < p.incomingRing.toList.length
      · rw [ite_eq_left early]
        exact (cap ir ((p.incident_slot j).1 early)).symm
      · rw [ite_eq_right early]
        exact (installed label ((p.incident_slot j).2 early)).symm
    rw [request] at kindAt startAt dropAt
    have align := layout.atRing faces on
    have kindWord : e.regs 667 = (layout.board.kind face).val := kindAt.trans (congrArg Fin.val align.1.symm)
    have firstWord : e.regs 665 = (v (H.tail (polygon.dart 0))).val := startAt.trans (congrArg Fin.val align.2.symm)
    have dropField := rows.dropAt j
    have actualDrop : e.regs 666 = if rows.drop face = 0 then 0 else
        (v (H.tail (polygon.dart (rows.drop face-1)))).val+1 := by
      change e.regs 666 = requestDrop (q.drop label) at dropAt
      have eq : rows.ordering.rings.get (Fin.cast rows.length.symm j) = face := by simp [j,face,order]
      dsimp only at dropField
      rw [eq] at dropField
      change (match q.drop label with
        | none => rows.drop face = 0
        | some y => rows.drop face ≠ 0 ∧ v (H.tail (polygon.dart (rows.drop face-1))) = y) at dropField
      cases value : q.drop label with
      | none => rw [value] at dropField dropAt; simp [dropField,dropAt,requestDrop]
      | some y => rw [value] at dropField dropAt; simp [dropField.1,dropField.2,dropAt,requestDrop]
    have dropFits : rows.drop face = 0 ∨ 3 ≤ rows.drop face ∧ rows.drop face < rim (layout.board.kind face) := by
      rcases rows.dropValid face with h|⟨_,h⟩
      · exact .inl h
      · exact .inr h
    have keepE (k : ℕ) (h : k < 641 ∨ 673 ≤ k ∨ k = 650 ∨ k = 651) : e.regs k = b.regs k :=
      (regE k (by omega) (by omega) (by omega) (by omega) (by omega)).trans (regD k (by omega))
    have memE := arrE.trans arrD
    have parentE : PieceParentFrame s e :=
      ⟨fun k h => (congrFun memE k).trans (parentB.1 k h),fun k h =>
        (keepE k (.inl ((piece_register_bound k h).trans (by decide : 640 < 641)))).trans (parentB.2 k h)⟩
    have hArr (k : Arr) (h : k ≠ 700) : e.arrs k = u.arrs k := (congrFun memE k).trans (sameArr k h)
    have readReg (k : ℕ) (h : k = 640 ∨ k = 650 ∨ k = 651) : e.regs k = u.regs k :=
      (keepE k (by omega)).trans (readB k (by omega))
    have packedE : PiecePacked e H := ⟨(readReg 650 (by decide)).trans packed.order,
      (readReg 651 (by decide)).trans packed.edges,fun a => by
        rw [hArr _ (by cases a.2 <;> decide)]; exact packed.tail a,
      fun a => by rw [hArr 638 (by decide)]; exact packed.around a,
      fun a => by rw [hArr 639 (by decide)]; exact packed.step a⟩
    have bound : 3*i.val+2 < (e.arrs 700).length := by rw [memE,capacity]; have := i.isLt; omega
    obtain ⟨t,k,store,tm,kAt,firstAt,dAt,len,arrs,old,regs⟩ :=
      ram_build_board_row names tri free apart ambient vNd eNd ir inc polygon on parentE
        packedE ((readReg 640 (by decide)).trans key)
        ((regE 663 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ring)
        firstWord dropFits actualDrop ((keepE 673 (by decide)).trans cursor) kindWord bound
        (by have := i.isLt; omega)
    refine ⟨t,time+(z+k),pick.seq (read.seq store),by omega,?_,⟨?_,?_⟩,?_,⟨kAt,firstAt,dAt⟩,?_⟩
    · exact (regs 673 (by decide)).trans ((keepE 673 (by decide)).trans cursor)
    · intro j h; exact (arrs j h).trans (congrFun memE j)
    · intro j h; exact (regs j (by omega)).trans (keepE j (by omega))
    · exact len.trans (congrArg (fun a => (a 700).length) memE)
    · intro j h; exact (old j (.inl h)).trans (by rw [memE])
  obtain ⟨t,time,run,tm,ready,frame⟩ :=
    ram_board_rows order rows.drop rows.dropValid cellBoardRow count (by omega) (C:=1150) step
  have final (j : ℕ) (h : j = 650 ∨ j = 651 ∨ j < 641 ∨ (677 < j ∧ j ≠ 700)) : t.regs j = u.regs j :=
    (frame.2 j (show j < 641 ∨ 673 < j ∨ j = 650 ∨ j = 651 by omega)).trans
      (still j (by omega))
  have keep (j : Arr) (h : j ≠ 700) : t.arrs j = u.arrs j := (frame.1 j h).trans (congrFun arrSeed j)
  refine ⟨t,boot+time,seed.seq run,?_,ready,rows.drop_rows (fun i h => (p.incident_complete i).mp h),
    ⟨(final 650 (by decide)).trans packed.order,(final 651 (by decide)).trans packed.edges,?_,?_⟩,keep,?_⟩
  · change time ≤ 1200*(order.rings.length+1) at tm
    rw [rows.length] at tm
    omega
  · intro a; rw [keep _ (by cases a.2 <;> decide)]; exact packed.tail a
  · intro a; rw [keep 639 (by decide)]; exact packed.step a
  · intro j h; exact final j (by omega)

end DFlat.Ram.Peel
