import RamRingStart
import RamFaceTarget
import RamBoardRowWrite

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
  Plane.Rotation.Laminar Plane.Tile Plane.Restrict Physical

variable {n e f w m k l : ℕ} {G : Rotation n e f} {H : Rotation m k l}
    {ds : List (List (Plane.Dart e))} {s u : State} {o : Ordered G ds s}
    {v : Fin (m+1) → Fin (n+1)} {p : PieceLookup o w}
    {r : G.Restriction H v (G.inducedEdges v)}
    {cuts : ∀ i : Label ds, Cut G o.root i.val}

private def dropSearch : Cmd :=
  .ite (.reg 666)
    (.seq (findNamedFaceVertex 666 1) (.assign 672 (.op .add (.reg 672) (.const 1))))
    (.assign 672 (.const 0))

def locateBoardRow : Cmd :=
  .seq ringStart (.seq numberDart (.seq (findNamedFaceVertex 665 0)
    (.seq (.assign 664 (.reg 662)) dropSearch)))

def buildBoardRow : Cmd := .seq locateBoardRow writeBoardRow

private theorem mat_frame {a b : State} (h : b.arrs = a.arrs)
    (keep : ∀ j : ℕ, j < 640 → b.regs j = a.regs j) : PieceParentFrame a b :=
  ⟨fun j _ => congrFun h j,fun j hj => keep j (piece_register_bound j hj)⟩

private theorem mat_pack {a b : State} (h : PiecePacked a H) (arrs : b.arrs = a.arrs)
    (key : b.regs 650 = a.regs 650) (count : b.regs 651 = a.regs 651) : PiecePacked b H :=
  ⟨key.trans h.order,count.trans h.edges,fun d => by rw [arrs]; exact h.tail d,
    fun d => by rw [arrs]; exact h.around d,fun d => by rw [arrs]; exact h.step d⟩

theorem ram_locate_board_row (names : PieceNames p r) (tri : G.Triangulated)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds) (ambient : Arrays s G)
    (vNd : (pieceVertices o p.cell p.representative).Nodup)
    (eNd : (pieceEdges o p.cell p.representative).Nodup)
    (i : Fin ds.length) (incident : IncidentRing p.cell (ringAt ds i))
    {j : Fin (l+1)} {kind : Kind} (b : Polygon H j kind)
    (face : BoundaryFace r (ringAt ds i).val (pieceSide p.cell (cuts (ringAt ds i))) j)
    (parent : PieceParentFrame s u) (packed : PiecePacked u H) (key : u.regs 640 = p.component.val)
    (ring : u.regs 663 = i.val) (startAt : u.regs 665 = (v (H.tail (b.dart 0))).val)
    {drop : ℕ} (dropBound : drop = 0 ∨ 3 ≤ drop ∧ drop < rim kind)
    (dropAt : u.regs 666 = if drop = 0 then 0 else (v (H.tail (b.dart (drop-1)))).val+1) :
    ∃ t time, Exec w locateBoardRow u t time ∧ time ≤ 1060 ∧
      t.regs 664 = idx (b.dart 0) ∧ t.regs 672 = drop ∧ t.arrs = u.arrs ∧
      ∀ j : ℕ, j < 641 ∨ 673 ≤ j ∨ j = 667 ∨ j = 650 ∨ j = 651 → t.regs j = u.regs j := by
  have fit := p.fit
  have sizes := piece_sizes r
  have short : rim kind ≤ 5 := by fin_cases kind <;> decide
  have positive : 0 < rim kind := by fin_cases kind <;> decide
  obtain ⟨a,z,x,orient,tmX,zDart,on,zArr,zRegs⟩ :=
    ram_ring_start (cuts:=cuts) tri free apart ambient i incident face parent key ring
  have frameZ : PieceParentFrame s z := parent.trans (mat_frame zArr (fun j h => zRegs j (by omega) (by omega) (by omega) (by omega)))
  obtain ⟨q,y,number,tmY,qDart,qArr,qRegs⟩ := ram_number_dart names a eNd frameZ
    ((zRegs 640 (by decide) (by decide) (by decide) (by decide)).trans key) zDart
  have oldQ (j : ℕ) (ne : j ≠ 662) (out : j < 641 ∨ 649 < j)
      (n1 : j ≠ 661) (n2 : j ≠ 668) (n3 : j ≠ 669) : q.regs j = u.regs j :=
    (qRegs j ne out).trans (zRegs j n1 ne n2 n3)
  have frameQ : PieceParentFrame s q := parent.trans (mat_frame (qArr.trans zArr) (fun j h =>
    oldQ j (by omega) (by omega) (by omega) (by omega) (by omega)))
  have packedQ := mat_pack packed (qArr.trans zArr) (oldQ 650 (by decide) (by decide) (by decide) (by decide) (by decide))
    (oldQ 651 (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨start,hs,ea⟩ := b.onto a on
  obtain ⟨steps,bound,search,_⟩ := polygon_find b hs positive
  obtain ⟨f,time,find,tmFind,atStart,_,fArr,fRegs⟩ :=
    ram_find_named_face_vertex names vNd frameQ packedQ (show SeekCost H.step _ a (b.dart 0) steps from ea ▸ search)
      (bound.trans short) ((oldQ 640 (by decide) (by decide) (by decide) (by decide) (by decide)).trans key) qDart
      (show q.regs 665 = (v (H.tail (b.dart 0))).val+0 from
        (oldQ 665 (by decide) (by decide) (by decide) (by decide) (by decide)).trans startAt) (by decide)
  let f' := f.setReg 664 (idx (b.dart 0))
  have save : Exec w (.assign 664 (.reg 662)) f f' 2 :=
    .assign (LookupEval.reg atStart ((Add.bound _).trans (by omega)))
  have same : f'.arrs = u.arrs := fArr.trans (qArr.trans zArr)
  have oldF (j : ℕ) (pass : j < 641 ∨ (649 < j ∧ j ≠ 653 ∧ j ≠ 662 ∧ j ≠ 670 ∧ j ≠ 671 ∧ j ≠ 672))
      (no664 : j ≠ 664) (out : j < 641 ∨ 649 < j) (n661 : j ≠ 661) (n662 : j ≠ 662)
      (n668 : j ≠ 668) (n669 : j ≠ 669) : f'.regs j = u.regs j :=
    (State.setReg_regs_ne _ _ no664).trans ((fRegs j pass).trans (oldQ j n662 out n661 n668 n669))
  have dropF : f'.regs 666 = if drop = 0 then 0 else (v (H.tail (b.dart (drop-1)))).val+1 :=
    (oldF 666 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans dropAt
  have safe : ∀ j : ℕ, j < 641 ∨ 673 ≤ j ∨ j = 667 ∨ j = 650 ∨ j = 651 → f'.regs j = u.regs j := by
    intro j out
    exact oldF j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have go : ∃ t time, Exec w dropSearch f' t time ∧ time ≤ 390 ∧
      t.regs 664 = f'.regs 664 ∧ t.regs 672 = drop ∧ t.arrs = f'.arrs ∧
      ∀ j : ℕ, j < 641 ∨ 673 ≤ j ∨ j = 667 ∨ j = 650 ∨ j = 651 → t.regs j = f'.regs j := by
    by_cases empty : drop = 0
    · rw [ite_eq_left empty] at dropF
      have test := LookupEval.reg (w:=w) dropF (by omega)
      refine ⟨f'.setReg 672 0,3,.ite_false test (exec_setc (by omega)),by decide,by simp,by simp [empty],rfl,?_⟩
      intro j h
      exact State.setReg_regs_ne _ _ (show j ≠ 672 by omega)
    · have good := dropBound.resolve_left empty
      have loc : drop-1 < rim kind := by omega
      rw [ite_eq_right empty] at dropF
      have test := LookupEval.reg (w:=w) dropF
        ((Nat.add_lt_add_right (v (H.tail (b.dart (drop-1)))).isLt 1).trans (by omega))
      have parF : PieceParentFrame s f' := parent.trans (mat_frame same (fun j h => safe j (by omega)))
      have pF := mat_pack packed same
        (oldF 650 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (oldF 651 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      obtain ⟨k,hk,walk,whenZero⟩ := polygon_find b positive loc
      obtain ⟨t,time,find,tm,_,offset,arrs,regs⟩ := ram_find_named_face_vertex names vNd parF pF walk
        (hk.trans short) ((safe 640 (by decide)).trans key) atStart dropF (by decide)
      have value : t.regs 672+1 = drop := by rw [offset,whenZero rfl]; omega
      have set : Exec w (.assign 672 (.op .add (.reg 672) (.const 1))) t (t.setReg 672 drop) 4 := by
        apply Exec.assign
        rw [← value]
        exact LookupEval.add (LookupEval.reg rfl (by omega)) (eval_const (by omega)) (by omega)
      refine ⟨_,1+(time+4),.ite_true test (by omega) (find.seq set),by omega,?_,by simp,arrs,?_⟩
      · simpa using regs 664 (by decide)
      · intro j out
        exact (State.setReg_regs_ne _ _ (show j ≠ 672 by omega)).trans (regs _ (by omega))
  obtain ⟨t,k,solve,tmSolve,saved,drop,arrs,regs⟩ := go
  exact ⟨t,x+(y+(time+(2+k))),orient.seq (number.seq (find.seq (save.seq solve))),by omega,
    saved.trans (by simp [f']),drop,arrs.trans same,fun j out => (regs j out).trans (safe j out)⟩

theorem ram_build_board_row (names : PieceNames p r) (tri : G.Triangulated)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds) (ambient : Arrays s G)
    (vNd : (pieceVertices o p.cell p.representative).Nodup)
    (eNd : (pieceEdges o p.cell p.representative).Nodup)
    (i : Fin ds.length) (incident : IncidentRing p.cell (ringAt ds i))
    {j : Fin (l+1)} {kind : Kind} (b : Polygon H j kind)
    (face : BoundaryFace r (ringAt ds i).val (pieceSide p.cell (cuts (ringAt ds i))) j)
    (parent : PieceParentFrame s u) (packed : PiecePacked u H) (key : u.regs 640 = p.component.val)
    (ring : u.regs 663 = i.val) (startAt : u.regs 665 = (v (H.tail (b.dart 0))).val)
    {drop row : ℕ} (dropBound : drop = 0 ∨ 3 ≤ drop ∧ drop < rim kind)
    (dropAt : u.regs 666 = if drop = 0 then 0 else (v (H.tail (b.dart (drop-1)))).val+1)
    (cursor : u.regs 673 = row) (kindAt : u.regs 667 = kind.val)
    (bounds : 3*row+2 < (u.arrs 700).length) (word : 3*row+2*k+30 < 2^w) :
    ∃ t time, Exec w buildBoardRow u t time ∧ time ≤ 1100 ∧
      (t.arrs 700)[3*row]? = some kind.val ∧ (t.arrs 700)[3*row+1]? = some (idx (b.dart 0)) ∧
      (t.arrs 700)[3*row+2]? = some drop ∧ (t.arrs 700).length = (u.arrs 700).length ∧
      (∀ a : Arr, a ≠ 700 → t.arrs a = u.arrs a) ∧
      (∀ x : ℕ, x < 3*row ∨ 3*row+2 < x → (t.arrs 700)[x]? = (u.arrs 700)[x]?) ∧
      ∀ j : ℕ, j < 641 ∨ 673 ≤ j ∨ j = 667 ∨ j = 650 ∨ j = 651 → t.regs j = u.regs j := by
  obtain ⟨v,time,prepare,tm,atStart,atDrop,arrs,regs⟩ :=
    ram_locate_board_row names tri free apart ambient vNd eNd i incident b face parent packed key ring
      startAt dropBound dropAt
  have kindSmall := kind.isLt
  have code := Add.bound (b.dart 0)
  have rimSmall : rim kind ≤ 5 := by fin_cases kind <;> decide
  have dropSmall : drop ≤ 4 := by rcases dropBound with h|⟨_,h⟩ <;> omega
  obtain ⟨t,z,put,cost,keepRegs,capacity,kindWord,firstWord,dropWord,keepArr,unchanged⟩ :=
    ram_write_board_row (w:=w) ((regs 673 (by decide)).trans cursor) ((regs 667 (by decide)).trans kindAt)
      atStart atDrop (by rw [arrs]; exact bounds) (by omega)
  exact ⟨t,time+z,prepare.seq put,by omega,kindWord,firstWord,dropWord,capacity.trans (congrArg (fun a => (a 700).length) arrs),
    fun j h => (keepArr j h).trans (congrFun arrs j),fun j h => (unchanged j h).trans (by rw [arrs]),
    fun j h => (congrFun keepRegs j).trans (regs j h)⟩

end DFlat.Ram.Peel
