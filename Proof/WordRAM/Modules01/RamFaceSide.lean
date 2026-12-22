import RamPieceBuild
import RamBoardInput
import DFlat.Plane.CellModes

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
  Plane.Rotation.Laminar Physical DFlat.Structure

variable {n e f w m k l : ℕ} {G : Rotation n e f} {H : Rotation m k l}
    {ds : List (List (Plane.Dart e))} {s u : State} {o : Ordered G ds s}

theorem PiecePacked.board (h : PiecePacked u H) : Board.PiecePacked u H :=
  ⟨h.order,h.edges,h.tail,h.step⟩

theorem PieceLookup.piece_side (p : PieceLookup o w) (tri : G.Triangulated)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (cuts : ∀ i : Label ds, Cut G o.root i.val)
    {i : Label ds} (incident : IncidentRing p.cell i) {a : Plane.Dart e} (ha : a ∈ i.val) :
    pieceSide p.cell (cuts i) = decide (o.labels.root (G.opposite a) = p.component) := by
  let cut := cuts i
  let side := pieceSide p.cell cut
  have owns : flank G side a ∈ p.cell.own := by
    rcases incident with key | kid
    · rw [show side = cut.away from pieceSide_key cut key]
      exact o.decomposition.child_flank_mem cut apart ha p.cellMem key
    · rw [show side = cut.sides.side o.root from o.decomposition.pieceSide_kid p.cellMem cut kid]
      exact o.decomposition.parent_flank_mem cut apart ha p.cellMem kid
  have off (b : Bool) := cut.flank_offRings apart ha b
  have same : o.labels.root (flank G side a) = p.component := by
    apply (o.labels.component _ _ (off side) p.off).mpr
    exact ((o.decomposition.cell_iff_component tri p.obstructing free apart p.cellMem p.owns p.off).mp
      ⟨owns,off side⟩).rev
  have different : o.labels.root (flank G true a) ≠ o.labels.root (flank G false a) :=
    fun h => cut.flanks_disconnected ha ((o.labels.component _ _ (off true) (off false)).mp h)
  change side = decide _
  cases sideAt : side
  · have ne : o.labels.root (G.opposite a) ≠ p.component := by
      rw [sideAt] at same
      exact fun h => different (h.trans same.symm)
    simp [ne]
  · rw [sideAt] at same
    exact (decide_eq_true (show o.labels.root (G.opposite a) = p.component from same)).symm

/-- The physical side test uses the original face's opposite vertex.
The first dart is sent through its original face's successor, then
reversed to read the required endpoint. -/
def faceSideAt : Cmd :=
  .seq (.assign 668 (.read 221 (.reg 662)))
    (.seq (.assign 668 (reverseIndex 668))
      (.seq (readTailAt 36 37 668 669)
        (.assign 661 (.op .eq (.read 603 (.reg 669)) (.reg 640)))))

theorem ram_face_side {p : PieceLookup o w} (tri : G.Triangulated)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (cuts : ∀ i : Label ds, Cut G o.root i.val) {i : Label ds} (incident : IncidentRing p.cell i)
    {a : Plane.Dart e} (ha : a ∈ i.val) (ambient : Arrays s G)
    (parent : PieceParentFrame s u) (key : u.regs 640 = p.component.val) (dartAt : u.regs 662 = idx a) :
    ∃ t time, Exec w faceSideAt u t time ∧ time ≤ 35 ∧
      t.regs 661 = (pieceSide p.cell (cuts i)).toNat ∧ t.arrs = u.arrs ∧
      ∀ j : ℕ, j ≠ 661 → j ≠ 668 → j ≠ 669 → t.regs j = u.regs j := by
  have fit := p.fit
  have fitD (d : Plane.Dart e) := (Add.bound d).trans (show 2*e < 2^w by omega)
  let q := u.setReg 668 (idx (G.step a))
  let v := q.setReg 668 (idx (rev (G.step a)))
  let z := v.setReg 669 (G.opposite a).val
  have succ : Exec w (.assign 668 (.read 221 (.reg 662))) u q 3 :=
    .assign (eval_read (LookupEval.reg dartAt (fitD a))
      (by rw [parent.1 221 (by decide)]; exact (ambient a).2) (fitD _))
  have turn : Exec w (.assign 668 (reverseIndex 668)) q v 12 :=
    .assign (eval_reverse (by omega : 2*e+3 < 2^w) (show q.regs 668 = idx (G.step a) by simp [q]))
  have tail : Exec w (readTailAt 36 37 668 669) v z 8 := by
    have stored : (v.arrs (if (rev (G.step a)).2 then 37 else 36))[(rev (G.step a)).1.val]? =
        some (G.tail (rev (G.step a))).val := by
      have addr : (if (rev (G.step a)).2 then (37 : Arr) else 36) ∈ pieceParentArrays := by split <;> decide
      rw [show v.arrs = u.arrs from rfl,parent.1 _ addr]
      exact p.endpoints.2 _
    exact read_tail_at (by omega : n+1+2*e+3 < 2^w) (show v.regs 668 = idx (rev (G.step a)) by simp [v]) stored
  have lab := eval_read (LookupEval.reg (w:=w) (show z.regs 669 = (G.opposite a).val by simp [z])
    ((G.opposite a).isLt.trans (by omega)))
    (show (z.arrs 603)[(G.opposite a).val]? = some (o.labels.root (G.opposite a)).val by
      rw [show z.arrs = u.arrs from rfl,parent.1 603 (by decide)]
      exact o.labels.atLabel _) ((o.labels.root (G.opposite a)).isLt.trans (by omega))
  have keyZ := LookupEval.reg (w:=w) (show z.regs 640 = p.component.val by simpa [z,v,q] using key)
    (p.component.isLt.trans (by omega))
  have test := (eval_op (bop:=.eq) lab keyZ).trans (binop_eq (show 1 < 2^w by omega))
  have matchSide := p.piece_side tri free apart cuts incident ha
  have boolWord (b : Bool) : b.toNat = (if b then 1 else 0) := by cases b <;> rfl
  have store : Exec w (.assign 661 (.op .eq (.read 603 (.reg 669)) (.reg 640)))
      z (z.setReg 661 (pieceSide p.cell (cuts i)).toNat) 5 := by
    apply Exec.assign
    rw [matchSide,boolWord]
    simpa only [decide_eq_true_eq,Fin.val_inj] using test
  refine ⟨_,28,succ.seq (turn.seq (tail.seq store)),by decide,by simp,rfl,?_⟩
  intro j n661 n668 n669
  simp [q,v,z,n661,n668,n669]

end DFlat.Ram.Peel
