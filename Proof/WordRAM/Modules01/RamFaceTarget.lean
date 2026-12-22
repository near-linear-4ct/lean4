import RamBoardPositions

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
  Plane.Rotation.Laminar Plane.Restrict Physical

variable {n e f w m k l : ℕ} {G : Rotation n e f} {H : Rotation m k l}
    {ds : List (List (Plane.Dart e))} {s u : State} {o : Ordered G ds s}
    {v : Fin (m+1) → Fin (n+1)} {p : PieceLookup o w}
    {r : G.Restriction H v (G.inducedEdges v)}

/-- Find the local dart that starts at a given original vertex. The
vertex can be stored directly or as a nonzero optional label. -/
def findNamedFaceVertex (src : Reg) (offset : ℕ) : Cmd :=
  .seq (.assign 641 (.op .sub (.reg src) (.const offset)))
    (.seq (lookupInverse .vertex) (.seq (.assign 671 (.reg 642)) findFaceVertex))

theorem ram_find_named_face_vertex (names : PieceNames p r)
    (nodup : (pieceVertices o p.cell p.representative).Nodup)
    (parent : PieceParentFrame s u) (packed : PiecePacked u H) {src : Reg} {offset : ℕ}
    {a b : Plane.Dart k} {steps : ℕ} (seek : SeekCost H.step (fun d => H.tail d = H.tail b) a b steps)
    (small : steps ≤ 5) (key : u.regs 640 = p.component.val) (cursor : u.regs 662 = idx a)
    (target : u.regs src = (v (H.tail b)).val + offset) (offFit : offset ≤ 1) :
    ∃ t time, Exec w (findNamedFaceVertex src offset) u t time ∧ time ≤ 380 ∧
      t.regs 662 = idx b ∧ t.regs 672 = steps-1 ∧ t.arrs = u.arrs ∧
      ∀ j : ℕ, j < 641 ∨ (649 < j ∧ j ≠ 653 ∧ j ≠ 662 ∧ j ≠ 670 ∧ j ≠ 671 ∧ j ≠ 672) →
        t.regs j = u.regs j := by
  have fit := p.fit
  have sizes := piece_sizes r
  let q := u.setReg 641 (v (H.tail b)).val
  have read := LookupEval.reg (w:=w) target ((Nat.add_lt_add_right (v (H.tail b)).isLt offset).trans (by omega))
  have val := LookupEval.sub read (eval_const (show offset < 2^w by omega))
  have boot : Exec w (.assign 641 (.op .sub (.reg src) (.const offset))) u q 4 :=
    .assign (by simpa only [Nat.add_sub_cancel] using val)
  have frame : PieceParentFrame s q := ⟨parent.1,fun j h => by
    have ne : j ≠ 641 := ((piece_register_bound j h).trans (by decide : 640 < 641)).ne
    exact (State.setReg_regs_ne _ _ ne).trans (parent.2 j h)⟩
  obtain ⟨z,queryCost,number,tmQuery,loc,arrs,regs⟩ :=
    ram_number_vertex names (H.tail b) nodup frame (show q.regs 640 = p.component.val from key) (by simp [q])
  let v := z.setReg 671 (H.tail b).val
  have set : Exec w (.assign 671 (.reg 642)) z v 2 :=
    .assign (LookupEval.reg loc ((H.tail b).isLt.trans (by omega)))
  have arrays : v.arrs = u.arrs := arrs
  have readPacked : PiecePacked v H := by
    have ord : v.regs 650 = m+1 := (regs 650 (by decide)).trans packed.order
    have edges : v.regs 651 = k := (regs 651 (by decide)).trans packed.edges
    exact ⟨ord,edges,fun a => by rw [arrays]; exact packed.tail a,
      fun a => by rw [arrays]; exact packed.around a,fun a => by rw [arrays]; exact packed.step a⟩
  obtain ⟨t,time,run,tm,atB,stepsAt,endArr,endRegs⟩ :=
    ram_find_face_vertex (w:=w) readPacked seek small (by omega) ((regs 662 (by decide)).trans cursor) (by simp [v])
  refine ⟨t,4+(queryCost+(2+time)),boot.seq (number.seq (set.seq run)),by omega,atB,stepsAt,endArr.trans arrays,?_⟩
  intro j out
  have ne (z : ℕ) (notLow : 641 ≤ z) (notHigh : z ≤ 649) : j ≠ z := by omega
  have neq (z : ℕ) (lo : 641 ≤ z) (pass : (649 < j ∧ j ≠ 653 ∧ j ≠ 662 ∧ j ≠ 670 ∧ j ≠ 671 ∧ j ≠ 672) → j ≠ z) :
      j ≠ z :=
    out.elim (fun h => (h.trans_le lo).ne) pass
  have n671 := neq 671 (by decide) (fun h => h.2.2.2.2.1)
  have old := endRegs j (ne 642 (by decide) (by decide)) (neq 653 (by decide) (fun h => h.2.1))
    (neq 662 (by decide) (fun h => h.2.2.1)) (neq 670 (by decide) (fun h => h.2.2.2.1))
    (neq 672 (by decide) (fun h => h.2.2.2.2.2))
  have mid : z.regs j = q.regs j := regs j (by omega)
  exact old.trans ((State.setReg_regs_ne _ _ n671).trans (mid.trans
    (State.setReg_regs_ne _ _ (ne 641 (by decide) (by decide)))))

end DFlat.Ram.Peel
