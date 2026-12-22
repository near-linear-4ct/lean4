import RamPieceDartQuery

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation Physical

variable {n e f w m k l : ℕ} {G : Rotation n e f} {H : Rotation m k l}
    {ds : List (List (Plane.Dart e))} {s u : State} {o : Ordered G ds s}
    {vertex : Fin (m+1) → Fin (n+1)} {r : G.Restriction H vertex (G.inducedEdges vertex)}
    {p : PieceLookup o w}

theorem ram_number_vertex (names : PieceNames p r) (j : Fin (m+1))
    (nd : (pieceVertices o p.cell p.representative).Nodup) (frame : PieceParentFrame s u)
    (key : u.regs 640 = p.component.val) (query : u.regs 641 = (vertex j).val) :
    ∃ t time, Exec w (lookupInverse .vertex) u t time ∧ time ≤ 210 ∧
      t.regs 642 = j.val ∧ t.arrs = u.arrs ∧ ∀ j : ℕ, j < 642 ∨ 649 < j → t.regs j = u.regs j := by
  let view := (p.view .vertex).rebase u (frame.lookup .vertex) (frame.2 37 (by decide))
  obtain ⟨pos,read,fit,loc⟩ := names.vertex_query j
  have wide := p.fit
  have word : (vertex j).val < 2^w := (vertex j).isLt.trans (by omega)
  have readU : (u.arrs 623)[(vertex j).val]? = some pos := by rw [frame.1 623 (by decide)]; exact read
  exact lookup_inverse view key query word readU fit loc (PieceNames.vertex_suffix_nodup (p:=p) nd)

theorem ram_number_edge (names : PieceNames p r) (j : Fin k)
    (nd : (pieceEdges o p.cell p.representative).Nodup) (frame : PieceParentFrame s u)
    (key : u.regs 640 = p.component.val) (query : u.regs 641 = (r.edge j).val) :
    ∃ t time, Exec w (lookupInverse .edge) u t time ∧ time ≤ 210 ∧
      t.regs 642 = j.val ∧ t.arrs = u.arrs ∧ ∀ j : ℕ, j < 642 ∨ 649 < j → t.regs j = u.regs j := by
  let view := (p.view .edge).rebase u (frame.lookup .edge) (frame.2 37 (by decide))
  obtain ⟨pos,result,read,fit,loc,hit⟩ := names.edge_query (r.edge j)
  have wide := p.fit
  have word : (r.edge j).val < 2^w := (r.edge j).isLt.trans (by omega)
  have readU : (u.arrs 634)[(r.edge j).val]? = some pos := by rw [frame.1 634 (by decide)]; exact read
  have live : result = some j.val := by
    rw [edgeCode_lift] at hit
    cases h : result with
    | none => simp [h] at hit; exact False.elim (j.isLt.ne hit.symm)
    | some a => simpa [h] using hit
  rw [live] at loc
  exact lookup_inverse view key query word readU fit loc (PieceNames.edge_suffix_nodup (p:=p) nd)

/-- Convert an original oriented ring dart in register 662 to its local
dart number. Both states use the same dart orientation. -/
def numberDart : Cmd :=
  .seq (.assign 641 (dartHalf 662)) (.seq (lookupInverse .edge) (.assign 662 (dartJoin 642 662)))

theorem ram_number_dart (names : PieceNames p r) (a : Plane.Dart k)
    (nd : (pieceEdges o p.cell p.representative).Nodup) (parent : PieceParentFrame s u)
    (key : u.regs 640 = p.component.val) (dartAt : u.regs 662 = idx (r.lift a)) :
    ∃ t time, Exec w numberDart u t time ∧ time ≤ 225 ∧ t.regs 662 = idx a ∧
      t.arrs = u.arrs ∧ ∀ j : ℕ, j ≠ 662 → (j < 641 ∨ 649 < j) → t.regs j = u.regs j := by
  let v := u.setReg 641 (r.edge a.1).val
  have wide := p.fit
  have size := (piece_sizes r).2
  have keyV : v.regs 640 = p.component.val := key
  have set : Exec w (.assign 641 (dartHalf 662)) u v 4 :=
    .assign (eval_dart_half (by omega : 2*e+3 < 2^w) dartAt)
  have frame : PieceParentFrame s v := ⟨parent.1,fun j h => by
    have ne : j ≠ 641 := ((piece_register_bound j h).trans (by decide : 640 < 641)).ne
    exact (State.setReg_regs_ne _ _ ne).trans (parent.2 j h)⟩
  obtain ⟨q,time,run,tm,num,arrs,regs⟩ := ram_number_edge names a.1 nd frame keyV (by simp [v])
  have word : (dartJoin 642 662).eval w q = some (idx a) :=
    eval_dart_join (by omega) (by omega) num ((regs 662 (by decide)).trans dartAt) rfl
  let t := q.setReg 662 (idx a)
  refine ⟨t,4+(time+8),set.seq (run.seq (.assign word)),by omega,by simp [t],arrs,?_⟩
  intro j ne out
  have ne' : j ≠ 641 := by omega
  have rl : q.regs j = v.regs j := regs j (by omega)
  simpa [t,v,ne,ne'] using rl

end DFlat.Ram.Peel
