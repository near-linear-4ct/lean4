import RamPieceDartQuery

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation Plane.Restrict Physical

private def probeEdge : Cmd :=
  .seq (.assign 641 (dartHalf 656)) (lookupOptional .edge)

private def advanceDart : Cmd := .assign 656 (.read 220 (.reg 656))

def pieceNext : Cmd :=
  .seq (.assign 656 (.read 221 (.reg 655)))
    (.seq (seekPiece probeEdge advanceDart) (.assign 660 (dartJoin 642 656)))

variable {n e f w m k l : ℕ} {G : Rotation n e f} {H : Rotation m k l}
    {ds : List (List (Plane.Dart e))} {s u : State} {o : Ordered G ds s}
    {vertex : Fin (m+1) → Fin (n+1)} {r : G.Restriction H vertex (G.inducedEdges vertex)}

private structure SeekAt (u : State) (a : Plane.Dart e) (v : State) : Prop where
  frame : DartQueryFrame u v
  cursor : v.regs 656 = idx a
  sentinel : v.regs 653 = u.regs 653
  tail : v.regs 654 = u.regs 654

theorem ram_piece_next {p : PieceLookup o w} (names : PieceNames p r) (ambient : Arrays s G)
    (nodup : (pieceEdges o p.cell p.representative).Nodup) {a : Plane.Dart k} {steps : ℕ}
    (cost : SeekCost G.around (fun b => G.inducedEdges vertex b.1)
      (G.step (r.lift a)) (r.lift (H.step a)) steps)
    (parent : PieceParentFrame s u) (key : u.regs 640 = p.component.val)
    (liftAt : u.regs 655 = idx (r.lift a)) (absent : u.regs 653 = k) :
    ∃ t time, Exec w pieceNext u t time ∧ time ≤ 230+220*steps ∧
      t.arrs = u.arrs ∧ t.regs 660 = idx (H.step a) ∧
      t.regs 654 = u.regs 654 ∧ t.regs 653 = k ∧
      ∀ j : ℕ, (j < 641 ∨ (649 < j ∧ j < 654) ∨ 656 < j) → j ≠ 660 → t.regs j = u.regs j := by
  have fit := p.fit
  have small := (piece_sizes r).2
  have fitD (b : Plane.Dart e) : idx b < 2^w := (Add.bound b).trans (by omega)
  have fitK : k < 2^w := by omega
  have old : ∀ {b : Plane.Dart e} {v : State}, SeekAt u b v → ∀ j ∈ pieceParentArrays, v.arrs j = s.arrs j :=
    fun rep j hj => (congrFun rep.frame.1 j).trans (parent.1 j hj)
  have probes (b : Plane.Dart e) (v : State) (atB : SeekAt u b v) :
      ∃ t time, Exec w probeEdge v t time ∧ time ≤ 214 ∧ SeekAt u b t ∧
        t.regs 642 = edgeCode r b.1 := by
    let q := v.setReg 641 b.1.val
    have set : Exec w (.assign 641 (dartHalf 656)) v q 4 :=
      .assign (eval_dart_half (by omega : 2*e+3 < 2^w) atB.cursor)
    let view := (p.view .edge).rebase q
      (PieceParentFrame.lookup ⟨old (v:=v) atB,fun j h => (atB.frame.2 j (.inl
        ((piece_register_bound j h).trans (by decide : 640 < 641)))).trans (parent.2 j h)⟩ .edge)
      ((atB.frame.2 37 (by decide)).trans (parent.2 37 (by decide)))
    obtain ⟨pos,result,atPos,pFit,loc,value⟩ := names.edge_query b.1
    have root : q.regs 640 = p.component.val := by simpa [q] using (atB.frame.2 640 (by decide)).trans key
    have read : (q.arrs 634)[b.1.val]? = some pos := by rw [State.setReg_arrs,old atB 634 (by decide)]; exact atPos
    have miss : q.regs 653 = k := by simpa [q] using atB.sentinel.trans absent
    have word : b.1.val < 2^w := b.1.isLt.trans (by omega)
    obtain ⟨t,tm,probe,limit,out,arrs,regs⟩ := lookup_optional view result root rfl
      word read pFit (by rw [show view.s.regs 653 = k from miss]; exact fitK)
      loc (PieceNames.edge_suffix_nodup (p:=p) nodup)
    refine ⟨t,4+tm,set.seq probe,by omega,⟨?_,?_,?_,?_⟩,?_⟩
    · exact atB.frame.trans ((DartQueryFrame.setReg (r:=641) (by decide)).trans
        (DartQueryFrame.lookup arrs regs))
    · have h : t.regs 656 = q.regs 656 := regs 656 (by decide)
      simpa [q] using h.trans (show q.regs 656 = idx b from atB.cursor)
    · have h : t.regs 653 = q.regs 653 := regs 653 (by decide)
      simpa [q] using h.trans (show q.regs 653 = u.regs 653 from atB.sentinel)
    · have h : t.regs 654 = q.regs 654 := regs 654 (by decide)
      simpa [q] using h.trans (show q.regs 654 = u.regs 654 from atB.tail)
    · exact out.trans (by rw [show view.s.regs 653 = k from miss]; exact value)
  have moves (b : Plane.Dart e) (v : State) (atB : SeekAt u b v) :
      ∃ t time, Exec w advanceDart v t time ∧ time ≤ 3 ∧ SeekAt u (G.around b) t := by
    have fetch : (Expr.read 220 (.reg 656)).eval w v = some (idx (G.around b)) :=
      eval_read (LookupEval.reg atB.cursor (fitD b))
        (by rw [old atB 220 (by decide)]; exact (ambient b).1) (fitD _)
    refine ⟨v.setReg 656 _,3,.assign fetch,le_rfl,⟨?_,by simp,?_,?_⟩⟩
    · exact atB.frame.trans (DartQueryFrame.setReg (r:=656) (by decide))
    · simpa using atB.sentinel
    · simpa using atB.tail
  let q := u.setReg 656 (idx (G.step (r.lift a)))
  have boot : Exec w (.assign 656 (.read 221 (.reg 655))) u q 3 :=
    .assign (eval_read (LookupEval.reg liftAt (fitD _))
      (by rw [parent.1 221 (by decide)]; exact (ambient (r.lift a)).2) (fitD _))
  have initial : SeekAt u (G.step (r.lift a)) q :=
    ⟨DartQueryFrame.setReg (r:=656) (by decide),by simp [q],by simp [q],by simp [q]⟩
  obtain ⟨v,time,run,timing,rep,found⟩ := ram_seek_piece probeEdge advanceDart (SeekAt u)
    (fun b => edgeCode r b.1) k (by omega) (fun b => (edgeCode_bound r b.1).trans_lt fitK) fitK
    (fun _ _ h => h.sentinel.trans absent) (fun b => edgeCode_live r b.1) probes moves cost
    initial
  have edgeAt : v.regs 642 = (H.step a).1.val := found.trans (edgeCode_lift r _)
  have encode : (dartJoin 642 656).eval w v = some (idx (H.step a)) :=
    eval_dart_join (by omega) (by omega) edgeAt rep.cursor rfl
  let t := v.setReg 660 (idx (H.step a))
  refine ⟨t,3+(time+8),boot.seq (run.seq (.assign encode)),by omega,rep.frame.1,
    by simp [t],by simpa [t] using rep.tail,by simpa [t] using rep.sentinel.trans absent,?_⟩
  intro j hj ne
  simpa [t,ne] using rep.frame.2 j hj

end DFlat.Ram.Peel
