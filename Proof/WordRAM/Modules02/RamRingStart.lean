import RamBoardPositions

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation Plane.Rotation.Laminar
  Physical

variable {n e f w m k l : ℕ} {G : Rotation n e f} {H : Rotation m k l}
    {ds : List (List (Plane.Dart e))} {s u : State} {o : Ordered G ds s}
    {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop} {r : G.Restriction H v keep}
    {p : PieceLookup o w} {cuts : ∀ i : Label ds, Cut G o.root i.val}

private def firstIndex : Expr := .op .mul (.const 5) (.reg 663)

private def flipFaceDart : Cmd :=
  .ite (.reg 661) (.assign 662 (reverseIndex 662)) .skip

def ringStart : Cmd :=
  .seq (.assign 662 (.read 601 firstIndex)) (.seq faceSideAt flipFaceDart)

private theorem flip_dart {a : Plane.Dart e} {b : Bool} (fit : 2*e+3 < 2^w)
    (side : u.regs 661 = b.toNat) (cursor : u.regs 662 = idx a) :
    ∃ t time, Exec w flipFaceDart u t time ∧ time ≤ 13 ∧
      t.regs 662 = idx (if b then rev a else a) ∧ t.arrs = u.arrs ∧
      ∀ j : ℕ, j ≠ 662 → t.regs j = u.regs j := by
  cases b
  · have test : (Expr.reg 661).eval w u = some 0 := LookupEval.reg side (by omega)
    exact ⟨u,2,Exec.ite_false test (Exec.skip u),by decide,cursor,rfl,fun _ _ => rfl⟩
  · have test : (Expr.reg 661).eval w u = some 1 := LookupEval.reg side (by omega)
    exact ⟨u.setReg 662 (idx (rev a)),13,Exec.ite_true test (by decide)
      (.assign (eval_reverse fit cursor)),le_rfl,by simp,rfl,fun _ h => State.setReg_regs_ne _ _ h⟩

theorem ram_ring_start (tri : G.Triangulated) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (ambient : Arrays s G) (i : Fin ds.length) (incident : IncidentRing p.cell (ringAt ds i))
    {j : Fin (l+1)} (face : BoundaryFace r (ringAt ds i).val (pieceSide p.cell (cuts (ringAt ds i))) j)
    (parent : PieceParentFrame s u) (key : u.regs 640 = p.component.val) (ring : u.regs 663 = i.val) :
    ∃ (a : Plane.Dart k) (t : State) (time : ℕ), Exec w ringStart u t time ∧ time ≤ 55 ∧
      t.regs 662 = idx (r.lift a) ∧ H.face a = j ∧ t.arrs = u.arrs ∧
      ∀ j : ℕ, j ≠ 661 → j ≠ 662 → j ≠ 668 → j ≠ 669 → t.regs j = u.regs j := by
  let a := TreeEdges.firstDart ds (TreeEdges.firstPositive p.obstructing) i
  have ha : a ∈ (ringAt ds i).val := List.get_mem _ _
  let b := pieceSide p.cell (cuts (ringAt ds i))
  let d := if b then rev a else a
  have outside : outer (ringAt ds i).val b d := by
    cases side : b
    · simpa [outer,d,side] using ha
    · simpa [outer,d,side] using ha
  obtain ⟨xs,_,known,lifted⟩ := face
  have mem : d ∈ xs.map r.lift := known.symm ▸ mem_orientedRing.mpr outside
  obtain ⟨z,hz,equal⟩ := List.mem_map.mp mem
  let q := u.setReg 662 (idx a)
  have fit := p.fit
  have word := LookupEval.reg ring (i.isLt.trans (show ds.length < 2^w by omega))
  have addr : firstIndex.eval w u = some (5*i.val) :=
    LookupEval.mul (eval_const (by omega)) word (by have := i.isLt; omega)
  have read : (u.arrs 601)[5*i.val]? = some (idx a) := by
    rw [parent.1 601 (by decide)]
    simpa only [Nat.add_zero,a,TreeEdges.firstDart] using
      o.rings.darts i ⟨0,TreeEdges.firstPositive p.obstructing i⟩
  have boot : Exec w (.assign 662 (.read 601 firstIndex)) u q 5 :=
    .assign (eval_read addr read ((Add.bound a).trans (by omega)))
  have frameQ : PieceParentFrame s q := ⟨parent.1,fun j out => by
    have ne : j ≠ 662 := ((piece_register_bound j out).trans (by decide : 640 < 662)).ne
    exact (State.setReg_regs_ne _ _ ne).trans (parent.2 j out)⟩
  obtain ⟨v,time,run,tm,side,arrs,regs⟩ := ram_face_side (p:=p) tri free apart cuts incident ha ambient frameQ
    (show q.regs 640 = p.component.val from key) (by simp [q])
  have cursorV : v.regs 662 = idx a := by simpa [q] using regs 662 (by decide) (by decide) (by decide)
  obtain ⟨t,k,flip,kb,oriented,same,other⟩ := flip_dart (by omega : 2*e+3 < 2^w) side cursorV
  refine ⟨z,t,5+(time+k),boot.seq (run.seq flip),by omega,?_,(lifted z).mpr hz,same.trans arrs,?_⟩
  · exact oriented.trans (congrArg idx equal.symm)
  · intro j n661 n662 n668 n669
    exact (other j n662).trans ((regs j n661 n668 n669).trans (State.setReg_regs_ne _ _ n662))

end DFlat.Ram.Peel
