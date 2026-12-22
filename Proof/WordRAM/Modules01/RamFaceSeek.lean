import RamFaceSide

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
  Plane.Rotation.Laminar Plane.Restrict Physical

private def probeFace : Cmd :=
  .seq (readTailAt 636 637 662 670) (.assign 642 (.op .eq (.reg 670) (.reg 671)))

private def turnFace : Cmd :=
  .seq (.assign 662 (.read 639 (.reg 662)))
    (.assign 672 (.op .mod (.op .add (.reg 672) (.const 1)) (.const 6)))

def findFaceVertex : Cmd :=
  .seq (.assign 653 (.const 0)) (.seq (.assign 672 (.const 0)) (seekPiece probeFace turnFace))

variable {w m k l : ℕ} {H : Rotation m k l} {s : State}

private def nextPosition (x : Fin 6) : Fin 6 := ⟨(x.val+1)%6,Nat.mod_lt _ (by decide)⟩

private def faceNext (H : Rotation m k l) (x : Fin 6 × Plane.Dart k) : Fin 6 × Plane.Dart k :=
  (nextPosition x.1,H.step x.2)

private theorem face_cost {want : Fin (m+1)} {a b : Plane.Dart k} {steps : ℕ}
    (h : SeekCost H.step (fun d => H.tail d = want) a b steps) (offset : Fin 6) :
    ∃ j : Fin 6, j.val = (offset.val+steps-1)%6 ∧
      SeekCost (faceNext H) (fun x => H.tail x.2 = want) (offset,a) (j,b) steps := by
  induction h generalizing offset with
  | @found a eq =>
    exact ⟨offset,by simp [Nat.mod_eq_of_lt offset.isLt],.found eq⟩
  | @pass a b steps miss _ ih =>
    obtain ⟨j,eq,cost⟩ := ih (nextPosition offset)
    refine ⟨j,?_,.pass miss cost⟩
    have positive : 0 < steps := by cases cost <;> omega
    rw [eq]
    have h₁ : ((nextPosition offset).val + steps - 1) =
        ((offset.val+1)%6 + (steps-1)) := by simp [nextPosition]; omega
    rw [h₁,Nat.mod_add_mod]
    congr 1
    omega

private structure VertexSeekAt (a : Fin 6 × Plane.Dart k) (want : Fin (m+1)) (s u : State) : Prop where
  cursor : u.regs 662 = idx a.2
  position : u.regs 672 = a.1.val
  target : u.regs 671 = want.val
  sentinel : u.regs 653 = 0
  arrays : u.arrs = s.arrs

theorem ram_find_face_vertex (packed : PiecePacked s H) {a b : Plane.Dart k} {want : Fin (m+1)}
    {steps : ℕ} (cost : SeekCost H.step (fun d => H.tail d = want) a b steps)
    (small : steps ≤ 5) (width : m+1+2*k+20 < 2^w)
    (cursor : s.regs 662 = idx a) (target : s.regs 671 = want.val) :
    ∃ t time, Exec w findFaceVertex s t time ∧ time ≤ 160 ∧ t.regs 662 = idx b ∧
      t.regs 672 = steps-1 ∧ t.arrs = s.arrs ∧
      ∀ j : ℕ, j ≠ 642 → j ≠ 653 → j ≠ 662 → j ≠ 670 → j ≠ 672 → t.regs j = s.regs j := by
  let code (d : Fin 6 × Plane.Dart k) := if H.tail d.2 = want then 1 else 0
  have correct (d : Fin 6 × Plane.Dart k) : code d ≠ 0 ↔ H.tail d.2 = want := by
    by_cases h : H.tail d.2 = want <;> simp [code,h]
  have probe (d : Fin 6 × Plane.Dart k) (u : State) (h : VertexSeekAt d want s u) :
      ∃ t time, Exec w probeFace u t time ∧ time ≤ 12 ∧ VertexSeekAt d want s t ∧ t.regs 642 = code d := by
    let v := u.setReg 670 (H.tail d.2).val
    have run := read_tail_at (w:=w) (src:=662) (dst:=670) (low:=636) (high:=637)
      (by omega) h.cursor (show (u.arrs (if d.2.2 then 637 else 636))[d.2.1.val]? = some (H.tail d.2).val by
        rw [h.arrays]; exact packed.tail d.2)
    have curWord := LookupEval.reg (w:=w) (show v.regs 670 = (H.tail d.2).val by simp [v])
      ((H.tail d.2).isLt.trans (by omega))
    have targetWord := LookupEval.reg (w:=w) (show v.regs 671 = want.val from h.target)
      (want.isLt.trans (by omega))
    have eval := (eval_op (bop:=.eq) curWord targetWord).trans (binop_eq (show 1 < 2^w by omega))
    have out : (Expr.op .eq (.reg 670) (.reg 671)).eval w v = some (code d) := by
      simpa only [code,Fin.val_inj] using eval
    let t := v.setReg 642 (code d)
    exact ⟨t,12,run.seq (.assign out),le_rfl,⟨h.cursor,h.position,h.target,h.sentinel,h.arrays⟩,by simp [t]⟩
  have move (d : Fin 6 × Plane.Dart k) (u : State) (h : VertexSeekAt d want s u) :
      ∃ t time, Exec w turnFace u t time ∧ time ≤ 9 ∧ VertexSeekAt (faceNext H d) want s t := by
    let v := u.setReg 662 (idx (H.step d.2))
    let t := v.setReg 672 (nextPosition d.1).val
    have fetch : Exec w (.assign 662 (.read 639 (.reg 662))) u v 3 :=
      .assign (eval_read (LookupEval.reg h.cursor ((Add.bound _).trans (by omega)))
        (by rw [h.arrays]; exact packed.step d.2) ((Add.bound _).trans (by omega)))
    have bound : d.1.val < 6 := d.1.isLt
    have plus := LookupEval.add (LookupEval.reg (w:=w) (show v.regs 672 = d.1.val from h.position) (by omega))
      (eval_const (show 1 < 2^w by omega)) (show d.1.val+1 < 2^w by omega)
    have advance : (Expr.op .mod (.op .add (.reg 672) (.const 1)) (.const 6)).eval w v =
        some (nextPosition d.1).val := by
      rw [eval_op plus (eval_const (show 6 < 2^w by omega))]
      simp [BinOp.eval,BinOp.raw,nextPosition,show (d.1.val+1)%6 < 2^w from (nextPosition d.1).isLt.trans (by omega)]
    exact ⟨t,9,fetch.seq (.assign advance),le_rfl,⟨by simp [t,v,faceNext],by simp [t,faceNext],
      h.target,h.sentinel,h.arrays⟩⟩
  let q := (s.setReg 653 0).setReg 672 0
  have init : VertexSeekAt ((0 : Fin 6),a) want s q :=
    ⟨cursor,by simp [q],target,by simp [q],rfl⟩
  obtain ⟨j,jAt,read⟩ := face_cost cost (0 : Fin 6)
  have bound : j.val = steps-1 := by
    change j.val = (0+steps-1)%6 at jAt
    rw [jAt,Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t,time,loop,tm,rep,_⟩ := ram_seek_piece probeFace turnFace (fun d => VertexSeekAt d want s)
    code 0 (by omega) (fun d => by unfold code; split <;> omega) (by omega)
    (fun _ _ h => h.sentinel) correct probe move read init
  have zeros (u : State) (dst : Reg) : Exec w (.assign dst (.const 0)) u (u.setReg dst 0) 2 :=
    exec_setc (show 0 < 2^w by omega)
  have run : Exec w findFaceVertex s t (2+(2+time)) :=
    (zeros s 653).seq ((zeros (s.setReg 653 0) 672).seq loop)
  refine ⟨t,_,run,by omega,rep.cursor,rep.position.trans bound,rep.arrays,?_⟩
  intro r n642 n653 n662 n670 n672
  apply run.regs_eq_of_not_mem_writtenRegs
  simp [findFaceVertex,seekPiece,probeFace,turnFace,readTailAt,n642,n653,n662,n670,n672]

end DFlat.Ram.Peel
