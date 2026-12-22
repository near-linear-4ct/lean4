import RamSeek

/-! Write the two restricted rotation-table entries determined by one
new dart, using the old rotation and the edge-index tables. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Plane.Rotation Plane.Restrict

private def dartEdge (a : Expr) : Expr := .op .div a (.const 2)
private def dartBit (a : Expr) : Expr := .op .mod a (.const 2)
private def codeDart (edge bit : Expr) : Expr := .op .add (.op .mul (.const 2) edge) bit

private def liftInput : Expr := codeDart (.read 230 (dartEdge (.reg 160))) (dartBit (.reg 160))
private def lowerResult : Expr :=
  codeDart (.op .sub (.read 226 (dartEdge (.reg 150))) (.const 1)) (dartBit (.reg 150))
private def reverseInput : Expr :=
  codeDart (dartEdge (.reg 160)) (.op .sub (.const 1) (dartBit (.reg 160)))

def seekStep : Cmd :=
  .seq (.assign 161 liftInput)
    (.seq (.assign 150 (.read 221 (.reg 161)))
      (.seq seekProgram
        (.seq (.assign 162 lowerResult)
          (.seq (.write 232 (.reg 160) (.reg 162)) (.write 231 reverseInput (.reg 162))))))

variable {w q : Nat} {s : State} {E F : Expr} {d : Plane.Dart q}

private theorem seek_edge (two : 2 < 2^w) (read : E.eval w s = some (idx d)) :
    (dartEdge E).eval w s = some d.1.val := by
  have fits : d.1.val < 2^w := by
    rw [← Add.half d]
    exact (Nat.div_le_self _ _).trans_lt (Expr.eval_lt read)
  rw [dartEdge, eval_op read (eval_const two)]
  simp [BinOp.eval, BinOp.raw, Add.half, fits]

private theorem seek_bit (two : 2 < 2^w) (read : E.eval w s = some (idx d)) :
    (dartBit E).eval w s = some d.2.toNat := by
  rw [dartBit, eval_op read (eval_const two)]
  simp [BinOp.eval, BinOp.raw, Add.tailBit,
    (Bool.toNat_le d.2).trans_lt (show 1 < 2^w by omega)]

private theorem seek_code (two : 2 < 2^w) {edge bit : Nat}
    (he : E.eval w s = some edge) (hb : F.eval w s = some bit) (fit : 2*edge+bit < 2^w) :
    (codeDart E F).eval w s = some (2*edge+bit) := by
  have times : (Expr.op .mul (.const 2) E).eval w s = some (2*edge) :=
    (eval_op (eval_const two) he).trans (checkWord_of_lt (by omega))
  exact (eval_op times hb).trans (binop_add fit)

private theorem seek_sub {x y : Nat} (hx : E.eval w s = some x) (hy : F.eval w s = some y) :
    (Expr.op .sub E F).eval w s = some (x-y) :=
  (eval_op hx hy).trans (checkWord_of_lt ((Nat.sub_le _ _).trans_lt (Expr.eval_lt hx)))

theorem ram_seek_step {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
    {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop} (r : G.Restriction H v keep)
    {a : Plane.Dart k} {steps : Nat} (word : 2*e+2*k+20 < 2^w)
    (arrays : Arrays s G) (mapped : SeekMap w keep s)
    (direct : ∀ i : Fin k, (s.arrs 226)[(r.edge i).val]? = some (i.val+1))
    (inverse : ∀ i : Fin k, (s.arrs 230)[i.val]? = some (r.edge i).val)
    (cursor : s.regs 160 = idx a) (spinLen : (s.arrs 231).length = 2*k)
    (stepLen : (s.arrs 232).length = 2*k)
    (walk : SeekCost G.around (fun d => keep d.1) (G.step (r.lift a)) (r.lift (H.step a)) steps) :
    ∃ t time, Exec w seekStep s t time ∧ time ≤ 100+10*steps ∧
      t.arrs = ((s.writeArr 232 (idx a) (idx (H.step a))).writeArr 231 (idx (Plane.rev a))
        (idx (H.step a))).arrs ∧
      ∀ j : Reg, j ≠ 150 → j ≠ 161 → j ≠ 162 → t.regs j = s.regs j := by
  let start := G.step (r.lift a)
  let stop := r.lift (H.step a)
  let lifted := s.setReg 161 (idx (r.lift a))
  let begun := lifted.setReg 150 (idx start)
  let found := begun.setReg 150 (idx stop)
  let lowered := found.setReg 162 (idx (H.step a))
  let saved := lowered.writeArr 232 (idx a) (idx (H.step a))
  let final := saved.writeArr 231 (idx (Plane.rev a)) (idx (H.step a))
  have two : 2 < 2^w := by omega
  have one : 1 < 2^w := by omega
  have oldFit (d : Plane.Dart e) : idx d < 2^w := (Add.bound d).trans (by omega)
  have newFit (d : Plane.Dart k) : idx d < 2^w := (Add.bound d).trans (by omega)
  have readCode {size : Nat} {d : Plane.Dart size} {j : Reg} {u : State}
      (atD : u.regs j = idx d) (fit : idx d < 2^w) : (Expr.reg j).eval w u = some (idx d) := by
    simp [atD, fit]
  have inputCode := readCode cursor (newFit a)
  have inputBit := seek_bit two inputCode
  have oldEdge := eval_read (seek_edge two inputCode) (inverse a.1) ((r.edge a.1).isLt.trans (by omega))
  have liftCode : liftInput.eval w s = some (idx (r.lift a)) :=
    seek_code two oldEdge inputBit (oldFit (r.lift a))
  have liftRun : Exec w (.assign 161 liftInput) s lifted 11 := .assign liftCode
  have faceEntry : (lifted.arrs 221)[idx (r.lift a)]? = some (idx start) := (arrays (r.lift a)).2
  have beginRun : Exec w (.assign 150 (.read 221 (.reg 161))) lifted begun 3 :=
    .assign (eval_read (readCode rfl (oldFit (r.lift a))) faceEntry (oldFit start))
  have oldArrays : Arrays begun G := arrays
  have oldMap : SeekMap w keep begun := mapped
  obtain ⟨ticks,follow,time⟩ := ram_seek (by omega) oldArrays oldMap rfl walk
  have foundCode : (Expr.reg 150).eval w found = some (idx stop) := readCode rfl (oldFit stop)
  have newEdge : (found.arrs 226)[stop.1.val]? = some ((H.step a).1.val+1) := direct (H.step a).1
  have mappedFit : (H.step a).1.val+1 < 2^w := by have := (H.step a).1.isLt; omega
  have mappedRead := eval_read (seek_edge two foundCode) newEdge mappedFit
  have unmapped : (Expr.op .sub (.read 226 (dartEdge (.reg 150))) (.const 1)).eval w found =
      some (H.step a).1.val := by
    simpa using seek_sub mappedRead (eval_const (s := found) one)
  have foundBit := seek_bit two foundCode
  have lowerCode : lowerResult.eval w found = some (idx (H.step a)) :=
    seek_code two unmapped foundBit (newFit (H.step a))
  have lowerRun : Exec w (.assign 162 lowerResult) found lowered 13 := .assign lowerCode
  have savedAt : saved.regs 160 = idx a := by simpa [saved, lowered, found, begun, lifted] using cursor
  have lowerAt : lowered.regs 160 = idx a := savedAt
  have stepRoom : idx a < (lowered.arrs 232).length := by
    change idx a < (s.arrs 232).length
    rw [stepLen]
    exact Add.bound a
  have stepRun : Exec w (.write 232 (.reg 160) (.reg 162)) lowered saved 3 :=
    .write (readCode lowerAt (newFit a)) (readCode rfl (newFit (H.step a))) stepRoom
  have flip : 1-a.2.toNat = (Plane.rev a).2.toNat := by
    cases bit : a.2 <;> simp [Plane.rev, bit]
  have savedCode := readCode savedAt (newFit a)
  have savedEdge := seek_edge two savedCode
  have revBit := seek_sub (eval_const (s := saved) one) (seek_bit two savedCode)
  rw [flip] at revBit
  have revCode : reverseInput.eval w saved = some (idx (Plane.rev a)) :=
    seek_code two savedEdge revBit (newFit (Plane.rev a))
  have spinRoom : idx (Plane.rev a) < (saved.arrs 231).length := by
    change idx (Plane.rev a) < ((lowered.writeArr 232 (idx a) (idx (H.step a))).arrs 231).length
    rw [State.writeArr_arrs_ne _ _ _ (by decide : 231 ≠ 232)]
    change idx (Plane.rev a) < (s.arrs 231).length
    rw [spinLen]
    exact Add.bound (Plane.rev a)
  have spinRun : Exec w (.write 231 reverseInput (.reg 162)) saved final 13 :=
    .write revCode (readCode rfl (newFit (H.step a))) spinRoom
  have run : Exec w seekStep s final (11+(3+(ticks+(13+(3+13))))) :=
    liftRun.seq (beginRun.seq (follow.seq (lowerRun.seq (stepRun.seq spinRun))))
  refine ⟨final,_,run,by omega,rfl,?_⟩
  intro j h150 h161 h162
  simp [final, saved, lowered, found, begun, lifted, h150, h161, h162]

end DFlat.Ram.Physical
