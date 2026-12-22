import RamBulkMask
import RamSeekAll
import RamReserve

/-! Write the two restricted rotation-table entries determined by one
new dart, using the old rotation and the edge-index tables. -/

namespace DFlat.Ram.Physical.BulkRam
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Plane.Rotation Rotation.Bulk

private def dartEdge (a : Expr) : Expr := .op .div a (.const 2)
private def dartBit (a : Expr) : Expr := .op .mod a (.const 2)
private def codeDart (edge bit : Expr) : Expr := .op .add (.op .mul (.const 2) edge) bit

private def liftInput : Expr := codeDart (.read 230 (dartEdge (.reg 662))) (dartBit (.reg 662))
private def lowerResult : Expr :=
  codeDart (.op .sub (.read 226 (dartEdge (.reg 663))) (.const 1)) (dartBit (.reg 663))
private def reverseInput : Expr :=
  codeDart (dartEdge (.reg 662)) (.op .sub (.const 1) (dartBit (.reg 662)))

private def jump : Cmd :=
  .ite (.read 640 (dartEdge (.reg 663))) (.assign 663 (.read 221 (.reg 663))) .skip

private def turnStep : Cmd :=
  .seq (.assign 665 liftInput)
    (.seq (.assign 663 (.read 221 (.reg 665)))
      (.seq jump
        (.seq (.assign 664 lowerResult)
          (.seq (.write 232 (.reg 662) (.reg 664)) (.write 231 reverseInput (.reg 664))))))

variable {w q : Nat} {s : State} {E F : Expr} {d : Plane.Dart q}

private theorem evalEdge (two : 2 < 2^w) (read : E.eval w s = some (idx d)) :
    (dartEdge E).eval w s = some d.1.val := by
  have fits : d.1.val < 2^w := by
    rw [← Add.half d]
    exact (Nat.div_le_self _ _).trans_lt (Expr.eval_lt read)
  rw [dartEdge, eval_op read (eval_const two)]
  simp [BinOp.eval, BinOp.raw, Add.half, fits]

private theorem evalBit (two : 2 < 2^w) (read : E.eval w s = some (idx d)) :
    (dartBit E).eval w s = some d.2.toNat := by
  rw [dartBit, eval_op read (eval_const two)]
  simp [BinOp.eval, BinOp.raw, Add.tailBit,
    (Bool.toNat_le d.2).trans_lt (show 1 < 2^w by omega)]

private theorem evalCode (two : 2 < 2^w) {edge bit : Nat}
    (he : E.eval w s = some edge) (hb : F.eval w s = some bit) (fit : 2*edge+bit < 2^w) :
    (codeDart E F).eval w s = some (2*edge+bit) := by
  have times : (Expr.op .mul (.const 2) E).eval w s = some (2*edge) :=
    (eval_op (eval_const two) he).trans (checkWord_of_lt (by omega))
  exact (eval_op times hb).trans (binop_add fit)

private theorem evalSub {x y : Nat} (hx : E.eval w s = some x) (hy : F.eval w s = some y) :
    (Expr.op .sub E F).eval w s = some (x-y) :=
  (eval_op hx hy).trans (checkWord_of_lt ((Nat.sub_le _ _).trans_lt (Expr.eval_lt hx)))

private theorem ram_turn_step {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
    {kill : Fin e → Bool} (W : Cut.Index (kept kill) k)
    (steps : ∀ d, Cut.arc W (H.step d) = skip G kill (G.step (Cut.arc W d)))
    {a : Plane.Dart k} (word : 2*e+2*k+20 < 2^w)
    (arrays : Arrays s G) (mask : ∀ i : Fin e, (s.arrs 640)[i.val]? = some (kill i).toNat)
    (direct : ∀ i : Fin k, (s.arrs 226)[(W.read i).val]? = some (i.val+1))
    (inverse : ∀ i : Fin k, (s.arrs 230)[i.val]? = some (W.read i).val)
    (cursor : s.regs 662 = idx a) (spinLen : (s.arrs 231).length = 2*k)
    (stepLen : (s.arrs 232).length = 2*k) :
    ∃ t time, Exec w turnStep s t time ∧ time ≤ 60 ∧
      t.arrs = ((s.writeArr 232 (idx a) (idx (H.step a))).writeArr 231 (idx (Plane.rev a))
        (idx (H.step a))).arrs ∧
      ∀ j : Reg, j ≠ 663 → j ≠ 664 → j ≠ 665 → t.regs j = s.regs j := by
  let start := G.step (Cut.arc W a)
  let stop := Cut.arc W (H.step a)
  let lifted := s.setReg 665 (idx (Cut.arc W a))
  let begun := lifted.setReg 663 (idx start)
  let found := begun.setReg 663 (idx stop)
  let lowered := found.setReg 664 (idx (H.step a))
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
  have inputBit := evalBit two inputCode
  have oldEdge := eval_read (evalEdge two inputCode) (inverse a.1) ((W.read a.1).isLt.trans (by omega))
  have liftCode : liftInput.eval w s = some (idx (Cut.arc W a)) :=
    evalCode two oldEdge inputBit (oldFit (Cut.arc W a))
  have liftRun : Exec w (.assign 665 liftInput) s lifted 11 := .assign liftCode
  have faceEntry : (lifted.arrs 221)[idx (Cut.arc W a)]? = some (idx start) := (arrays (Cut.arc W a)).2
  have beginRun : Exec w (.assign 663 (.read 221 (.reg 665))) lifted begun 3 :=
    .assign (eval_read (readCode rfl (oldFit (Cut.arc W a))) faceEntry (oldFit start))
  have atStart : (Expr.reg 663).eval w begun = some (idx start) := readCode rfl (oldFit start)
  have test : (Expr.read 640 (dartEdge (.reg 663))).eval w begun = some (kill start.1).toNat :=
    eval_read (evalEdge two atStart) (mask _) ((Bool.toNat_le _).trans_lt one)
  have stepEq : stop = skip G kill start := steps a
  have hop : ∃ ticks, Exec w jump begun found ticks ∧ ticks ≤ 7 := by
    by_cases dead : kill start.1 = true
    · have equal : stop = G.step start := stepEq.trans (ite_eq_left dead)
      have read : (Expr.read 221 (.reg 663)).eval w begun = some (idx stop) := by
        rw [equal]
        exact eval_read atStart (arrays start).2 (oldFit _)
      exact ⟨7,Exec.ite_true (by simpa [dead] using test) (by decide : 1 ≠ 0) (Exec.assign read),by decide⟩
    · have equal : stop = start := stepEq.trans (ite_eq_right dead)
      have same : found = begun := by
        rw [show found = begun.setReg 663 (idx start) by simp only [found,equal]]
        exact State.ext (by funext j; by_cases h : j=663 <;> simp [h,begun]) rfl
      rw [same]
      exact ⟨5,Exec.ite_false (by simpa [Bool.eq_false_iff.mpr dead] using test) (Exec.skip _),by decide⟩
  obtain ⟨ticks,follow,time⟩ := hop
  have foundCode : (Expr.reg 663).eval w found = some (idx stop) := readCode rfl (oldFit stop)
  have newEdge : (found.arrs 226)[stop.1.val]? = some ((H.step a).1.val+1) := direct (H.step a).1
  have mappedFit : (H.step a).1.val+1 < 2^w := by have := (H.step a).1.isLt; omega
  have mappedRead := eval_read (evalEdge two foundCode) newEdge mappedFit
  have unmapped : (Expr.op .sub (.read 226 (dartEdge (.reg 663))) (.const 1)).eval w found =
      some (H.step a).1.val := by
    simpa using evalSub mappedRead (eval_const (s := found) one)
  have foundBit := evalBit two foundCode
  have lowerCode : lowerResult.eval w found = some (idx (H.step a)) :=
    evalCode two unmapped foundBit (newFit (H.step a))
  have lowerRun : Exec w (.assign 664 lowerResult) found lowered 13 := .assign lowerCode
  have savedAt : saved.regs 662 = idx a := by simpa [saved,lowered,found,begun,lifted] using cursor
  have lowerAt : lowered.regs 662 = idx a := savedAt
  have stepRoom : idx a < (lowered.arrs 232).length := stepLen.symm ▸ Add.bound a
  have stepRun : Exec w (.write 232 (.reg 662) (.reg 664)) lowered saved 3 :=
    .write (readCode lowerAt (newFit a)) (readCode rfl (newFit (H.step a))) stepRoom
  have flip : 1-a.2.toNat = (Plane.rev a).2.toNat := by cases bit : a.2 <;> simp [Plane.rev,bit]
  have savedCode := readCode savedAt (newFit a)
  have savedEdge := evalEdge two savedCode
  have revBit := evalSub (eval_const (s := saved) one) (evalBit two savedCode)
  rw [flip] at revBit
  have revCode : reverseInput.eval w saved = some (idx (Plane.rev a)) :=
    evalCode two savedEdge revBit (newFit (Plane.rev a))
  have spinRoom : idx (Plane.rev a) < (saved.arrs 231).length := by
    simpa [saved,lowered,found,begun,lifted,spinLen] using Add.bound (Plane.rev a)
  have spinRun : Exec w (.write 231 reverseInput (.reg 664)) saved final 13 :=
    .write revCode (readCode rfl (newFit (H.step a))) spinRoom
  have run : Exec w turnStep s final (11+(3+(ticks+(13+(3+13))))) :=
    liftRun.seq (beginRun.seq (follow.seq (lowerRun.seq (stepRun.seq spinRun))))
  refine ⟨final,_,run,by omega,rfl,?_⟩
  intro j h663 h664 h665
  simp [final,saved,lowered,found,begun,lifted,h663,h664,h665]


private def dartCount : Expr := .op .mul (.const 2) (.reg 153)

def turnTables : Cmd :=
  .seq (.alloc 231 dartCount) (.seq (.alloc 232 dartCount)
    (.seq (.assign 662 (.const 0)) (forUp 662 dartCount turnStep)))

private theorem turn_filled {k i : Nat} {a : Plane.Dart k} {xs : List Nat}
    {place value : Plane.Dart k → Nat} (atI : idx a = i) (distinct : Function.Injective place)
    (room : place a < xs.length)
    (before : ∀ b, idx b < i → xs[place b]? = some (value b)) :
    ∀ b, idx b < i+1 → (xs.set (place a) (value a))[place b]? = some (value b) := by
  intro b hb
  by_cases now : idx b = i
  · have eq := Add.code_injective (now.trans atI.symm)
    subst b
    exact List.getElem?_set_self room
  · have ne : place a ≠ place b := fun eq => now ((congrArg idx (distinct eq)).symm.trans atI)
    rw [List.getElem?_set_ne ne]
    exact before b (by omega)

theorem ram_turn_tables {w n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
    {kill : Fin e → Bool} {s : State} (W : Cut.Index (kept kill) k)
    (steps : ∀ d, Cut.arc W (H.step d) = skip G kill (G.step (Cut.arc W d)))
    (word : 2*e+2*k+20 < 2^w) (arrays : Arrays s G) (mask : ∀ i : Fin e, (s.arrs 640)[i.val]? = some (kill i).toNat)
    (direct : ∀ i : Fin k, (s.arrs 226)[(W.read i).val]? = some (i.val+1))
    (inverse : ∀ i : Fin k, (s.arrs 230)[i.val]? = some (W.read i).val) (count : s.regs 153 = k) :
    ∃ t time, Exec w turnTables s t time ∧ time ≤ 150*(k+1) ∧ RestrictedArrays t H ∧
      (t.arrs 231).length = 2*k ∧ (t.arrs 232).length = 2*k ∧
      (∀ j : Arr, j ≠ 231 → j ≠ 232 → t.arrs j = s.arrs j) ∧
      ∀ j : Reg, j ≠ 663 → j ≠ 662 → j ≠ 664 → j ≠ 665 → t.regs j = s.regs j := by
  let Inv (i : Nat) (u : State) : Prop :=
    u.regs 662 = i ∧ (u.arrs 231).length = 2*k ∧ (u.arrs 232).length = 2*k ∧
      (∀ j : Arr, j ≠ 231 → j ≠ 232 → u.arrs j = s.arrs j) ∧
      (∀ j : Reg, j ≠ 663 → j ≠ 662 → j ≠ 664 → j ≠ 665 → u.regs j = s.regs j) ∧
      (∀ a : Plane.Dart k, idx a < i → (u.arrs 231)[idx (Plane.rev a)]? = some (idx (H.step a))) ∧
      (∀ a : Plane.Dart k, idx a < i → (u.arrs 232)[idx a]? = some (idx (H.step a)))
  let spinInit := s.setArr 231 (List.replicate (2*k) 0)
  let stepInit := spinInit.setArr 232 (List.replicate (2*k) 0)
  let initial := stepInit.setReg 662 0
  have start : Inv 0 initial := by
    refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
    · simp [initial, stepInit, spinInit]
    · simp [initial, stepInit]
    · intro j spin step
      simp [initial, stepInit, spinInit, spin, step]
    · intro j _ cursor _ _
      simp [initial, stepInit, spinInit, cursor]
    · intro a lt
      omega
    · intro a lt
      omega
  have limit (u : State) (size : u.regs 153 = k) : dartCount.eval w u = some (2*k) := by
    have read : (Expr.reg 153).eval w u = some k := by simp [size, show k < 2^w by omega]
    exact (eval_op (eval_const (by omega)) read).trans (checkWord_of_lt (by omega))
  have test (i : Nat) (_ : i ≤ 2*k) (u : State) (h : Inv i u) :
      u.regs 662 = i ∧ dartCount.eval w u = some (2*k) := by
    have size := (h.2.2.2.2.1 153 (by decide) (by decide) (by decide) (by decide)).trans count
    exact ⟨h.1,limit u size⟩
  have loopBody : ∀ i < 2*k, ⦃Inv i⦄[w] turnStep
      ⦃fun t => Inv (i+1) (t.setReg 662 (i+1)) ∧ t.regs 662 = i⦄ ≤ fun _ => 60 := by
    rintro i lt u ⟨cursor,spinLen,stepLen,arrFrame,regFrame,spinBefore,stepBefore⟩
    obtain ⟨a,atI⟩ := Reserve.dart_of_idx lt
    have oldTables : Arrays u G := by
      intro d
      rw [arrFrame 220 (by decide) (by decide), arrFrame 221 (by decide) (by decide)]
      exact arrays d
    have uMask (j : Fin e) : (u.arrs 640)[j.val]? = some (kill j).toNat := by
      rw [arrFrame 640 (by decide) (by decide)]
      exact mask j
    have uDirect : ∀ j : Fin k, (u.arrs 226)[(W.read j).val]? = some (j.val+1) := by
      rw [arrFrame 226 (by decide) (by decide)]
      exact direct
    have uInverse : ∀ j : Fin k, (u.arrs 230)[j.val]? = some (W.read j).val := by
      rw [arrFrame 230 (by decide) (by decide)]
      exact inverse
    obtain ⟨t,ticks,run,time,write,regs⟩ := ram_turn_step W steps word oldTables uMask uDirect uInverse
      (cursor.trans atI.symm) spinLen stepLen
    have newSpin : t.arrs 231 = (u.arrs 231).set (idx (Plane.rev a)) (idx (H.step a)) := by
      rw [write]
      simp
    have newStep : t.arrs 232 = (u.arrs 232).set (idx a) (idx (H.step a)) := by
      rw [write]
      simp
    have spinRoom : idx (Plane.rev a) < (u.arrs 231).length := by rw [spinLen]; exact Add.bound _
    have stepRoom : idx a < (u.arrs 232).length := by rw [stepLen]; exact Add.bound _
    have spinInj : Function.Injective (fun d : Plane.Dart k => idx (Plane.rev d)) := by
      intro a b eq
      simpa only [rev_rev] using congrArg Plane.rev (Add.code_injective eq)
    have stepInj : Function.Injective (fun d : Plane.Dart k => idx d) := fun _ _ => Add.code_injective
    have nextSpin := turn_filled atI spinInj spinRoom spinBefore
    have nextStep := turn_filled atI stepInj stepRoom stepBefore
    refine ⟨t,ticks,run,?_,⟨rfl,?_,?_,?_,?_,?_,?_⟩,?_⟩
    · exact time
    · change (t.arrs 231).length = 2*k
      rw [newSpin, List.length_set, spinLen]
    · change (t.arrs 232).length = 2*k
      rw [newStep, List.length_set, stepLen]
    · intro j spin step
      change t.arrs j = s.arrs j
      rw [write, State.writeArr_arrs_ne _ _ _ spin, State.writeArr_arrs_ne _ _ _ step]
      exact arrFrame j spin step
    · intro j h663 h662 h664 h665
      rw [State.setReg_regs_ne _ _ h662, regs j h663 h664 h665]
      exact regFrame j h663 h662 h664 h665
    · intro b hb
      change (t.arrs 231)[idx (Plane.rev b)]? = some (idx (H.step b))
      rw [newSpin]
      exact nextSpin b hb
    · intro b hb
      change (t.arrs 232)[idx b]? = some (idx (H.step b))
      rw [newStep]
      exact nextStep b hb
    · exact (regs 662 (by decide) (by decide) (by decide)).trans cursor
  obtain ⟨t,ticks,loop,time,done⟩ :=
    Triple.forUp_const Inv (2*k) 60 (by omega) (by omega) test loopBody _ start
  have initSpin : Exec w (.alloc 231 dartCount) s spinInit (3+2*k) := .alloc (limit s count)
  have initStep : Exec w (.alloc 232 dartCount) spinInit stepInit (3+2*k) := .alloc (limit spinInit count)
  have initCursor : Exec w (.assign 662 (.const 0)) stepInit initial 2 := exec_setc (by omega)
  obtain ⟨_,spinLen,stepLen,arrFrame,regFrame,spin,step⟩ := done
  refine ⟨t,_,initSpin.seq (initStep.seq (initCursor.seq loop)),?_,?_,spinLen,stepLen,arrFrame,regFrame⟩
  · change ticks ≤ 5+(2*k)*69 at time
    omega
  · intro a
    exact ⟨by simpa only [rev_rev] using spin (Plane.rev a) (Add.bound _), step a (Add.bound _)⟩

end DFlat.Ram.Physical.BulkRam

