import RamUnpackPackets
import RamKempeGraph
import DFlat.Plane.RingRegions
import RamCycleOffer

/-! Decode the cycle payload into its length word and live dart cells,
reusing the tagged packet copy with its destination renamed. -/

namespace DFlat.Ram.CycleUnpack
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical Physical.KempeGraph
open Local Unpack Plane Plane.Rotation

private def destination : Arr ≃ Arr := Equiv.swap 403 601
private def copyPacket (b : Arr) : Cmd :=
  relocateCmd (Equiv.refl _) destination (parsePacket b true)

variable {s : State} {w b n e f : ℕ} {G : Rotation n e f}

private theorem copy_packet (large : 700 < b) (xs rest : List ℕ)
    (data : (s.arrs b).drop (s.regs 491) = packet xs ++ rest)
    (fit : s.regs 491+(packet xs).length < 2^w)
    (capacity : s.regs 492+xs.length ≤ (s.arrs 601).length)
    (limit : s.regs 492+xs.length < 2^w) (words : ∀ x ∈ xs, x < 2^w) :
    ∃ t time, Exec w (copyPacket b) s t time ∧ time ≤ 16*xs.length+6 ∧
      t.regs 491 = s.regs 491+(packet xs).length ∧ (t.arrs 601).length = (s.arrs 601).length ∧
      (∀ j < xs.length, (t.arrs 601)[s.regs 492+j]? = xs[j]?) ∧
      (∀ j, (j < s.regs 492 ∨ s.regs 492+xs.length ≤ j) → (t.arrs 601)[j]? = (s.arrs 601)[j]?) ∧
      (∀ j, j ≠ 601 → t.arrs j = s.arrs j) ∧
      ∀ j, j ≠ 491 → j ≠ 492 → t.regs j = s.regs j := by
  let σ := destination
  let base := relocateState (Equiv.refl _) σ.symm s
  have src : σ b = b := Equiv.swap_apply_of_ne_of_ne
    (show b ≠ 403 from Nat.ne_of_gt ((by decide : 403 < 700).trans large))
    (show b ≠ 601 from Nat.ne_of_gt ((by decide : 601 < 700).trans large))
  have read : (base.arrs b).drop (base.regs 491) = packet xs ++ rest := by
    change (s.arrs (σ b)).drop (s.regs 491) = _
    rwa [src]
  obtain ⟨u,time,run,cost,out⟩ := parse_packet (w := w) true xs rest (by omega : b ≠ 403) read fit
    (fun _ => ⟨capacity,limit,words⟩)
  let t := relocateState (Equiv.refl _) σ u
  have undo : relocateState (Equiv.refl _) σ base = s := by
    apply State.ext
    · rfl
    · funext j
      exact congrArg s.arrs (σ.apply_symm_apply j)
  have ex := relocate_exec (Equiv.refl _) σ run
  rw [undo] at ex
  refine ⟨t,time,ex,cost,out.source,out.cap,out.copied rfl,out.other,?_,out.regs⟩
  intro j ne
  have inverse : σ.symm j ≠ 403 := fun h => ne ((σ.symm_apply_eq.mp h).trans (by decide))
  exact (out.arrs (σ.symm j) inverse).trans (congrArg s.arrs (σ.apply_symm_apply j))

private def cycleSize (b : Arr) : Expr := .read b (.op .add (.reg 491) (.const 1))
private def saveLength (b : Arr) : Cmd := .write 600 (.reg 601) (cycleSize b)
private def startDarts : Cmd := .assign 492 (.op .mul (.const 5) (.reg 601))

def parseCycle (b : Arr) : Cmd :=
  .seq (parsePacket b false)
    (.seq (saveLength b) (.seq (moveSource 2) (.seq startDarts (copyPacket b))))

theorem parse_cycle (bLarge : 700 < b) (r : G.Rows) (ds : List (Plane.Dart e)) (rest : List ℕ) (i : ℕ)
    (atI : s.regs 601 = i) (roomL : i < (s.arrs 600).length)
    (roomD : 5*i+5 ≤ (s.arrs 601).length) (small : ds.length ≤ 5)
    (marksSmall : (cycleEntry r ds).marks.length ≤ 65)
    (data : (s.arrs b).drop (s.regs 491) = emitOne (cycleEntry r ds) ++ rest)
    (fit : s.regs 491+(emitOne (cycleEntry r ds)).length < 2^w)
    (wide : 5*i+2*e+50 < 2^w) :
    ∃ t time, Exec w (parseCycle b) s t time ∧ time ≤ 1200 ∧
      t.regs 491 = s.regs 491+(emitOne (cycleEntry r ds)).length ∧
      t.arrs 600 = (s.arrs 600).set i ds.length ∧
      (t.arrs 601).length = (s.arrs 601).length ∧
      (∀ j (hj : j < ds.length), (t.arrs 601)[5*i+j]? = some (idx ds[j])) ∧
      (∀ j, (j < 5*i ∨ 5*i+5 ≤ j) → (t.arrs 601)[j]? = (s.arrs 601)[j]?) ∧
      (∀ j, j ≠ 600 → j ≠ 601 → t.arrs j = s.arrs j) ∧
      ∀ j, j ≠ 491 → j ≠ 492 → t.regs j = s.regs j := by
  let marks := (cycleEntry r ds).marks.map Fin.val
  let darts := ds.map idx
  have shape : emitOne (cycleEntry r ds) = packet marks ++ packet (ds.length :: darts) := rfl
  have payloadLen : (packet (ds.length :: darts)).length = 2+(packet darts).length := by
    change (1::ds.length::packet darts).length = _
    simp; omega
  rw [shape, List.length_append] at fit
  rw [shape, List.append_assoc] at data
  have ne403 : b ≠ 403 := Nat.ne_of_gt ((by decide : 403 < 700).trans bLarge)
  obtain ⟨a, tA, skip, cA, skipped⟩ := parse_packet (w := w) false marks
    (packet (ds.length :: darts) ++ rest) ne403 data (by omega) (by simp)
  have payload : (a.arrs b).drop (a.regs 491) = packet (ds.length :: darts) ++ rest := by
    rw [skipped.arrs b ne403, skipped.source, ← List.drop_drop, data, List.drop_left]
  have begin : a.regs 491+2 < 2^w := by
    rw [skipped.source]
    have enough : 2 ≤ (packet (ds.length :: darts)).length := by rw [payloadLen]; omega
    omega
  have valueWord : (a.arrs b)[a.regs 491+1]? = some ds.length :=
    drop_word payload 1 (by rw [payloadLen]; omega)
  have val : (cycleSize b).eval w a = some ds.length :=
    eval_read ((eval_op (eval_reg (show a.regs 491 < 2^w by omega)) (eval_const (show 1 < 2^w by omega))).trans
      (binop_add (by omega))) valueWord (by omega)
  let u := a.writeArr 600 i ds.length
  have pos : (Expr.reg 601).eval w a = some i := by
    simp [skipped.regs 601 (by decide) (by decide), atI, show i < 2^w by omega]
  have put : Exec w (saveLength b) a u 6 :=
    .write pos val (by rwa [skipped.arrs 600 (by decide)])
  let v := u.setReg 491 (u.regs 491+2)
  have move : Exec w (moveSource 2) u v 4 := move_source 2 begin
  have posV : (Expr.reg 601).eval w v = some i := pos
  let z := v.setReg 492 (5*i)
  have addr : Exec w startDarts v z 4 := .assign
    ((eval_op (bop:=.mul) (eval_const (show 5 < 2^w by omega)) posV).trans
      (checkWord_of_lt (show 5*i < 2^w by omega)))
  have left : (z.arrs b).drop (z.regs 491) = packet darts ++ rest := by
    rw [show z.arrs b = a.arrs b by simp [z,v,u,show b ≠ 600 by omega],
      show z.regs 491 = a.regs 491+2 by simp [z,v,u], ← List.drop_drop, payload]
    rfl
  have len : darts.length = ds.length := by simp [darts]
  have arrZ (j : ℕ) (ne : j ≠ 600) (neq : j ≠ 403) : z.arrs j = s.arrs j := by
    simpa [z,v,u,ne] using skipped.arrs j neq
  have room : z.regs 492+darts.length ≤ (z.arrs 601).length := by
    rw [arrZ 601 (by decide) (by decide), len]
    change 5*i+ds.length ≤ (s.arrs 601).length
    omega
  obtain ⟨t,tB,copy,cB,finish,cap,stored,other,arr,regs⟩ := copy_packet (w := w) bLarge darts rest left
    (by change a.regs 491+2+(packet darts).length < 2^w; rw [skipped.source]; omega)
    room (by change 5*i+darts.length < 2^w; rw [len]; omega)
    (by intro x hx; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx; exact (Add.bound a).trans (by omega))
  have run : Exec w (parseCycle b) s t (tA+(6+(4+(4+tB)))) :=
    skip.seq (put.seq (move.seq (addr.seq copy)))
  have marksLen : marks.length ≤ 65 := by simpa [marks] using marksSmall
  refine ⟨t,_,run,by omega,?_,?_,cap.trans (congrArg List.length (arrZ 601 (by decide) (by decide))),
    ?_,?_,?_,?_⟩
  · rw [finish, show z.regs 491 = a.regs 491+2 by simp [z,v,u], skipped.source, shape,
      List.length_append, payloadLen]
    omega
  · rw [arr 600 (by decide)]
    simp [z,v,u,skipped.arrs 600 (by decide)]
  · intro j hj
    have word := stored j (len.symm ▸ hj)
    change (t.arrs 601)[5*i+j]? = darts[j]? at word
    simpa [darts, List.getElem?_map, List.getElem?_eq_getElem hj] using word
  · intro j hj
    have safe : j < z.regs 492 ∨ z.regs 492+darts.length ≤ j := by
      change j < 5*i ∨ 5*i+darts.length ≤ j
      rw [len]
      rcases hj with h|h
      · exact .inl h
      · exact .inr (by omega)
    rw [other j safe, arrZ 601 (by decide) (by decide)]
  · intro j ne₀ ne₁
    rw [arr j ne₁]
    have h := skipped.arrs j
    by_cases eq : j = 403
    · subst j
      apply List.ext_getElem?
      intro k
      rw [show z.arrs 403 = a.arrs 403 by simp [z,v,u]]
      apply skipped.other
      change k < s.regs 492 ∨ s.regs 492+0 ≤ k
      omega
    · exact arrZ j ne₀ eq
  · intro j n₁ n₂
    rw [regs j n₁ n₂]
    simpa [z,v,u,n₁,n₂] using skipped.regs j n₁ n₂

end DFlat.Ram.CycleUnpack
