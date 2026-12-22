import RamCompact
import DFlat.Simultaneous.Move

/-! Reindex the recursive coloring onto the original vertices, initializing
the active mask and the deleted vertices for restoration. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

variable {N : Nat} {flags : Fin N → Bool} {paint : Fin (survivors flags).length → Outside.Color}

noncomputable def inflatePaint (flags : Fin N → Bool)
    (paint : Fin (survivors flags).length → Outside.Color) (x : Fin N) : Outside.Color := by
  classical
  exact if h : ∃ i : Fin (survivors flags).length, (survivors flags)[i.val] = x then paint h.choose else 0

theorem inflatePaint_survivor (i : Fin (survivors flags).length) :
    inflatePaint flags paint (survivors flags)[i.val] = paint i := by
  have witness : ∃ j : Fin (survivors flags).length, (survivors flags)[j.val] = (survivors flags)[i.val] :=
    ⟨i,rfl⟩
  have nd : (survivors flags).Nodup := (List.nodup_finRange _).filter _
  have atIndex : witness.choose = i := Fin.ext (nd.getElem_inj_iff.mp witness.choose_spec)
  rw [inflatePaint, dite_eq_left witness, atIndex]

theorem inflatePaint_deleted (x : Fin N) (gone : flags x = false) : inflatePaint flags paint x = 0 := by
  have deleted : ¬ ∃ i : Fin (survivors flags).length, (survivors flags)[i.val] = x := by
    rintro ⟨i,atI⟩
    have mem : x ∈ survivors flags := atI ▸ List.getElem_mem i.isLt
    simp [survivors, gone] at mem
  rw [inflatePaint, dite_eq_right deleted]

structure Inflated (flags : Fin N → Bool) (paint : Fin (survivors flags).length → Outside.Color)
    (t : State) : Prop where
  maskLength : (t.arrs 400).length = N
  colorLength : (t.arrs 401).length = N
  mask : ∀ x : Fin N, (t.arrs 400)[x.val]? = some (flags x).toNat
  colors : ∀ x : Fin N, (t.arrs 401)[x.val]? = some (inflatePaint flags paint x).val

theorem Inflated.survivor {t : State} (h : Inflated flags paint t) (i : Fin (survivors flags).length) :
    (t.arrs 401)[(survivors flags)[i.val].val]? = some (paint i).val := by
  rw [h.colors, inflatePaint_survivor]

theorem Inflated.deleted {t : State} (h : Inflated flags paint t) (x : Fin N) (gone : flags x = false) :
    (t.arrs 401)[x.val]? = some 0 := by
  rw [h.colors, inflatePaint_deleted x gone]
  rfl

private def originalMask : Expr := .read 227 (.reg 490)
private def childIndex : Expr := .op .sub (.read 228 (.reg 490)) (.const 1)

private def inflateStep : Cmd :=
  .seq (.write 400 (.reg 490) originalMask)
    (.ite originalMask (.write 401 (.reg 490) (.read 402 childIndex)) (.write 401 (.reg 490) (.const 0)))

def inflate : Cmd :=
  .seq (.alloc 400 (.reg 30)) (.seq (.alloc 401 (.reg 30))
    (.seq (.assign 490 (.const 0)) (forUp 490 (.reg 30) inflateStep)))

private theorem inflate_step {w : Nat} {s : State} (x : Fin N) (cursor : s.regs 490 = x.val)
    (mask : ∀ i : Fin N, (s.arrs 227)[i.val]? = some (flags i).toNat)
    (forward : ∀ i : Fin (survivors flags).length,
      (s.arrs 228)[(survivors flags)[i.val].val]? = some (i.val+1))
    (child : ∀ i : Fin (survivors flags).length, (s.arrs 402)[i.val]? = some (paint i).val)
    (maskRoom : (s.arrs 400).length = N) (colorRoom : (s.arrs 401).length = N)
    (fit : N+10 < 2^w) :
    ∃ time, Exec w inflateStep s
      ((s.writeArr 400 x.val (flags x).toNat).writeArr 401 x.val (inflatePaint flags paint x).val) time ∧
      time ≤ 13 := by
  let u := s.writeArr 400 x.val (flags x).toNat
  let t := u.writeArr 401 x.val (inflatePaint flags paint x).val
  have readAt : (Expr.reg 490).eval w s = some x.val := by simp [cursor, x.isLt.trans (by omega : N < 2^w)]
  have readU : (Expr.reg 490).eval w u = some x.val := readAt
  have maskFits := (Bool.toNat_le (flags x)).trans_lt (show 1 < 2^w by omega)
  have flagRead : originalMask.eval w s = some (flags x).toNat := eval_read readAt (mask x) maskFits
  have guard : originalMask.eval w u = some (flags x).toNat :=
    eval_read readU (by simpa [u] using mask x) maskFits
  have roomMask : x.val < (s.arrs 400).length := by rw [maskRoom]; exact x.isLt
  have roomColor : x.val < (u.arrs 401).length := by simp [u,colorRoom]
  have writeMask : Exec w (.write 400 (.reg 490) originalMask) s u 4 := .write readAt flagRead roomMask
  cases alive : flags x with
  | false =>
    rw [alive] at guard
    have zero : (Expr.const 0).eval w u = some (inflatePaint flags paint x).val := by
      rw [inflatePaint_deleted x alive]
      exact eval_const (by omega)
    have writeColor : Exec w (.write 401 (.reg 490) (.const 0)) u t 3 := .write readU zero roomColor
    have run : Exec w inflateStep s t 9 := writeMask.seq (.ite_false guard writeColor)
    exact ⟨9,by simpa [t,u,alive] using run,by decide⟩
  | true =>
    have mem : x ∈ survivors flags := List.mem_filter.mpr ⟨List.mem_finRange _,alive⟩
    obtain ⟨j,hj,atJ⟩ := List.mem_iff_getElem.mp mem
    let i : Fin (survivors flags).length := ⟨j,hj⟩
    have small : (survivors flags).length ≤ N := by
      simpa only [survivors, List.length_finRange] using List.length_filter_le flags (List.finRange N)
    have entry : (u.arrs 228)[x.val]? = some (j+1) := by simpa [u,i,atJ] using forward i
    have codeRead := eval_read readU entry (show j+1 < 2^w by omega)
    have loc : childIndex.eval w u = some j := by
      have v := (eval_op (bop := .sub) codeRead (eval_const (show 1 < 2^w by omega))).trans
        (checkWord_of_lt (show j+1-1 < 2^w by omega))
      simpa only [childIndex,Nat.add_sub_cancel] using v
    have value : (Expr.read 402 childIndex).eval w u = some (inflatePaint flags paint x).val := by
      have same : inflatePaint flags paint x = paint i := by
        have out := inflatePaint_survivor (paint := paint) i
        simpa [i,atJ] using out
      rw [same]
      exact eval_read loc (by simpa [u,i] using child i) ((paint i).isLt.trans (by omega))
    have writeColor : Exec w (.write 401 (.reg 490) (.read 402 childIndex)) u t 7 :=
      .write readU value roomColor
    rw [alive] at guard
    have run : Exec w inflateStep s t 13 := writeMask.seq (.ite_true guard (by decide) writeColor)
    exact ⟨13,by simpa [t,u,alive] using run,by decide⟩

private theorem inflate_filled (i : Fin N) {xs : List Nat} (f : Fin N → Nat)
    (room : i.val < xs.length) (before : ∀ x : Fin N, x.val < i.val → xs[x.val]? = some (f x)) :
    ∀ x : Fin N, x.val < i.val+1 → (xs.set i.val (f i))[x.val]? = some (f x) := by
  intro x lt
  by_cases same : i.val = x.val
  · obtain rfl := Fin.ext same
    exact List.getElem?_set_self room
  · rw [List.getElem?_set_ne same]
    exact before x (by omega)

theorem ram_inflate {w : Nat} {s : State} (flags : Fin N → Bool)
    (paint : Fin (survivors flags).length → Outside.Color) (order : s.regs 30 = N)
    (mask : ∀ x : Fin N, (s.arrs 227)[x.val]? = some (flags x).toNat)
    (forward : ∀ i : Fin (survivors flags).length,
      (s.arrs 228)[(survivors flags)[i.val].val]? = some (i.val+1))
    (child : ∀ i : Fin (survivors flags).length, (s.arrs 402)[i.val]? = some (paint i).val)
    (fit : N+10 < 2^w) :
    ∃ t time, Exec w inflate s t time ∧ time ≤ 30*(N+1) ∧ Inflated flags paint t ∧
      (∀ a : Arr, a ≠ 400 → a ≠ 401 → t.arrs a = s.arrs a) ∧
      ∀ r : Reg, r ≠ 490 → t.regs r = s.regs r := by
  let a := s.setArr 400 (List.replicate N 0)
  let b := a.setArr 401 (List.replicate N 0)
  let initial := b.setReg 490 0
  let Inv (i : Nat) (u : State) : Prop :=
    u.regs 490 = i ∧ (u.arrs 400).length = N ∧ (u.arrs 401).length = N ∧
      (∀ a : Arr, a ≠ 400 → a ≠ 401 → u.arrs a = s.arrs a) ∧
      (∀ r : Reg, r ≠ 490 → u.regs r = s.regs r) ∧
      (∀ x : Fin N, x.val < i → (u.arrs 400)[x.val]? = some (flags x).toNat) ∧
      (∀ x : Fin N, x.val < i → (u.arrs 401)[x.val]? = some (inflatePaint flags paint x).val)
  have boot : Inv 0 initial := by
    refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
    · simp [initial,b,a]
    · simp [initial,b]
    · intro j h₁ h₂
      simp [initial,b,a,h₁,h₂]
    · intro r h
      simp [initial,b,a,h]
    · intro x h; omega
    · intro x h; omega
  have bound : N < 2^w := by omega
  have readSize (u : State) (uSize : u.regs 30 = N) : (Expr.reg 30).eval w u = some N := by
    simp [uSize,bound]
  have test (i : Nat) (_ : i ≤ N) (u : State) (h : Inv i u) :
      u.regs 490 = i ∧ (Expr.reg 30).eval w u = some N :=
    ⟨h.1,readSize u ((h.2.2.2.2.1 30 (by decide)).trans order)⟩
  have step : ∀ i < N, ⦃Inv i⦄[w] inflateStep
      ⦃fun t => Inv (i+1) (t.setReg 490 (i+1)) ∧ t.regs 490 = i⦄ ≤ fun _ => 13 := by
    rintro i hi u ⟨cursor,maskLen,colorLen,arrs,regs,setMask,setColor⟩
    let x : Fin N := ⟨i,hi⟩
    let t := (u.writeArr 400 x.val (flags x).toNat).writeArr 401 x.val (inflatePaint flags paint x).val
    have maskU (j : Fin N) : (u.arrs 227)[j.val]? = some (flags j).toNat := by
      rw [arrs 227 (by decide) (by decide)]; exact mask j
    have codeU (j : Fin (survivors flags).length) :
        (u.arrs 228)[(survivors flags)[j.val].val]? = some (j.val+1) := by
      rw [arrs 228 (by decide) (by decide)]; exact forward j
    have colorsU (j : Fin (survivors flags).length) : (u.arrs 402)[j.val]? = some (paint j).val := by
      rw [arrs 402 (by decide) (by decide)]; exact child j
    obtain ⟨time,run,spent⟩ := inflate_step x cursor maskU codeU colorsU maskLen colorLen fit
    refine ⟨t,time,run,spent,⟨rfl,?_,?_,?_,?_,?_,?_⟩,cursor⟩
    · simp [t,maskLen]
    · simp [t,colorLen]
    · intro j h₁ h₂
      simpa [t,h₁,h₂] using arrs j h₁ h₂
    · intro r h
      simpa [t,h] using regs r h
    · intro y hy
      change (t.arrs 400)[y.val]? = some (flags y).toNat
      have h : x.val < (u.arrs 400).length := by rw [maskLen]; exact hi
      simpa [t] using inflate_filled x (fun x => (flags x).toNat) h setMask y hy
    · intro y hy
      change (t.arrs 401)[y.val]? = some (inflatePaint flags paint y).val
      have h : x.val < (u.arrs 401).length := by rw [colorLen]; exact hi
      simpa [t] using inflate_filled x (fun x => (inflatePaint flags paint x).val) h setColor y hy
  obtain ⟨t,k,loop,cost,_,maskLen,colorLen,arrs,regs,storedMask,storedColor⟩ :=
    Triple.forUp_const Inv N 13 (by omega) bound test step _ boot
  have allocA : Exec w (.alloc 400 (.reg 30)) s a (1+N) := .alloc (readSize s order)
  have allocB : Exec w (.alloc 401 (.reg 30)) a b (1+N) := .alloc (readSize a order)
  have cursor : Exec w (.assign 490 (.const 0)) b initial 2 := exec_setc (by omega)
  refine ⟨t,_,allocA.seq (allocB.seq (cursor.seq loop)),?_,
    ⟨maskLen,colorLen,fun x => storedMask x x.isLt,fun x => storedColor x x.isLt⟩,arrs,regs⟩
  change k ≤ 3+N*20 at cost
  omega

end DFlat.Ram.Physical
