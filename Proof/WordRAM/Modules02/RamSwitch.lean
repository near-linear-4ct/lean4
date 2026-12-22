import RamFinite
import RamKempeGraph

/-! Apply the chosen Kempe move to the color array in place. The
component labels still refer to the original coloring during the scan. -/
namespace DFlat.Ram.Switch
open Simultaneous Outside Physical.KempeGraph GraphMinor.Compute
open GraphMinor.Compute.PlanarityRam DFlat.Ram.Probe

structure Point where
  s : State
  w : ℕ
  part : Fin 3
  before : Color
  j : ℕ
  chosen : Bool
  width : 4 < 2^w
  pos : s.regs 476 < 2^w
  fit : j < 2^w
  mode : s.regs 469 = part.val
  paint : (s.arrs 401)[s.regs 476]? = some before.val
  tag : (s.arrs (tagArray part))[s.regs 476]? = some j
  active : (s.arrs 451)[j]? = some chosen.toNat

def world : Model Point := ⟨Point.s,Point.w,fun i => by have := i.width;omega⟩

def result (i : Point) := if i.chosen then Simultaneous.swap i.part i.before else i.before

theorem read_color : Fixed world (fun _ => True) result := by
  have pos : Word world (fun _ => True) (fun i => i.s.regs 476) :=
    .leaf (.reg 476) fun i _ => eval_reg i.pos
  have mode : Fixed world (fun _ => True) Point.part := by
    have r : Word world (fun _ => True) (fun i => i.part.val) :=
      .leaf (.reg 469) fun i _ => by
        change (Expr.reg 469).eval i.w i.s = _
        have := i.width
        simp [i.mode,show i.part.val < 2^i.w by omega]
    have f := r.finite (k:=2) (fun i _ => by omega)
      (fun i _ => by change 2 < 2^i.w;have := i.width;omega)
    exact (f.map (fun n => (⟨n%3,by omega⟩ : Fin 3))).congr
      (fun i _ => Fin.ext (Nat.mod_eq_of_lt i.part.isLt))
  have paint : Fixed world (fun _ => True) Point.before := by
    have r : Word world (fun _ => True) (fun i => i.before.val) := by
      apply Word.read pos 401
      · exact fun i _ => i.paint
      · exact fun i _ => Nat.lt_trans i.before.isLt i.width
    have f := r.finite (k:=3) (fun i _ => by omega)
      (fun i _ => by change 3 < 2^i.w;have := i.width;omega)
    exact (f.map (fun n => (⟨n%4,by omega⟩ : Fin 4))).congr
      (fun i _ => Fin.ext (Nat.mod_eq_of_lt i.before.isLt))
  have tag : Word world (fun _ => True) Point.j := by
    apply Plan.bind mode
    intro p
    apply Word.read (pos.mono (fun _ h => h.1)) (tagArray p)
    · intro i hi;rw [←hi.2];exact i.tag
    · exact fun i _ => i.fit
  have bit : Fixed world (fun _ => True) Point.chosen := by
    apply Word.bit
    apply Word.read tag 451
    · exact fun i _ => i.active
    · exact fun i _ => (Bool.toNat_le _).trans_lt (world.wide i)
  exact (bit.op (mode.op paint Prod.mk) (fun b a => if b then Simultaneous.swap a.1 a.2 else a.2))

def applyBody (cmd : Cmd) := Cmd.seq cmd (.write 401 (.reg 476) (.reg 477))
def applyAll (cmd : Cmd) := Cmd.seq (.assign 476 (.const 0)) (forUp 476 (.reg 30) (applyBody cmd))

variable {N : ℕ} {H : Fin N → Fin N → Prop} {c : Fin N → Color}

theorem ram_switch :
    ∃ (cmd : Cmd) (C : ℕ), ∀ {N} {H : Fin N → Fin N → Prop} {c : Fin N → Color}
        (T : Tags H c) (part : Fin 3) (p : Picks) {s : State} {w},
      N+10 < 2^w → s.regs 30 = N → s.regs 469 = part.val →
      (∀ i : Fin N, (s.arrs 401)[i.val]? = some (c i).val) →
      (∀ t (i : Fin N), (s.arrs (tagArray t))[i.val]? = some (T.label t i) ∧ T.label t i < N) →
      (∀ j < N, (s.arrs 451)[j]? = some (p j).toNat) →
      ∃ u k, Exec w cmd s u k ∧ k ≤ C*(N+1) ∧
        (∀ i : Fin N, (u.arrs 401)[i.val]? = some (Simultaneous.move T part p i).val) ∧
        (∀ j : ℕ, j ≠ 401 → u.arrs j = s.arrs j) ∧
        (∀ j : ℕ, j ≠ 476 → j ≠ 477 → u.regs j = s.regs j) := by
  have word := (read_color.map Fin.val).word (fun i _ => Nat.lt_trans (result i).isLt i.width)
  obtain ⟨calcCmd,C,run⟩ := word.store 477
  refine ⟨applyAll calcCmd,C+16,?_⟩
  intro N H c T part p s w fit size mode paint tags bits
  let Inv (i : ℕ) (u : State) :=
    u.regs 476 = i ∧ (∀ j : ℕ, j ≠ 401 → u.arrs j = s.arrs j) ∧
    (∀ j : ℕ, j ≠ 476 → j ≠ 477 → u.regs j = s.regs j) ∧
    ∀ x : Fin N, (u.arrs 401)[x.val]? = some (if x.val < i then Simultaneous.move T part p x else c x).val
  have start : Inv 0 (s.setReg 476 0) :=
    ⟨rfl,fun _ _ => rfl,fun _ h _ => State.setReg_regs_ne _ _ h,by simpa using paint⟩
  have limit (j) (_ : j ≤ N) (u) (h : Inv j u) :
      u.regs 476 = j ∧ (Expr.reg 30).eval w u = some N :=
    ⟨h.1,by simp [h.2.2.1 30 (by decide) (by decide),size,show N < 2^w by omega]⟩
  have body : ∀ i < N, ⦃Inv i⦄[w] applyBody calcCmd
      ⦃fun u => Inv (i+1) (u.setReg 476 (i+1)) ∧ u.regs 476 = i⦄ ≤ fun _ => C+3 := by
    rintro i hi u ⟨cur,mem,reg,colors⟩
    let x : Fin N := ⟨i,hi⟩
    have atX : (u.arrs 401)[i]? = some (c x).val := by simpa [x] using colors x
    have label := tags part x
    let d : Point := ⟨u,w,part,c x,T.label part x,p (T.label part x),
      by omega,by omega,by omega,(reg _ (by decide) (by decide)).trans mode,
      by rw [cur];exact atX,
      by rw [cur,mem _ (by simp [tagArray];omega)];exact label.1,
      by rw [mem _ (by decide)];exact bits _ label.2⟩
    obtain ⟨v,k,ex,tm,rfl⟩ := run d trivial
    let z := u.setReg 477 (Simultaneous.move T part p x).val
    have cmd : Exec w calcCmd u z k := ex
    have write : Exec w (.write 401 (.reg 476) (.reg 477)) z
        (z.writeArr 401 i (Simultaneous.move T part p x).val) 3 :=
      .write (show (Expr.reg 476).eval w z = some i by simp [z,cur,show i < 2^w by omega])
        (eval_reg (r:=477) (show z.regs 477 < 2^w by
          change (Simultaneous.move T part p x).val < 2^w;omega))
        (List.getElem?_eq_some_iff.mp atX).choose
    refine ⟨_,_,cmd.seq write,Nat.add_le_add_right tm _,⟨rfl,?_,?_,?_⟩,cur⟩
    · intro j ne
      exact (State.writeArr_arrs_ne _ _ _ ne).trans (mem j ne)
    · intro j a b
      simp [z,a,b,reg j a b]
    · intro y
      change ((z.writeArr 401 i _).arrs 401)[y.val]? = _
      rw [State.writeArr_arrs_self]
      by_cases eq : i = y.val
      · have e : y = x := Fin.ext eq.symm
        subst y
        change ((u.arrs 401).set i (Simultaneous.move T part p x).val)[i]? = _
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp atX).choose]
        simp [x]
      · rw [List.getElem?_set_ne eq]
        change (u.arrs 401)[y.val]? = _
        rw [colors y,if_congr (show y.val < i ↔ y.val < i+1 by omega) rfl rfl]
  obtain ⟨u,k,go,tm,_,ar,regs,done⟩ :=
    Triple.forUp_const Inv N (C+3) (by omega) (by omega) limit body _ start
  refine ⟨u,_,(exec_setc (by omega)).seq go,?_,fun i => by simpa [i.isLt] using done i,ar,regs⟩
  change k ≤ 3+N*(7+(C+3)) at tm
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm N C] at tm
  rw [Nat.add_mul,Nat.mul_succ];omega

#print axioms ram_switch
end DFlat.Ram.Switch
