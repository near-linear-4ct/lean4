import RamWriteArray
import RamBridge
import DFlat.Extension

/-! The root and a triangle send one palette. A quotient with fewer than
four vertices gets the distinct colors given by its compact labels. -/
namespace DFlat.Ram.Disk
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical Outside

def smallPaint : Cmd := writeArray 30 1 (.reg 94)

theorem ram_small_paint {N w : Nat} {s : State} (order : s.regs 30 = N)
    (few : N < 4) (fit : 4 < 2^w) :
    ∃ t time, Exec w smallPaint s t time ∧ time ≤ 30*(N+1) ∧
      (∀ x : Fin N, (t.arrs 1)[x.val]? = some x.val) ∧
      (∀ a ≠ 1, t.arrs a = s.arrs a) ∧ ∀ r ≠ 94, t.regs r = s.regs r := by
  obtain ⟨t,k,go,tm,_,paint,frame,regs⟩ := ram_write_array (s:=s) (w:=w)
    (count:=30) (dst:=1) (value:=.reg 94) Fin.val (by decide) order
    (by omega) (by omega) (by decide) (by
      intro x u cur _ _
      simp [cur,show x.val < 2^w by have := x.isLt; omega])
  exact ⟨t,k,go,tm,paint,frame,regs⟩

def trivialStart (triangle : Bool) : Expr := if triangle then .read 728 (.const 0) else .const 0

def trivial (triangle : Bool) : Cmd :=
  .seq (writeArray 30 720 (.read 1 (.reg 94)))
    (.seq (.assign 695 (.const 1)) (.seq (.assign 696 (.const 0))
      (.seq (.assign 697 (trivialStart triangle)) (.assign 698 (.const 0)))))

theorem ram_trivial {N w : Nat} {s : State} (triangle : Bool) (name : Nat)
    (start : triangle = true → (s.arrs 728)[0]? = some name)
    (order : s.regs 30 = N) (fit : N+4 < 2^w) (nameFit : name < 2^w)
    (colors : Fin N → Color) (paint : ∀ x, (s.arrs 1)[x.val]? = some (colors x).val) :
    ∃ t time, Exec w (trivial triangle) s t time ∧ time ≤ 40*(N+1) ∧
      t.regs 695 = 1 ∧ t.regs 696 = 0 ∧ t.regs 697 = (if triangle then name else 0) ∧ t.regs 698 = 0 ∧
      (∀ x, (t.arrs 720)[x.val]? = some (colors x).val) ∧
      (∀ a ≠ 720, t.arrs a = s.arrs a) ∧
      ∀ r ≠ 94, r ≠ 695 → r ≠ 696 → r ≠ 697 → r ≠ 698 → t.regs r = s.regs r := by
  obtain ⟨a,i,copy,fee,_,palette,kept,regs⟩ := ram_write_array (s:=s) (w:=w)
    (count:=30) (dst:=720) (value:=.read 1 (.reg 94)) (fun x => (colors x).val)
    (by decide) order (by omega) (by omega) (by decide) (by
      intro x u cursor keep _
      have h : (Expr.reg 94).eval w u = some x.val := by
        simp [cursor,show x.val < 2^w by have := x.isLt; omega]
      exact eval_read h (by rw [keep 1 (by decide)]; exact paint x)
        (show (colors x).val < 2^w by have := (colors x).isLt; omega))
  let b := a.setReg 695 1
  let c := b.setReg 696 0
  let d := c.setReg 697 (if triangle then name else 0)
  let t := d.setReg 698 0
  have setCount : Exec w (.assign 695 (.const 1)) a b 2 := exec_setc (by omega)
  have setKind : Exec w (.assign 696 (.const 0)) b c 2 := exec_setc (by omega)
  have setBase : Exec w (.assign 697 (trivialStart triangle)) c d (if triangle then 3 else 2) := by
    cases triangle
    · exact exec_setc (by omega)
    · exact .assign (eval_read (eval_const (by omega : 0 < 2^w))
        (by change (a.arrs 728)[0]? = _; rw [kept 728 (by decide)]; exact start rfl) nameFit)
  have setDrop : Exec w (.assign 698 (.const 0)) d t 2 := exec_setc (by omega)
  refine ⟨t,_,copy.seq (setCount.seq (setKind.seq (setBase.seq setDrop))),?_,?_,?_,?_,rfl,palette,kept,?_⟩
  · cases triangle <;> simp <;> omega
  · rfl
  · rfl
  · rfl
  · intro r r0 r1 r2 r3 r4
    simp [t,d,c,b,r1,r2,r3,r4,regs r r0]

end DFlat.Ram.Disk
