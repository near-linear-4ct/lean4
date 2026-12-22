import RamChild
import RamWriteArray

/-! Load a packed rotation even when its edge count exceeds the capacity
allowed for simple planar graphs. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation

private def copyWords (count : Reg) (src dst : Arr) : Cmd :=
  writeArray count dst (.read src (.reg 94))

private theorem ram_copy_words {k w : Nat} {s : State} {count : Reg} {src dst : Arr}
    (countNe : count ≠ 94) (diff : src ≠ dst) (cnt : s.regs count = k)
    (data : Reserve.Readable w k (s.arrs src)) (fit : k+2 < 2^w) :
    ∃ t time, Exec w (copyWords count src dst) s t time ∧ time ≤ 30*(k+1) ∧
      ∀ i : Fin k, (t.arrs dst)[i.val]? = (s.arrs src)[i.val]? := by
  let word (i : Fin k) := ((s.arrs src)[i.val]?).getD 0
  have read (i : Fin k) : (s.arrs src)[i.val]? = some (word i) ∧ word i < 2^w := by
    obtain ⟨x,atI,width⟩ := data i.val i.isLt
    exact ⟨by simp [word,atI],by simpa [word,atI] using width⟩
  obtain ⟨t,time,run,fee,_,vals,_,_⟩ := ram_write_array (w := w) (dst := dst)
    (value := .read src (.reg 94)) word countNe cnt (by omega) (by omega)
    (by change (4 : Nat) ≤ 14; decide) (by
      intro i u cur mem _
      have ix : (Expr.reg 94).eval w u = some i.val :=
        by simp [cur,show i.val < 2^w from i.isLt.trans (by omega)]
      exact eval_read ix (by rw [mem src diff]; exact (read i).1) (read i).2)
  exact ⟨t,time,run,fee,fun i => (vals i).trans (read i).1.symm⟩

def unpackRotation : Cmd :=
  .seq (.seq (.assign 30 (.reg 151)) (.seq (.assign 37 (.reg 153))
    (.assign 666 (.op .mul (.const 2) (.reg 153)))))
    (.seq (copyWords 153 233 36) (.seq (copyWords 153 234 37)
      (.seq (copyWords 666 231 220) (copyWords 666 232 221))))

theorem ram_unpack_rotation {n k f w : Nat} {s : State} {R : Rotation n k f}
    (packed : Child.Packed s R) (fit : n+1+2*k+10 < 2^w) :
    ∃ t time, Exec w unpackRotation s t time ∧ time ≤ 200*(k+1) ∧
      t.regs 30 = n+1 ∧ Endpoints t R ∧ Arrays t R := by
  let a := s.setReg 30 (n+1)
  let b := a.setReg 37 k
  let c := b.setReg 666 (2*k)
  have readN : (Expr.reg 151).eval w s = some (n+1) := by
    simp [packed.order,show n+1 < 2^w by omega]
  have readE (u : State) (reg : u.regs 153 = k) : (Expr.reg 153).eval w u = some k :=
    by simp [reg,show k < 2^w by omega]
  have init : Exec w
      (.seq (.assign 30 (.reg 151)) (.seq (.assign 37 (.reg 153))
        (.assign 666 (.op .mul (.const 2) (.reg 153))))) s c 8 := by
    exact (Exec.assign readN).seq ((Exec.assign (readE a packed.edges)).seq
      (Exec.assign ((eval_op (eval_const (by omega : 2 < 2^w))
        (readE b packed.edges)).trans (binop_mul (by omega)))))
  have endpoints (bit : Bool) : Reserve.Readable w k (s.arrs (if bit then 234 else 233)) := by
    intro i hi
    exact ⟨_,packed.tail (⟨i,hi⟩,bit),(R.tail (⟨i,hi⟩,bit)).isLt.trans (by omega)⟩
  have around : Reserve.Readable w (2*k) (s.arrs 231) := by
    intro i hi
    obtain ⟨d,rfl⟩ := Reserve.dart_of_idx hi
    exact ⟨_,packed.around d,(Add.bound _).trans (by omega)⟩
  have steps : Reserve.Readable w (2*k) (s.arrs 232) := by
    intro i hi
    obtain ⟨d,rfl⟩ := Reserve.dart_of_idx hi
    exact ⟨_,packed.step d,(Add.bound _).trans (by omega)⟩
  obtain ⟨d,kd,rd,td,left⟩ := ram_copy_words (w := w) (s := c) (count := 153) (src := 233) (dst := 36)
    (by decide) (by decide) packed.edges (endpoints false) (by omega)
  obtain ⟨u,ku,ru,tu,right⟩ := ram_copy_words (w := w) (count := 153) (src := 234) (dst := 37)
    (by decide) (by decide) ((rd.regs_eq_of_not_mem_writtenRegs (r := 153) (by decide)).trans packed.edges)
    (by rw [rd.arrs_eq_of_not_mem_writtenArrs (a := 234) (by decide)]; exact endpoints true) (by omega)
  have rdu := rd.seq ru
  have num (v : State) (h : v.regs 666 = c.regs 666) : v.regs 666 = 2*k := h
  obtain ⟨v,kv,rv,tv,spin⟩ := ram_copy_words (w := w) (count := 666) (src := 231) (dst := 220)
    (by decide) (by decide) (num u (rdu.regs_eq_of_not_mem_writtenRegs (by decide)))
    (by rw [rdu.arrs_eq_of_not_mem_writtenArrs (a := 231) (by decide)]; exact around) (by omega)
  obtain ⟨t,kt,rt,tt,step⟩ := ram_copy_words (w := w) (count := 666) (src := 232) (dst := 221)
    (by decide) (by decide) (num v ((rdu.seq rv).regs_eq_of_not_mem_writtenRegs (by decide)))
    (by rw [(rdu.seq rv).arrs_eq_of_not_mem_writtenArrs (a := 232) (by decide)]; exact steps) (by omega)
  have tailRun := rd.seq (ru.seq (rv.seq rt))
  have run : Exec w unpackRotation s t (8+(kd+(ku+(kv+kt)))) := init.seq tailRun
  refine ⟨t,_,run,by omega,tailRun.regs_eq_of_not_mem_writtenRegs (r := 30) (by decide),
    ⟨tailRun.regs_eq_of_not_mem_writtenRegs (r := 37) (by decide),?_⟩,?_⟩
  · rintro ⟨i,bit⟩
    cases bit
    · change (t.arrs 36)[i.val]? = some (R.tail (i,false)).val
      rw [(ru.seq (rv.seq rt)).arrs_eq_of_not_mem_writtenArrs (a := 36) (by decide),left i]
      exact packed.tail (i,false)
    · change (t.arrs 37)[i.val]? = some (R.tail (i,true)).val
      rw [(rv.seq rt).arrs_eq_of_not_mem_writtenArrs (a := 37) (by decide),right i,
        rd.arrs_eq_of_not_mem_writtenArrs (a := 234) (by decide)]
      exact packed.tail (i,true)
  · intro x
    let i : Fin (2*k) := ⟨idx x,Add.bound x⟩
    refine ⟨?_,?_⟩
    · rw [rt.arrs_eq_of_not_mem_writtenArrs (a := 220) (by decide)]
      exact (spin i).trans ((congrArg (fun xs => xs[idx x]?)
        (rdu.arrs_eq_of_not_mem_writtenArrs (a := 231) (by decide))).trans (packed.around x))
    · exact (step i).trans ((congrArg (fun xs => xs[idx x]?)
        ((rdu.seq rv).arrs_eq_of_not_mem_writtenArrs (a := 232) (by decide))).trans (packed.step x))

end DFlat.Ram.Physical
