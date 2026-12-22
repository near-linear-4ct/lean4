import RamMask
import RamCompact
import RamGroups

namespace DFlat.Ram.Mask
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical Local Plane
variable {N w a : ℕ} {s : State}

def fillOne := Cmd.write 227 (.reg 157) (.const 1)
def fill := Cmd.seq (.alloc 227 (.reg 30))
  (.seq (.assign 157 (.const 0)) (forUp 157 (.reg 30) fillOne))

theorem fill_spec (order : s.regs 30 = N) (fit : N+10 < 2^w) :
    ∃ t k, Exec w fill s t k ∧ k ≤ 15*N+10 ∧
    (t.arrs 227).length = N ∧ (∀ i < N, (t.arrs 227)[i]? = some 1) ∧
    (∀ j : ℕ, j ≠ 157 → t.regs j = s.regs j) ∧ (∀ j : ℕ, j ≠ 227 → t.arrs j = s.arrs j) := by
  let Inv := fun i (u : State) => u.regs 157 = i ∧ u.regs 30 = N ∧
    (u.arrs 227).length = N ∧ ∀ j < i, (u.arrs 227)[j]? = some 1
  let u := s.setArr 227 (List.replicate N 0)
  let v := u.setReg 157 0
  have start : Inv 0 v := by simp [Inv,v,u,order]
  have head (i) (_ : i ≤ N) (t) (h : Inv i t) :
      t.regs 157 = i ∧ (Expr.reg 30).eval w t = some N :=
    ⟨h.1,by simp [h.2.1,show N < 2^w by omega]⟩
  have step : ∀ i < N, ⦃Inv i⦄[w] fillOne
      ⦃fun t => Inv (i+1) (t.setReg 157 (i+1)) ∧ t.regs 157 = i⦄ ≤ fun _ => 3 := by
    rintro i hi t ⟨atI,count,len,stored⟩
    have read : (Expr.reg 157).eval w t = some i := by simp [atI,show i < 2^w by omega]
    have lt : i < (t.arrs 227).length := by omega
    have run := Exec.write (a:=227) read (eval_const (show 1 < 2^w by omega)) lt
    refine ⟨_,_,run,le_rfl,⟨rfl,count,?_,?_⟩,atI⟩
    · simp [len]
    · intro j hj
      change ((t.writeArr 227 i 1).arrs 227)[j]? = _
      rw [State.writeArr_arrs_self]
      by_cases eq : i = j
      · subst j;exact List.getElem?_set_self lt
      · rw [List.getElem?_set_ne eq];exact stored _ (by omega)
  obtain ⟨t,k,go,time,done⟩ := Triple.forUp_const Inv N 3 (by omega)
    (show N < 2^w by omega) head step v start
  have amt : (Expr.reg 30).eval w s = some N := by simp [order,show N < 2^w by omega]
  have ex : Exec w fill s t (1+N+(2+k)) := (Exec.alloc amt).seq ((exec_setc (by omega)).seq go)
  refine ⟨t,_,ex,?_,done.2.2.1,done.2.2.2,?_,?_⟩
  · change k ≤ 3+N*(7+3) at time;omega
  · intro j hj;apply ex.regs_eq_of_not_mem_writtenRegs;simp [fill,forUp,fillOne,hj]
  · intro j hj;apply ex.arrs_eq_of_not_mem_writtenArrs;simp [fill,forUp,fillOne,hj]

def eraseProgram (a : Arr) := Cmd.seq fill (.seq (.assign 157 (.const 0)) (loop a))

def left (ps : List (Piece N)) := fun x => !(calls ps).contains x

theorem delete (ps : List (Piece N)) (nb : Fin N → List ℕ) (ne : a ≠ 227)
    (order : s.regs 30 = N) (fit : N+10 < 2^w)
    (degrees : ∀ i, (s.arrs 223)[(i : Fin N).val]? = some (nb i).length)
    (limit : s.regs 147 = (ps.flatMap (Piece.encode nb)).length)
    (output : (s.arrs a).take (s.regs 147) = ps.flatMap (Piece.encode nb))
    (words : s.regs 147 < 2^w) :
    ∃ t k, Exec w (eraseProgram a) s t k ∧ k ≤ 15*N+12+cost ps ∧
      (∀ i, (t.arrs 227)[i.val]? = some (left ps i).toNat) ∧
      (∀ j : ℕ, j ≠ 157 → t.regs j = s.regs j) ∧ (∀ j : ℕ, j ≠ 227 → t.arrs j = s.arrs j) := by
  obtain ⟨u,k,run,tm,len,ones,regs,arr⟩ := fill_spec order fit
  let v := u.setReg 157 0
  have data : (v.arrs a).drop (v.regs 157) = ps.flatMap (Piece.encode nb) ++
      (s.arrs a).drop (s.regs 147) := by
    change (u.arrs a).drop 0 = _
    rw [List.drop_zero,arr a ne,←output,List.take_append_drop]
  have cap : v.regs 147 = v.regs 157 + (ps.flatMap (Piece.encode nb)).length := by
    change u.regs 147 = 0 + _
    rw [regs _ (by decide),limit,Nat.zero_add]
  have cs : Consistent v nb := ⟨len,fun i => by
    change (u.arrs 223)[i.val]? = _
    rw [arr _ (by decide),degrees]⟩
  obtain ⟨t,j,go,time,same,mask⟩ := process ps _ ne data cap cs (by omega : N < 2^w)
    (show u.regs 147 < 2^w by rw [regs 147 (by decide)];exact words) (by omega)
  have set0 : Exec w (.assign 157 (.const 0)) u v 2 := exec_setc (by omega)
  refine ⟨t,_,run.seq (set0.seq go),by omega,?_,?_,?_⟩
  · intro i
    rw [mask]
    have old : (v.arrs 227)[i.val]? = some 1 := ones _ i.isLt
    by_cases m : i ∈ calls ps <;> simp [m,old,left]
  · intro j hj
    exact (same.1 _ hj).trans (((set u 0).1 _ hj).trans (regs _ hj))
  · intro j hj;exact (same.2.1 _ hj).trans (arr _ hj)

#print axioms delete
end DFlat.Ram.Mask
