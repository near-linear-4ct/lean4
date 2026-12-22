module

public import Relocate

/-! Indexed transfers. The target may be a new local input buffer
or the global color table, in which case the addresses are the original
vertices read from the inverse map. -/

@[expose] public section
namespace DFlat.Ram.Parts
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

def transfer (n addr val : Expr) (target : Arr) : Cmd :=
  .seq (.assign 94 (.const 0)) (forUp 94 n (.write target addr val))

def Frame (target : Arr) (a t : State) : Prop :=
  (∀ j, j ≠ target → t.arrs j = a.arrs j) ∧
  (t.arrs target).length = (a.arrs target).length ∧
  (∀ r, r ≠ 94 → t.regs r = a.regs r)

theorem Frame.change {target : Arr} {a t : State} {v i j : ℕ} (f : Frame target a t) :
    Frame target a ((t.writeArr target i v).setReg 94 j) := by
  exact ⟨fun k p => by simp [p,f.1 k p],by simp [f.2.1],fun k p => by simp [p,f.2.2 k p]⟩

theorem transfer_spec {w n : ℕ} {target : Arr} {a : State} {count index value : Expr}
    (addr val : Fin n → ℕ) (small : n < 2^w) (large : 1 < 2^w)
    (bounds : ∀ i, addr i < (a.arrs target).length)
    (inj : Function.Injective addr)
    (lim : count.cost ≤ 8) (cost : index.cost + value.cost + 1 ≤ 14)
    (length : ∀ u, Frame target a u → count.eval w u = some n)
    (args : ∀ i : Fin n, ∀ u, Frame target a u → u.regs 94 = i.val →
      index.eval w u = some (addr i) ∧ value.eval w u = some (val i)) :
    ∃ u k, Exec w (transfer count index value target) a u k ∧ k ≤ 28*n+12 ∧
      Frame target a u ∧ (∀ i, (u.arrs target)[addr i]? = some (val i)) ∧
      ∀ j, (∀ i, addr i ≠ j) → (u.arrs target)[j]? = (a.arrs target)[j]? := by
  let I := fun k u => Frame target a u ∧ u.regs 94 = k ∧
    (∀ i : Fin n, i.val < k → (u.arrs target)[addr i]? = some (val i)) ∧
    ∀ j, (∀ i, addr i ≠ j) → (u.arrs target)[j]? = (a.arrs target)[j]?
  have loop := Triple.forUp_const I n 14 (hi := count) (r_i := 94)
    (body := .write target index value) large small (fun _ _ u h => ⟨h.2.1,length u h.1⟩)
  have step : ∀ i < n, ⦃I i⦄[w] .write target index value
      ⦃fun z => I (i+1) (z.setReg 94 (i+1)) ∧ z.regs 94 = i⦄ ≤ fun _ => 14 := by
    rintro i hi u ⟨frame,cur,prev,rest⟩
    let j : Fin n := ⟨i,hi⟩
    obtain ⟨x,y⟩ := args j u frame cur
    have fit : addr j < (u.arrs target).length := by rw [frame.2.1];exact bounds j
    refine ⟨_,_,Exec.write x y fit,cost,⟨frame.change,rfl,?_,?_⟩,cur⟩
    · intro k h
      rw [State.setReg_arrs,State.writeArr_arrs_self]
      by_cases eq : j=k
      · subst k;exact List.getElem?_set_self fit
      · rw [List.getElem?_set_ne (fun e => eq (inj e))]
        exact prev k (by have ne : i ≠ k.val := fun e => eq (Fin.ext e);omega)
    · intro k h
      rw [State.setReg_arrs,State.writeArr_arrs_self,List.getElem?_set_ne (h j)]
      exact rest _ h
  have init : I 0 (a.setReg 94 0) :=
    ⟨⟨fun _ _ => rfl,rfl,fun r e => by simp [e]⟩,rfl,by simp,fun _ _ => rfl⟩
  obtain ⟨t,k,go,tm,frame,_,set,rest⟩ := loop step _ init
  change k ≤ count.cost+2+n*(count.cost+6+14) at tm
  have le := Nat.mul_le_mul_left n (show count.cost+6+14 ≤ 28 by omega)
  exact ⟨_,_,(exec_setc (by omega)).seq go,by omega,frame,fun i => set _ i.isLt,rest⟩

end DFlat.Ram.Parts
