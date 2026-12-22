import RamDiskCsr
import RamWriteArray
import GraphMinor.Compute.Algorithm64

/-! One bichromatic component search in the suspended simple quotient. -/
namespace DFlat.Ram.Disk
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Plane.Rotation Physical Physical.KempeGraph Outside DFlat.Cycles.Five Classical
variable {n e f w : Nat} {R : Rotation n e f} {s : State}
variable {active : Fin (n+1) → Bool} {paint : Fin (n+1) → Color} {A B : Color}

def LayoutRegs (s t : State) : Prop :=
  ∀ r, r ∈ ({650,651,708} : Finset Reg) → t.regs r = s.regs r

theorem LayoutRegs.trans {a b c : State} (ab : LayoutRegs a b) (bc : LayoutRegs b c) :
    LayoutRegs a c := fun r h => (bc r h).trans (ab r h)

theorem pair_partition (A B : Color) (ne : A ≠ B) :
    ∃ p : Fin 3, Simultaneous.swap p A = B := by
  have all : ∀ A B : Color, A ≠ B → ∃ p : Fin 3, Simultaneous.swap p A = B := by decide
  exact all A B ne

theorem reach_joined (p : Fin 3) (atPair : Simultaneous.swap p A = B)
    (proper : Coloring (activeAdj R active) paint) {x y : Fin (n+1)} (start : pair paint A B x) :
    (graph R active paint p).Reachable x y ↔ Joined (activeAdj R active) paint A B x y := by
  have other : Simultaneous.swap p B = A := by rw [← atPair,Simultaneous.involution]
  have different : A ≠ B := fun eq => Simultaneous.fixed_free p A (atPair.trans eq.symm)
  constructor
  · rintro ⟨walk⟩
    induction walk with
    | nil => exact .stay start
    | @cons u v z edge path ih =>
      have close : pair paint A B v := by
        rcases start with eq|eq
        · exact .inr ((eq ▸ edge.2).symm.trans atPair)
        · exact .inl ((eq ▸ edge.2).symm.trans other)
      exact (Inside.edge edge.1 start close).trans (ih close)
  · intro h
    induction h with
    | stay hp => exact SimpleGraph.Reachable.refl _
    | edge edge hx hy =>
      have mismatch := proper _ _ edge
      apply SimpleGraph.Adj.reachable (G:=graph R active paint p)
      refine ⟨edge,?_⟩
      rcases hx with eqx|eqx <;> rcases hy with eqy|eqy
      · exact (mismatch (eqx.trans eqy.symm)).elim
      · exact (congrArg (Simultaneous.swap p) eqx).trans (atPair.trans eqy.symm)
      · exact (congrArg (Simultaneous.swap p) eqx).trans (other.trans eqy.symm)
      · exact (mismatch (eqx.trans eqy.symm)).elim
    | rev h ih =>
      let q := DFlat.Cycles.Five.ends h
      exact (ih q.1).symm
    | trans h k ih jh =>
      exact (ih (DFlat.Cycles.Five.ends h).1).trans (jh (DFlat.Cycles.Five.ends k).1)

private def labelArrays : Arr ≃ Arr :=
  (Equiv.swap 36 301).trans ((Equiv.swap 37 302).trans ((Equiv.swap inArr 410).trans (Equiv.swap 300 413)))

private def labelRegs : Reg ≃ Reg where
  toFun r := r ^^^ 512
  invFun r := r ^^^ 512
  left_inv r := by change r ^^^ 512 ^^^ 512 = r; rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  right_inv r := by change r ^^^ 512 ^^^ 512 = r; rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

def labels : Cmd := relocateCmd labelRegs labelArrays Parts.labelComponents

theorem label_exec (p : Fin 3) (sparse : e ≤ 3*(n+1)) (simple : R.Simple)
    (width : wordSize 4 (n+1) ≤ w) (ready : CSR (graph R active paint p) (s.arrs 410)) :
    ∃ t time, Exec w labels s t time ∧ time ≤ 4500*(n+1) ∧
      ∃ root : Fin (n+1) → Fin (n+1),
        (∀ x, (t.arrs 413)[x.val]? = some (root x).val) ∧
        ∀ x y, root x = root y ↔ (graph R active paint p).Reachable x y := by
  classical
  let base := relocateState labelRegs.symm labelArrays.symm s
  have src : base.arrs inArr = s.arrs 410 := rfl
  obtain ⟨u,time,run,cost,_,root,output⟩ := Parts.label_components ready width src
  have run' := relocate_exec labelRegs labelArrays run
  have restore : relocateState labelRegs labelArrays base = s := by
    ext i <;> simp [base,relocateState]
  rw [restore] at run'
  have count : Nat.card (graph R active paint p).edgeSet = (kempeEdges R active paint p).length := by
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card]
    exact card_edgeFinset_of_isSimpleEdgeList _ (edges_valid simple active paint p)
  have few := kempeEdges_le R active paint p
  refine ⟨_,time,run',by omega,root,?_,output.component⟩
  exact output.atLabel

def component (p : Fin 3) : Cmd :=
  .seq (csr p) (.seq labels (writeArray 30 414
    (.op .eq (.read 413 (.reg 94)) (.read 413 (.reg 712)))))

theorem ram_component (p : Fin 3) (atPair : Simultaneous.swap p A = B)
    (simple : R.Simple) (sparse : e ≤ 3*(n+1)) (width : wordSize 4 (n+1) ≤ w)
    (fit : n+1+2*e+10 < 2^w) (size : s.regs 30 = n+1) (ends : Endpoints s R)
    (stored : PaintAt s active paint) (proper : Coloring (activeAdj R active) paint)
    (seed : Fin (n+1)) (seedAt : s.regs 712 = seed.val) (seedPair : pair paint A B seed) :
    ∃ t time, Exec w (component p) s t time ∧ time ≤ 6000*(n+1) ∧
      (∀ x : Fin (n+1),
        (t.arrs 414)[x.val]? = some ((decide (Joined (activeAdj R active) paint A B seed x)).toNat)) ∧
      (∀ a, a ∉ ({410,413,414,420,421,422,423,424} : Finset Arr) → a ∉ scratchArrays →
        t.arrs a = s.arrs a) ∧
      t.regs 30 = s.regs 30 ∧ t.regs 37 = s.regs 37 ∧ LayoutRegs s t := by
  classical
  obtain ⟨u,i,ran,fee,C,keep,orderU,edgeU⟩ := ram_csr simple p sparse fit size ends stored
  obtain ⟨v,j,done,time,root,tags,exactTag⟩ := label_exec p sparse simple width C
  have other {a : Arr} (no : a ∉ insert 413 scratchArrays) : v.arrs a = u.arrs a := by
    apply done.arrs_eq_of_not_mem_writtenArrs
    have sub : labels.writtenArrs ⊆ insert 413 scratchArrays := by decide
    exact fun mem => no (sub mem)
  have regs (r : Reg) (notWritten : r ∉ labels.writtenRegs) : v.regs r = u.regs r :=
    done.regs_eq_of_not_mem_writtenRegs notWritten
  have srcReg : u.regs 712 = s.regs 712 := by
    apply ran.regs_eq_of_not_mem_writtenRegs
    fin_cases p <;> decide
  have vSeed : v.regs 712 = seed.val := (regs _ (by decide)).trans (srcReg.trans seedAt)
  have vorder : v.regs 30 = n+1 := (regs _ (by decide)).trans (orderU.trans size)
  obtain ⟨t,tm,sweep,cost,len,masks,frame,rkeep⟩ := ram_write_array
    (w:=w) (s:=v) (count:=30) (dst:=414) (value:=.op .eq (.read 413 (.reg 94)) (.read 413 (.reg 712)))
    (fun x => (decide (Joined (activeAdj R active) paint A B seed x)).toNat)
    (by decide) vorder (by omega) (by omega) (by decide) (by
      intro x z counter kept r
      have atX : (Expr.reg 94).eval w z = some x.val := by simp [counter,show x.val < 2^w by have := x.isLt; omega]
      have atSeed : (Expr.reg 712).eval w z = some seed.val := by
        simp [r _ (by decide : (712 : Nat) ≠ 94),vSeed,show seed.val < 2^w by have := seed.isLt; omega]
      have vx := eval_read atX (by rw [kept 413 (by decide)]; exact tags x)
        (show (root x).val < 2^w by have := (root x).isLt; omega)
      have vs := eval_read atSeed (by rw [kept 413 (by decide)]; exact tags seed)
        (show (root seed).val < 2^w by have := (root seed).isLt; omega)
      rw [eval_op vx vs,binop_eq (w:=w) (by omega)]
      have eq : (root x).val = (root seed).val ↔ Joined (activeAdj R active) paint A B seed x := by
        exact (⟨fun h => (Fin.ext h).symm,fun h => congrArg Fin.val h.symm⟩ :
          (root x).val = (root seed).val ↔ root seed = root x).trans
            ((exactTag seed x).trans (reach_joined p atPair proper seedPair))
      split <;> rename_i h
      · rw [decide_eq_true (eq.mp h)]; rfl
      · rw [decide_eq_false (fun hit => h (eq.mpr hit))]; rfl)
  refine ⟨t,i+(j+tm),ran.seq (done.seq sweep),by omega,masks,?_,?_,?_,?_⟩
  · intro a outside scratch
    have ne (b : Arr) (h : b ∈ ({410,413,414,420,421,422,423,424} : Finset Arr)) : a ≠ b :=
      fun eq => outside (eq ▸ h)
    have first : u.arrs a = s.arrs a := by
      apply ran.arrs_eq_of_not_mem_writtenArrs
      have sub : (csr p).writtenArrs ⊆ ({410,413,414,420,421,422,423,424} : Finset Arr) := by
        fin_cases p <;> decide
      exact fun h => outside (sub h)
    exact (frame a (ne 414 (by decide))).trans ((other (by
      simpa only [Finset.mem_insert,not_or] using And.intro (ne 413 (by decide)) scratch)).trans
        first)
  · exact (rkeep _ (by decide)).trans ((regs _ (by decide)).trans orderU)
  · exact (rkeep _ (by decide)).trans ((regs _ (by decide)).trans edgeU)
  · have pkeep : LayoutRegs s u := by
      intro r hr
      apply ran.regs_eq_of_not_mem_writtenRegs
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl|rfl|rfl <;> fin_cases p <;> decide
    have lkeep : LayoutRegs u v := by
      intro r hr
      apply regs
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl|rfl|rfl <;> decide
    have wkeep : LayoutRegs v t := by
      intro r hr
      apply rkeep
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl|rfl|rfl <;> decide
    exact pkeep.trans (lkeep.trans wkeep)

end DFlat.Ram.Disk
