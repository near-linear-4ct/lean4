import RamTally

namespace DFlat.Ram.Vote
open Simultaneous GraphMinor.Compute GraphMinor.Compute.PlanarityRam
variable {M N w C₀ C₁ : ℕ} {q : Fin M → Request} {part : Fin 3} {p : Picks}
    {j : ℕ} {s t : State} {a b : Cmd}

def chooseOne (a b : Cmd) := Cmd.seq (totalProgram a)
  (.seq (.assign 468 (.reg 467)) (.seq (totalProgram b)
    (.write 451 (.reg 451) (.op .le (.reg 468) (.reg 467)))))

def Safe (s t : State) :=
  (∀ i : ℕ, i ≠ 451 → t.arrs i = s.arrs i) ∧
  ∀ i : ℕ, i ≠ 450 → i ≠ 452 → (i < 466 ∨ 468 < i) → t.regs i = s.regs i

theorem tally_fits (fit : Fits w N M) (h : Valid N q) (j) (p) (b) :
    tally q part j p b (related q j) < 2^w := by
  have len : (related q j).length ≤ M :=
    (List.length_filter_le _ _).trans (le_of_eq List.length_finRange)
  have bound := cost_le q part h j p b (related q j)
  unfold Fits at fit
  omega

theorem decide_one (no : Subroutine a C₀ false) (yes : Subroutine b C₁ true)
    (fit : Fits w N M) (input : Inputs s q part N j p) (table : Incidence.Index s N q) :
    ∃ u k, Exec w (chooseOne a b) s u k ∧
      k ≤ (C₀+C₁+62)*(related q j).length+19 ∧ Safe s u ∧
      ∀ x < N, (u.arrs 451)[x]? = some ((setBit p j (vote q part j p)) x).toNat := by
  obtain ⟨v,k,run,tm,same,sum⟩ := tally_spec no fit input table
  let y := v.setReg 468 (v.regs 467)
  have n0 := tally_fits (part:=part) fit input.labels j p false
  have n1 := tally_fits (part:=part) fit input.labels j p true
  have copy : Exec w (.assign 468 (.reg 467)) v y 2 := .assign (eval_reg (by rw [sum];exact n0))
  have inV := input.keep same
  have inY : Inputs y q part N j p :=
    ⟨inV.labels,inV.request,inV.bits,inV.index,inV.partition,inV.low⟩
  have ty : Incidence.Index y N q := table.of_arrs_eq
    (congrFun same.1 _) (congrFun same.1 _) (congrFun same.1 _)
  obtain ⟨z,l,run',tm',saved,total⟩ := tally_spec yes fit inY ty
  have hold : z.regs 468 = tally q part j p false (related q j) :=
    (saved.2 468 (by decide) (by decide) (by decide) (by decide)).trans sum
  have inZ := inY.keep saved
  have idx : (Expr.reg 451).eval w z = some j := by
    have := input.low
    unfold Fits at fit
    simp [inZ.index,show j < 2^w by omega]
  have low : (Expr.reg 468).eval w z = some (tally q part j p false (related q j)) := by
    simp [hold,n0]
  have high : (Expr.reg 467).eval w z = some (tally q part j p true (related q j)) := by
    simp [total,n1]
  have bit : (Expr.op .le (.reg 468) (.reg 467)).eval w z = some (vote q part j p).toNat := by
    rw [eval_op low high]
    unfold Fits at fit
    have one : 1 < 2^w := by omega
    unfold vote
    by_cases h : tally q part j p false (related q j) ≤ tally q part j p true (related q j) <;>
      simp [BinOp.eval,BinOp.raw,h,one]
  have room : j < (z.arrs 451).length := List.getElem?_eq_some_iff.mp (inZ.bits _ input.low) |>.choose
  have write := Exec.write (a:=451) idx bit room
  refine ⟨_,_,run.seq (copy.seq (run'.seq write)),?_,⟨?_,?_⟩,?_⟩
  · simp only [Expr.cost_reg,Expr.cost_op]
    simp only [Nat.add_mul] at tm tm' ⊢
    omega
  · intro i ne
    rw [State.writeArr_arrs_ne _ _ _ ne,saved.1]
    exact congrFun same.1 _
  · intro i x d bound
    change z.regs i = s.regs i
    rw [saved.2 i x d (by omega) (by omega),show y.regs i = v.regs i from
      State.setReg_regs_ne v _ (by omega : i ≠ 468),same.2 i x d (by omega) (by omega)]
  · intro x hx
    rw [State.writeArr_arrs_self]
    by_cases eq : j = x
    · subst x;rw [List.getElem?_set_self room];simp [setBit]
    · rw [List.getElem?_set_ne eq,inZ.bits x hx];simp [setBit,Ne.symm eq]

def schedule (a b : Cmd) := Cmd.seq (.alloc 451 (.reg 30))
  (.seq (.assign 451 (.const 0)) (forUp 451 (.reg 30) (chooseOne a b)))

def Preserve (s t : State) :=
  (∀ i : ℕ, i ≠ 451 → t.arrs i = s.arrs i) ∧
  ∀ i : ℕ, (i < 450 ∨ 452 < i) → (i < 466 ∨ 468 < i) → t.regs i = s.regs i

theorem schedule_spec (no : Subroutine a C₀ false) (yes : Subroutine b C₁ true)
    (fit : Fits w N M) (order : s.regs 30 = N) (choice : s.regs 469 = part.val)
    (valid : Valid N q) (data : ∀ i, Fields s (38*i.val) (q i)) (table : Incidence.Index s N q) :
    ∃ u k, Exec w (schedule a b) s u k ∧
      k ≤ 27*N + (C₀+C₁+62)*(18*M) + 6 ∧ Preserve s u ∧
      ∀ x < N, (u.arrs 451)[x]? = some (prefixBits q part N x).toNat := by
  let Inv (j : ℕ) (t : State) := t.regs 451 = j ∧ Preserve s t ∧
    ∀ x < N, (t.arrs 451)[x]? = some (prefixBits q part j x).toNat
  let fee (j) := (C₀+C₁+62)*(related q j).length+19
  let v := s.setArr 451 (List.replicate N 0)
  let y := v.setReg 451 0
  have lim := fit
  unfold Fits at lim
  have start : Inv 0 y := by
    refine ⟨rfl,⟨fun j h => State.setArr_arrs_ne _ _ h,?_⟩,?_⟩
    · intro i low _
      exact State.setReg_regs_ne v _ (by omega : i ≠ 451)
    · intro i hi;simp [y,v,hi,prefixBits]
  have test (j) (_ : j ≤ N) (t : State) (h : Inv j t) :
      t.regs 451 = j ∧ (Expr.reg 30).eval w t = some N :=
    ⟨h.1,by simp [h.2.1.2 30 (by decide) (by decide),order,show N < 2^w by omega]⟩
  have body : ∀ j < N, ⦃Inv j⦄[w] chooseOne a b
      ⦃fun u => Inv (j+1) (u.setReg 451 (j+1)) ∧ u.regs 451 = j⦄ ≤ fun _ => fee j := by
    rintro j hj z ⟨cur,keep,bits⟩
    have inp : Inputs z q part N j (prefixBits q part j) := by
      refine ⟨valid,?_,bits,cur,(keep.2 _ (by decide) (by decide)).trans choice,hj⟩
      intro i;unfold Fields;rw [keep.1 _ (by decide)];exact data _
    have index : Incidence.Index z N q := table.of_arrs_eq
      (keep.1 _ (by decide)) (keep.1 _ (by decide)) (keep.1 _ (by decide))
    obtain ⟨u,k,run,tm,safe,out⟩ := decide_one no yes fit inp index
    refine ⟨_,_,run,tm,⟨rfl,⟨fun i miss => (safe.1 i miss).trans (keep.1 i miss),?_⟩,out⟩,
      (safe.2 _ (by decide) (by decide) (by decide)).trans cur⟩
    intro i lo hi
    exact (State.setReg_regs_ne _ _ (by omega : i ≠ 451)).trans
      ((safe.2 _ (by omega) (by omega) hi).trans (keep.2 _ lo hi))
  obtain ⟨u,k,run,time,_,pres,out⟩ := Triple.forUp_sum Inv N fee (by omega)
    (by omega) test body _ start
  have num : (Expr.reg 30).eval w s = some N := by simp [order,show N < 2^w by omega]
  have init : Exec w (.alloc 451 (.reg 30)) s v (1+N) := Exec.alloc num
  have zero : Exec w (.assign 451 (.const 0)) v y 2 := exec_setc (by omega)
  refine ⟨u,_,init.seq (zero.seq run),?_,pres,out⟩
  change k ≤ 3 + ∑ j ∈ Finset.range N, (7 + ((C₀+C₁+62)*(related q j).length+19)) at time
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,smul_eq_mul] at time
  have count := visits q valid
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range] at count
  have := Nat.mul_le_mul_left (C₀+C₁+62) count
  omega

#print axioms schedule_spec
end DFlat.Ram.Vote
