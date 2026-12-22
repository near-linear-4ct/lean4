import RamPattern

/-! The catalogue selector in register 480 chooses one of finitely many
fixed-size request emitters. Every comparison reads the original state. -/
namespace DFlat.Ram.Pattern
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Simultaneous
open Simultaneous.FirstPattern

private def dispatchOn {K : ℕ} (branch : Fin K → Cmd) : List (Fin K) → Cmd
  | [] => .skip
  | j::js => .ite (.op .eq (.reg 480) (.const j.val)) (branch j) (dispatchOn branch js)

private theorem dispatchOn_exec {K w time : ℕ} {branch : Fin K → Cmd} {s u : State}
    {i : Fin K} {indices : List (Fin K)}
    (member : i ∈ indices) (selected : s.regs 480 = i.val) (fit : K < 2^w)
    (run : Exec w (branch i) s u time) :
    ∃ cost, Exec w (dispatchOn branch indices) s u cost ∧ cost ≤ 3*indices.length+time := by
  have good : 1 < 2^w := by have := i.isLt; omega
  have id : (Expr.reg 480).eval w s = some i.val := by
    simp [selected,i.isLt.trans fit]
  induction indices with
  | nil => simp at member
  | cons j js ih =>
    have test : (Expr.op .eq (.reg 480) (.const j.val)).eval w s =
        some (if i = j then 1 else 0) := by
      have eq := (eval_op (bop:=.eq) id (eval_const (j.isLt.trans fit))).trans (binop_eq good)
      simpa only [Fin.ext_iff] using eq
    by_cases same : i = j
    · subst j
      rw [ite_eq_left rfl] at test
      refine ⟨_,Exec.ite_true test (by decide) run,?_⟩
      change 3+time ≤ 3*(js.length+1)+time
      omega
    · rw [ite_eq_right same] at test
      obtain ⟨k,tail,cost⟩ := ih ((List.mem_cons.mp member).resolve_left same)
      refine ⟨_,Exec.ite_false test tail,?_⟩
      change 3+k ≤ 3*(js.length+1)+time
      omega

/-- One constant-time command for a fixed catalogue. Register 480 supplies
the test index, and its value is preserved along with the other registers. -/
theorem ram_dispatch {K : ℕ} (k : Fin K → ℕ) (short : ∀ i, k i ≤ 18)
    (tests : Fin K → List Outside.Color → Bool) :
    ∃ A L C : ℕ, ∀ a : Arr, A ≤ a → ∃ cmd : Cmd,
      ∀ {n : ℕ} {H : Fin n → Fin n → Prop} {c : Fin n → Outside.Color}
        (i : Fin K) (T : Tags H c) (border : List (Fin n)) (_size : border.length = k i)
        (w : ℕ) (s : State),
        s.regs 480 = i.val → K < 2^w → 38 < 2^w → L < 2^w →
        (∀ j < k i, (s.arrs 460)[j]? = some ((border.map c)[j]?.getD 0).val) →
        (∀ t j, j < k i → (s.arrs (labelArray t))[j]? = some ((labelsOn T border t)[j]?.getD 0)) →
        (∀ t x, x ∈ labelsOn T border t → x < 2^w) →
        (∃ d, Outside.Kempe H c d ∧ tests i (border.map d) = true) →
        ∃ u time q, Exec w cmd s u time ∧ time ≤ C ∧ u.arrs a = encode q ∧
          (u.arrs a).length = 38 ∧ FieldsAt a u 0 q ∧
          FirstPattern.request T border (tests i) = some q ∧
          q.scope = tagsOn T border q.partition ∧ q.scope.length ≤ 18 ∧
          passes T border (tests i) q = true ∧ u.regs = s.regs ∧
          ∀ j, j ≠ a → u.arrs j = s.arrs j := by
  classical
  choose A L C get using fun i => ram_request (k i) (short i) (tests i)
  let output := Finset.univ.sup A
  let width := Finset.univ.sup L
  let cost := Finset.univ.sup C
  refine ⟨output,width,3*K+cost,fun a room => ?_⟩
  have fitsOutput (i : Fin K) : A i ≤ a :=
    (Finset.le_sup (f:=A) (Finset.mem_univ i)).trans room
  choose branch exec using fun i => get i a (fitsOutput i)
  refine ⟨dispatchOn branch (List.finRange K),?_⟩
  intro n H c i T border size w s selected count big fit colors labels words can
  have fitsWidth : L i < 2^w := (Finset.le_sup (f:=L) (Finset.mem_univ i)).trans_lt fit
  obtain ⟨u,time,q,run,tm,out,len,fields,req,scope,bound,passes,regs,keep⟩ :=
    exec i T border size w s big fitsWidth colors labels words can
  obtain ⟨steps,dispatched,dt⟩ := dispatchOn_exec (List.mem_finRange i) selected count run
  have le : time ≤ cost := tm.trans (Finset.le_sup (f:=C) (Finset.mem_univ i))
  rw [List.length_finRange] at dt
  exact ⟨u,steps,q,dispatched,by omega,out,len,fields,req,scope,bound,passes,regs,keep⟩

end DFlat.Ram.Pattern
