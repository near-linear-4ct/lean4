module

public import RowProof
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity Undo

variable {n : ℕ} [NeZero n] {M w : ℕ} {s : Search} {sign color : Arc n → Color}
    {G : SimpleGraph (Fin n)} {r : Fin n} {a : State} [Routing n]

def makeAll : Cmd :=
  let extra := Expr.op .add spare (.const 2)
  .seq (.alloc 220 extra) (.seq (.alloc 221 extra)
    (.seq (.assign 84 (.const 0)) (forUp 84 sizeN makeRow)))

def CorrectRows (s : Search) (sign : Arc n → Color) (r : Fin n) (i : ℕ) (o : Links) :=
  ∀ v : Fin n, v.val < i → ∀ x ∈ row s sign r v,
    o x = Token.id ((row s sign r v).formPerm x)

theorem total_rows (d : TreeData G s sign color r) :
    (∑ v : Fin n, (row s sign r v).length) = 2*Nat.card G.edgeSet := by
  have h := entries_length (signed_rows d.facts.dfs d.good)
  rw [entries,List.length_flatten,List.map_ofFn,List.sum_ofFn] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro v _
  simp only [Function.comp_apply,List.length_map,← (row_spec d v).2]

theorem makeAll_spec (E : Engine w M G s sign r a) (d : TreeData G s sign color r) :
    ∃ u k, Exec w makeAll a u k ∧ k ≤ 64*(2*Nat.card G.edgeSet)+10*M+71*n+20 ∧
      sameData u a ∧ ∃ o, Stores M o u ∧ CorrectRows s sign r n o := by
  let I := fun i (u : State) => sameData u a ∧ u.regs 84 = i ∧
    ∃ o, Stores M o u ∧ Fits M o ∧ CorrectRows s sign r i o
  let len := fun i => (row s sign r (Fin.ofNat n i)).length
  let fee := fun i => 64*len i + 6*(ids n s i).length + 64
  have hw := E.high
  have lim := E.limit
  have fit := E.word
  have loop := Triple.forUp_sum I n fee (r_i := 84) (hi := sizeN) (body := makeRow)
    (show 1 < 2^w by omega) (show n < 2^w by omega)
    (by
      intro i _ z h
      obtain ⟨m,ctx,data⟩ := E.source
      rw [sizeN,Expr.eval,h.1 _ (by decide),data.mem _ (by decide),ctx.data.N]
      exact ⟨h.2.1,checkWord_of_lt (by omega)⟩)
  have step : ∀ i < n,
      ⦃I i⦄[w] makeRow ⦃fun z => I (i+1) (z.setReg 84 (i+1)) ∧ z.regs 84 = i⦄ ≤ fun _ => fee i := by
    rintro i hi z ⟨same,t,o,store,ok,doneRows⟩
    let v : Fin n := ⟨i,hi⟩
    obtain ⟨u,k,run,time,new,ok',mem,reg⟩ := makeRow_spec E d v same store ok t
    have eq : Fin.ofNat n i = v := Fin.ext (Nat.mod_eq_of_lt hi)
    have outside (y : Fin n) (x : Token) (hx : x ∈ row s sign r y) : x ≠ dummy M := by
      have z := Nat.lt_of_lt_of_le ((row_spec d y).1 x hx).1 lim
      exact fun e => Nat.ne_of_lt z (congrArg Prod.fst e)
    refine ⟨_,_,run,?_,⟨mem,rfl,_,⟨new.rot,new.face,new.cells⟩,ok',?_⟩,reg⟩
    · simp only [fee,len,eq]
      rw [RowsAt,(row_perm n s sign v).length_eq] at time
      exact time
    · intro y hy x hx
      by_cases yv : y=v
      · subst y
        exact closedCycle _ (row_unique d v) (fun m => outside v _ m rfl) _ hx
      · have no : x ∉ row s sign r v := fun m => yv (different_rows d x hx m)
        rw [close_other _ (outside y x hx) no]
        exact doneRows y (by
          have : y.val ≠ i := fun h => yv (Fin.ext h)
          omega) x hx
  have extraEval (z) (mem : sameData z a) :
      (Expr.op .add spare (.const 2)).eval w z = some (2*M+2) :=
    (eval_op (evalSpare E mem) (eval_const (by omega))).trans (binop_add fit)
  let b := a.setArr 220 (List.replicate (2*M+2) 0)
  let c := b.setArr 221 (List.replicate (2*M+2) 0)
  have mb : sameData b a := fun i hi => State.setArr_arrs_ne _ _ (Nat.ne_of_lt hi)
  have mc : sameData c a := fun i hi =>
    (State.setArr_arrs_ne _ _ (Nat.ne_of_lt (Nat.lt_trans hi (by decide : 220 < 221)))).trans (mb _ hi)
  have init : I 0 (c.setReg 84 0) := by
    refine ⟨mc,rfl,fun _ => 0,⟨by simp [c,b],by simp [c],?_⟩,fun _ => by simp,
      fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    intro x hx
    have h := Token.id_lt hx
    have h' := Token.id_lt (show (Token.rev x).1 ≤ M from hx)
    simp [c,b,h,h']
  obtain ⟨u,k,run,tm,mem,_,o,cells,_,good⟩ := loop step _ init
  have alloc := (Exec.alloc (a := 220) (extraEval a (fun _ _ => rfl))).seq
    ((Exec.alloc (a := 221) (extraEval b mb)).seq ((exec_setc
      (s := c) (dst := 84) (show 0 < 2^w by omega)).seq run))
  refine ⟨_,_,alloc,?_,mem,o,cells,good⟩
  have sum : ∑ i ∈ Finset.range n, len i = 2*Nat.card G.edgeSet := by
    rw [Finset.sum_range,← total_rows d]
    apply Finset.sum_congr rfl
    intro v _
    simp [len]
  have bnd := total_ids n s
  simp only [sizeN,spare,sizeM,Expr.cost_op,Expr.cost_len,Expr.cost_const,fee,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,
    ← Finset.mul_sum,sum] at tm ⊢
  omega

end DFlat.Ram.Flex
