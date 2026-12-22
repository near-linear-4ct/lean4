import RamKempeGraph
import GraphMinor.Compute.Parse

/-! Run the existing edge-list parser on a private input array. -/
namespace DFlat.Ram.Physical.KempeGraph
open GraphMinor.Compute

private def inputSwap : Arr ≃ Arr := Equiv.swap inArr 420

def kempeParse : Cmd := relocateCmd (Equiv.refl _) inputSwap (parseGraphProg 421 422 423 424 430)

theorem kempe_parse {w N : Nat} {s : State} {G : SimpleGraph (Fin N)}
    {edges : List (Fin N × Fin N)} {extra : List Nat} (simple : IsSimpleEdgeList G edges)
    (fit : N+2*edges.length+10 < 2^w)
    (input : s.arrs 420 = [N, edges.length] ++ flatEdges edges ++ extra) :
    ∃ t time, Exec w kempeParse s t time ∧ time ≤ 23*N+88*edges.length+27 ∧
      t.regs 430 = N ∧ t.regs 431 = edges.length ∧ IsAdjList G 422 423 424 (edgeNeighbors edges) t ∧
      (t.arrs 424).length = 2*edges.length ∧
      (∀ a : Arr, a ≠ 421 → a ≠ 422 → a ≠ 423 → a ≠ 424 → t.arrs a = s.arrs a) ∧
      t.regs 30 = s.regs 30 ∧ t.regs 37 = s.regs 37 := by
  let σ := inputSwap
  let base := relocateState (Equiv.refl _) σ.symm s
  have inputBase : base.arrs inArr = [N, edges.length] ++ flatEdges edges ++ extra := by
    change s.arrs (σ inArr) = _
    rw [show σ inArr = 420 by decide]
    exact input
  obtain ⟨u,time,run,bound,_,nv,ne,adj,len,_⟩ :=
    Triple.parseGraphProg_spec (w := w) G edges extra 421 422 423 424 430 simple
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) base inputBase
  let t := relocateState (Equiv.refl _) σ u
  have same : relocateState (Equiv.refl _) σ base = s := by
    apply State.ext
    · rfl
    · funext a
      exact congrArg s.arrs (σ.apply_symm_apply a)
  have relocated := relocate_exec (Equiv.refl _) σ run
  rw [same] at relocated
  have start : t.arrs 422 = u.arrs 422 := congrArg u.arrs (show σ.symm 422 = 422 by decide)
  have stop : t.arrs 423 = u.arrs 423 := congrArg u.arrs (show σ.symm 423 = 423 by decide)
  have data : t.arrs 424 = u.arrs 424 := congrArg u.arrs (show σ.symm 424 = 424 by decide)
  have keepReg (r : Reg) (low : r < 430) : t.regs r = s.regs r := by
    change u.regs r = base.regs r
    apply run.regs_eq_of_not_mem_writtenRegs
    have high : ∀ j ∈ (parseGraphProg 421 422 423 424 430).writtenRegs, 430 ≤ j := by decide
    exact fun h => (Nat.not_le_of_lt low) (high r h)
  refine ⟨t,time,relocated,bound,nv,ne,adj.of_arrs_eq start stop data,by rw [data]; exact len,
    ?_,keepReg 30 (by decide),keepReg 37 (by decide)⟩
  intro a deg lo hi entries
  have fixed {j : Arr} (eq : σ j = j) (hne : a ≠ j) : σ.symm a ≠ j :=
    fun h => hne ((σ.symm_apply_eq.mp h).trans eq)
  have untouched : u.arrs (σ.symm a) = base.arrs (σ.symm a) := by
    apply run.arrs_eq_of_not_mem_writtenArrs
    simp [parseGraphProg, parsePass1Body, parsePrefixBody, parsePass2Body, readEdgeEndpoints,
      incArrAt, csrAppend, listAppend, forUp, Cmd.writtenArrs,
      fixed (by decide : σ 421 = 421) deg, fixed (by decide : σ 422 = 422) lo,
      fixed (by decide : σ 423 = 423) hi, fixed (by decide : σ 424 = 424) entries]
  exact untouched.trans (congrArg s.arrs (σ.apply_symm_apply a))

theorem packed_entries_length {N : Nat} {G : SimpleGraph (Fin N)} {edges : List (Fin N × Fin N)}
    (simple : IsSimpleEdgeList G edges) : (DFlat.Ram.entries (edgeNeighbors edges)).length = 2*edges.length := by
  rw [DFlat.Ram.entries, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact sum_length_edgeNeighborsUpTo edges simple.1 edges.length le_rfl

end DFlat.Ram.Physical.KempeGraph
