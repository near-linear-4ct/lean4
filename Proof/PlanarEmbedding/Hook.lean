module

public import RecordTrim
public import GraphMinor.Compute.PlanarityRamSolveMain

/-! Splice the recorder into a successful LR vertex round. The recording
buffers are disjoint from all LR arenas. Rebase only the scratch registers
below 30 in the proof of the solver invariant. -/

@[expose] public section
namespace DFlat.Ram.Undo
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity

variable {N M w : ℕ} {v : ℕ} {s t u : State} {search : Search}
  {r : Array (Option Summary)} {q : Option Summary} {p : List Instruction}

def adjust (s₀ s : State) : State :=
  {s₀ with regs := fun i => if i < 30 then s.regs i else s₀.regs i}

theorem adjusted {s₀ : State} (h : SolveInput N M w search s₀) (s : State) :
    SolveInput N M w search (adjust s₀ s) := by
  refine ⟨h.word,h.searchAt,h.bounded,?_⟩
  intro v hv
  obtain ⟨first,slot,chain⟩ := h.outgoing v hv
  exact ⟨first,slot,chain.of_arrs_eq rfl⟩

theorem recorder (hin : SolveInput N M w search u) (base : Common N M u s)
    (pool : RepAt s N M r q (s.regs 57)) (healthy : Healthy search.edges.size q)
    (cut : s.regs 62 ≤ N+M+1) (count : s.regs 27 = M)
    (st : Stored M p s) (cap : Capacity M s)
    (room : (emit (s.regs 62) q).length+p.length ≤ M) :
    ∃ a k, Exec w recordProg s a k ∧ k ≤ 112*(emit (s.regs 62) q).length+106 ∧
      Stored M (emit (s.regs 62) q ++ p) a ∧ Capacity M a ∧
      Common N M (adjust u a) a ∧ RepAt a N M r q (a.regs 57) ∧
      (∀ j : ℕ, 30 ≤ j → a.regs j = s.regs j) ∧ a.regs 27 = M := by
  have width := hin.word
  obtain ⟨ptr,⟨bs,ns,rep⟩,e,n,arr⟩ := pool
  have cur := rep.1 N (by omega)
  rw [slotOf_self,e] at cur
  have existsRun :
      ∃ a k, Exec w recordProg s a k ∧ k ≤ 112*(emit (s.regs 62) q).length+106 ∧
        Stored M (emit (s.regs 62) q ++ p) a ∧ Capacity M a ∧ sameMem s a := by
    cases q with
    | none =>
      have z : s.regs 57 = 0 := cur.1
      exact ⟨s,_,Exec.ite_false (show (Expr.reg 57).eval w s = some 0 by simp [z]) (Exec.skip s),
        by simp [emit],by simpa [emit] using st,cap,fun _ _ => rfl⟩
    | some t =>
      obtain ⟨ok,sz⟩ := healthy t rfl
      simp only [emit,List.length_reverse] at room ⊢
      exact record_some cur base.2.2.1 (by omega) (by omega) (by omega) (by omega)
        ok (fun b m => Nat.lt_of_lt_of_le (sz b m) hin.edges_le) count rfl st cap room
  obtain ⟨a,k,ex,time,data,space,keep⟩ := existsRun
  have reg := (preserves_solver ex).1
  have frame : Frame s a (fun i _ => 200 ≤ i) := by
    intro i
    constructor
    · by_cases x : i ∈ ({200,201,202} : Finset ℕ)
      · simp only [Finset.mem_insert,Finset.mem_singleton] at x
        rcases x with rfl|rfl|rfl
        · exact space.1.trans cap.1.symm
        · exact space.2.1.trans cap.2.1.symm
        · exact space.2.2.trans cap.2.2.symm
      · have sub : recordProg.writtenArrs ⊆ {200,201,202} := by decide
        exact congrArg List.length (ex.arrs_eq_of_not_mem_writtenArrs (fun h => x (sub h)))
    · intro j no
      rw [keep i (by omega)]
  refine ⟨a,k,ex,time,data,space,?_,?_,reg,?_⟩
  · refine ⟨fun j h => (keep j (by omega)).trans (base.1 j h),?_,?_,base.2.2.2.frame frame⟩
    · intro j hj
      unfold adjust
      dsimp
      split
      · rfl
      · rename_i no
        exact (reg j (Nat.le_of_not_gt no)).trans (base.2.1 j hj)
    · intro j h1 h2 x hx
      rw [keep j (Nat.lt_of_le_of_lt h2 (by decide))] at hx
      exact base.2.2.1 j h1 h2 x hx
  · refine ⟨ptr,⟨bs,ns,?_,?_,rep.2.2⟩,e.trans (reg 57 (by decide)).symm,n,?_⟩
    · intro j h
      apply (rep.1 j h).frame frame
      · intro _
        simp [SummaryCell,Field.array]
      · intro _ _
        simp [BlockCell,Field.array]
      · intro _ _
        simp [NodeCell,Field.array]
    · intro j h
      rw [reg 53 (by decide),reg 54 (by decide),reg 55 (by decide)]
      exact rep.2.1 j h
    · intro j h
      rw [keep _ (by decide)]
      exact arr j h
  · rw [ex.regs_eq_of_not_mem_writtenRegs (by decide)]
    exact count

end DFlat.Ram.Undo
