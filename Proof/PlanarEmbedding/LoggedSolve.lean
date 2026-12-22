module

public import LoggedRound

/-! The recording solver. Initialization and its capacity proof adapted
from GraphMinor.Compute.PlanarityRamSolveMain by MohammadTaghi Hajiaghayi
and Mahdi JafariRaviz, Apache License 2.0 (GraphMinor/LICENSE). The new
loop preserves a log and executes only on the successful LR branch. -/

@[expose] public section
namespace DFlat.Ram.Undo
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity

variable {N M w k : ℕ} {G : SimpleGraph (Fin N)} {search : Search} {s₀ s : State} {results : Array (Option Summary)}
  {p log : List Instruction}

def loggedLoop : Cmd := .while vertexCond round

def Hints (M : ℕ) (G : SimpleGraph (Fin N)) (search : Search) (vs : List ℕ) (t : State) :=
  ∀ v ∈ vs, ∃ q, FitsSlot G search v q ∧ (t.arrs 203)[v]? = some (Flex.hint M q)

theorem loop_spec (hin : SolveInput N M w search s₀)
    (hst : VertexState N M search s₀ k results s)
    (po : ∀ i ∈ search.postorder, i < N)
    (vs : List ℕ) (eq : search.postorder.drop k = vs)
    (nd : vs.Nodup) (memo : (s.arrs 203).length = N)
    (reg : Regular (FitsSlot G search) search (bucketOrder N search.edges) vs results)
    (go : walk search (bucketOrder N search.edges) vs results = some log)
    (book : Book M p s) (room : log.length + p.length ≤ M) :
    ∃ s' t, Exec w loggedLoop s s' t ∧
      t ≤ restPot search (bucketOrder N search.edges) k + arraySum weight results +
        112*log.length + 100*vs.length + 5 ∧ Book M (log ++ p) s' ∧
      Hints M G search vs s' ∧ ∀ v ∉ vs, (s'.arrs 203)[v]? = (s.arrs 203)[v]? := by
  induction vs generalizing s₀ s log p k results with
  | nil =>
    have hk : k = search.postorder.length :=
      by
        have z := congrArg List.length eq
        rw [List.length_drop,List.length_nil] at z
        have := hst.hk
        omega
    have cond := vertexCond_eval hin hst.common hst.flag.le (hst.r52 ▸ hst.hk)
    rw [hst.r52,hk,ite_eq_right (Nat.lt_irrefl _),Nat.mul_zero] at cond
    have l : [] = log := Option.some.inj go
    subst log
    exact ⟨s,_,Exec.while_false cond,by rw [show vertexCond.cost = 5 from rfl]; omega,book,by simp [Hints],fun _ _ => rfl⟩
  | cons v vs ih =>
    have hk : k < search.postorder.length := by
      by_contra! h
      rw [List.drop_eq_nil_of_le h] at eq
      contradiction
    rw [List.drop_eq_getElem_cons hk] at eq
    obtain ⟨h,tail⟩ := List.cons.inj eq
    have hv : v < N := po v (h ▸ List.getElem_mem hk)
    have cond := vertexCond_eval hin hst.common hst.flag.le (by rw [hst.r52]; exact hst.hk)
    rw [hst.flag,hst.r52,ite_eq_left hk,Nat.one_mul] at cond
    rw [walk] at go
    rw [Regular] at reg
    cases out : solveOutgoing search (bucketOrder N search.edges)[v]! results none with
    | none => rw [out] at reg; contradiction
    | some pair =>
      obtain ⟨rs,summary⟩ := pair
      rw [out] at go reg
      let d := cutAt search v
      let next := rs.set! v (trim summary d)
      let batch := emit d summary
      change Healthy search.edges.size summary ∧ FitsSlot G search v (trim summary d) ∧
        Regular (FitsSlot G search) search (bucketOrder N search.edges) vs next at reg
      change (do let rest ← walk search (bucketOrder N search.edges) vs next; pure (rest ++ batch)) =
        some log at go
      cases cont : walk search (bucketOrder N search.edges) vs next with
      | none => rw [cont] at go; contradiction
      | some rest =>
        rw [cont] at go
        have split : rest ++ batch = log := Option.some.inj go
        subst log
        rw [List.length_append] at room
        obtain ⟨t,u,dt,ex,origin,st,b,write,tm⟩ := round_spec hin hst hk v h.symm hv out reg.1 book memo reg.2.1.1
          (by change batch.length + p.length ≤ M;omega)
        obtain ⟨new,sub⟩ := List.nodup_cons.mp nd
        obtain ⟨t',dt',ex',tm',ok,hints,keep⟩ :=
          ih origin st tail sub (by rw [write,List.length_set,memo]) reg.2.2 cont b
            (by rw [List.length_append]; unfold batch d at room;omega)
        refine ⟨_,_,Exec.while_true cond (by decide) ex ex',?_,by simpa [batch,d] using ok,?_,?_⟩
        · rw [List.length_append,List.length_cons,show vertexCond.cost = 5 from rfl]
          unfold batch d
          omega
        · intro i m
          rcases List.mem_cons.mp m with eq|m
          · subst i
            exact ⟨_,reg.2.1,by rw [keep v new,write,List.getElem?_set_self (by rw [memo];exact hv)]⟩
          · exact hints i m
        · intro i m
          simp only [List.mem_cons,not_or] at m
          rw [keep _ m.2,write,List.getElem?_set_ne (Ne.symm m.1)]

def recordedSolver : Cmd := .seq initProg loggedLoop

theorem solver_spec (hin : SolveInput N M w search s)
    (harena : SolverArenasAt N M s) (hnodup : search.postorder.Nodup)
    (hpo : ∀ v ∈ search.postorder, v < N)
    (reg : RegularRun N search (FitsSlot G search)) (scriptEq : script N search = some log)
    (book : Book M [] s) (room : log.length ≤ M) (memo : (s.arrs 203).length = N) :
    ∃ s' t, Exec w recordedSolver s s' t ∧ t ≤ 1000*(N+M+1) ∧ Book M log s' ∧
      Hints M G search search.postorder s' := by
  have hw := hin.word
  have hsearch := hin.searchAt
  -- Clear the arenas.
  obtain ⟨s₁, t₁, hx₁, ht₁, hregs₁, hkeep₁, hzero₁⟩ := zeroProg_spec (w := w) (L := N + M + 1)
    solverArrays s (fun a ha => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
      rw [harena f hf]
      exact solverFields_capacity N M f hf) (by omega)
  have hlenA : solverArrays.length = 13 := rfl
  let s₂ := ((((s₁.setReg 53 1).setReg 54 1).setReg 55 1).setReg 35 1).setReg 52 0
  have hx₂ : Exec w initProg s s₂ (t₁ + (2 + (2 + (2 + (2 + 2))))) :=
    Exec.seq hx₁ (Exec.seq (exec_setc (by omega)) (Exec.seq (exec_setc (by omega))
      (Exec.seq (exec_setc (by omega)) (Exec.seq (exec_setc (by omega)) (exec_setc (by omega))))))
  have harr₂ : s₂.arrs = s₁.arrs := rfl
  have hreg₂ : ∀ r : ℕ, r ≠ 35 → r ≠ 52 → r ≠ 53 → r ≠ 54 → r ≠ 55 → s₂.regs r = s.regs r := by
    intro r h1 h2 h3 h4 h5
    simp [s₂, h1, h2, h3, h4, h5, hregs₁]
  have hres₂ : s₂.arrs Field.result.array = List.replicate N 0 := by
    rw [harr₂, hzero₁ _ (by decide), harena Field.result (by simp [solverFields])]
    rfl
  -- The state before the vertex loop.
  have hc₂ : Common N M s s₂ := by
    refine ⟨fun a ha => ?_, fun r hr => hreg₂ r (by omega) (by omega) (by omega) (by omega)
      (by omega), ?_, ?_⟩
    · rw [harr₂, hkeep₁ a fun h => by have := solverArrays_ge a h; omega]
    · intro a h1 h2 x hx
      rw [harr₂, hzero₁ a (mem_solverArrays a h1 h2)] at hx
      rw [List.eq_of_mem_replicate hx]
      omega
    · intro f hf
      rw [harr₂, hzero₁ _ (List.mem_map_of_mem hf), List.length_replicate]
      exact harena f hf
  obtain ⟨hosz, htot, -⟩ := bucketOrder_facts N search.edges
  have hpoN : search.postorder.length ≤ N := hsearch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hE := hin.edges_le
  have hrest : restEdges search (bucketOrder N search.edges) 0 ≤ M := by
    have := sum_le_arraySum List.length (bucketOrder N search.edges) search.postorder hnodup
      (fun v hv => by rw [hosz]; exact hpo v hv)
    simp only [restEdges, List.drop_zero]
    simp only [totalLength] at htot
    omega
  have hst : VertexState N M search s 0 (Array.replicate N none) s₂ := by
    refine ⟨hc₂, by simp [s₂], by simp [s₂], by omega, by simp, ?_, by simp [s₂], by simp [s₂],
      by simp [s₂], by simp [s₂]; omega, by simp [s₂]; omega, by simp [s₂]; omega⟩
    refine ⟨fun _ => 0, ⟨fun _ => [], fun _ => [], ?_, ?_, ?_⟩, rfl, rfl, ?_⟩
    · intro v hv
      have : slotOf N (Array.replicate N none) none none v = none := by
        unfold slotOf
        by_cases h : v < N
        · simp [h]
        · simp [h]
      rw [this]
      exact ⟨rfl, rfl, rfl⟩
    · intro v hv
      exact ⟨by simp, by simp, by simp [s₂]⟩
    · intro u hu v hv huv
      simp
    · intro v hv
      rw [hres₂]
      simp [hv]
  have book₂ : Book M [] s₂ := by
    apply book.transport
    · exact hx₂.regs_eq_of_not_mem_writtenRegs (by decide +kernel)
    · exact hx₂.regs_eq_of_not_mem_writtenRegs (by decide +kernel)
    all_goals exact hx₂.arrs_eq_of_not_mem_writtenArrs (by decide +kernel)
  have go : walk search (bucketOrder N search.edges) search.postorder
      (Array.replicate N none) = some log := by
    simpa [script,forward_eq] using scriptEq
  have mem₂ : (s₂.arrs 203).length = N := by
    rw [hx₂.arrs_eq_of_not_mem_writtenArrs (by decide +kernel)]
    exact memo
  obtain ⟨u,t,ex,tm,ok,hints,_⟩ := loop_spec hin hst hpo search.postorder (by simp) hnodup mem₂ reg go book₂
    (by simpa using room)
  refine ⟨_,_,hx₂.seq ex,?_,by simpa using ok,hints⟩
  rw [restPot_eq,List.drop_zero] at tm
  have base : arraySum weight (Array.replicate N (none : Option Summary)) = 0 := by
    simp [arraySum,weight]
  rw [base] at tm
  rw [hlenA] at ht₁
  omega

end DFlat.Ram.Undo
