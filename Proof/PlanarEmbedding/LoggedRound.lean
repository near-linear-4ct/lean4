module

public import Hook
public import Representative

/-! Vertex preparation and potential accounting adapted from
GraphMinor.Compute.PlanarityRamSolveVertex, MohammadTaghi Hajiaghayi
and Mahdi JafariRaviz, Apache License 2.0 (GraphMinor/LICENSE).
Modified for successful runs: use the depth-minus-one threshold,
record the disappearing nodes, and carry the reverse stack. -/

@[expose] public section
namespace DFlat.Ram.Undo
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity Flex

def setup : Cmd :=
  .seq (.assign 56 (.read Field.postorder.array (.reg 52)))
    (.seq (.assign 57 (.const 0))
      (.seq (.assign 58 (.read Field.outgoingFirst.array (.reg 56))) edgeLoopProg))

def threshold : Expr := .op .sub (.read Field.depth.array (.reg 56)) (.const 2)

def round : Cmd :=
  .seq setup (.seq (.assign 62 threshold) (.seq recordProg (.seq trimProg (.seq peek storeProg))))

def cutAt (s : Search) (v : ℕ) := (s.depth[v]?.join).getD 0 - 1

variable {N M w k : ℕ} {search : Search} {s₀ s : State} {results : Array (Option Summary)}
  {rs : Array (Option Summary)} {summary : Option Summary} {p : List Instruction}

def Book (M : ℕ) (p : List Instruction) (s : State) :=
  s.regs 27 = M ∧ Capacity M s ∧ Stored M p s

theorem Book.transport {t : State} (a : Book M p s)
    (r : t.regs 27 = s.regs 27) (q : t.regs 28 = s.regs 28)
    (h : t.arrs 200 = s.arrs 200) (j : t.arrs 201 = s.arrs 201)
    (l : t.arrs 202 = s.arrs 202) : Book M p t := by
  simpa only [Book,Capacity,Stored,r,q,h,j,l] using a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
theorem book_setup {t : State} {cost : ℕ} (exec : Exec w setup s t cost)
    (book : Book M p s) : Book M p t := by
  apply book.transport
  · exact exec.regs_eq_of_not_mem_writtenRegs (by decide +kernel)
  · exact exec.regs_eq_of_not_mem_writtenRegs (by decide +kernel)
  all_goals exact exec.arrs_eq_of_not_mem_writtenArrs (by decide +kernel)

theorem book_finish {t : State} {cost : ℕ} (exec : Exec w (.seq trimProg (.seq peek storeProg)) s t cost)
    (book : Book M p s) : Book M p t := by
  apply book.transport
  · exact exec.regs_eq_of_not_mem_writtenRegs (by decide +kernel)
  · exact exec.regs_eq_of_not_mem_writtenRegs (by decide +kernel)
  all_goals exact exec.arrs_eq_of_not_mem_writtenArrs (by decide +kernel)

private theorem extra {cur : Option Summary} (common : Common N M s₀ s)
    (rep : RepAt s N M results cur (s.regs 57)) (a b : ℕ)
    :
    Common N M s₀ (s.writeArr 203 a b) ∧ RepAt (s.writeArr 203 a b) N M results cur (s.regs 57) := by
  have frame := Frame.writeArr s 203 a b
  obtain ⟨ptr,⟨bs,ns,pool⟩,eq,n,arr⟩ := rep
  refine ⟨⟨?_,common.2.1,?_,common.2.2.2.frame frame⟩,
    ptr,⟨bs,ns,?_,pool.2⟩,eq,n,?_⟩
  · intro j h
    exact (frame.arr_eq (a := j) (fun _ e => by have := e.1;omega)).trans (common.1 _ h)
  · intro j x y u m
    rw [frame.arr_eq (a := j) (fun _ e => Nat.ne_of_lt (Nat.lt_of_le_of_lt y (by decide : 62 < 203)) e.1)] at m
    exact common.2.2.1 _ x y u m
  · intro j h
    apply (pool.1 j h).frame frame
    · intro _
      simp [SummaryCell,Field.array]
    · intro _ _
      simp [BlockCell,Field.array]
    · intro _ _
      simp [NodeCell,Field.array]
  · intro j h
    simp only [State.writeArr_arrs_ne _ _ _ (show Field.result.array ≠ 203 by decide)]
    exact arr j h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem keptMemo {t : State} {cost : ℕ}
    (ex : Exec w (.seq setup (.seq (.assign 62 threshold) (.seq recordProg trimProg))) s t cost) :
    t.arrs 203 = s.arrs 203 := ex.arrs_eq_of_not_mem_writtenArrs (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem round_spec (hin : SolveInput N M w search s₀)
    (hst : VertexState N M search s₀ k results s)
    (hk : k < search.postorder.length) (v : ℕ) (hvdef : v = search.postorder[k]) (hv : v < N)
    (hout : solveOutgoing search (bucketOrder N search.edges)[v]! results none =
      some (rs,summary))
    (healthy : Healthy search.edges.size summary) (book : Book M p s)
    (memo : (s.arrs 203).length = N)
    (post : ∀ a, trim summary (cutAt search v) = some a → a.Valid)
    (room : (emit (cutAt search v) summary).length + p.length ≤ M) :
    ∃ t t₀ cost, Exec w round s t cost ∧ SolveInput N M w search t₀ ∧
      VertexState N M search t₀ (k+1) (rs.set! v (trim summary (cutAt search v))) t ∧
      Book M (emit (cutAt search v) summary ++ p) t ∧
      t.arrs 203 = (s.arrs 203).set v (hint M (trim summary (cutAt search v))) ∧
      cost + 5 + (restPot search (bucketOrder N search.edges) (k+1) +
        arraySum weight (rs.set! v (trim summary (cutAt search v)))) ≤
      restPot search (bucketOrder N search.edges) k + arraySum weight results +
        112*(emit (cutAt search v) summary).length + 100 := by
  have hw := hin.word
  have hc := hst.common
  obtain ⟨hosz, -, hoedges⟩ := bucketOrder_facts N search.edges
  have hE := hin.edges_le
  have hE := hin.edges_le
  have hlen : search.postorder.length ≤ N := hin.searchAt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Start the vertex.
  let s₁ := s.setReg 56 v
  have hx₁ : Exec w (.assign 56 (.read Field.postorder.array (.reg 52))) s s₁ 3 :=
    exec_ld (by rw [hst.r52]; omega) (by rw [hst.r52,hvdef]; exact postorder_read hin hc hk)
      (by omega)
  let s₂ := s₁.setReg 57 0
  have hx₂ : Exec w (.assign 57 (.const 0)) s₁ s₂ 2 := exec_setc (by omega)
  obtain ⟨first, hfirst, hchain⟩ := hin.outgoing v hv
  have hes : ∀ i ∈ (bucketOrder N search.edges)[v]!, i < search.edges.size := by
    intro i hi
    refine hoedges _ ?_ i hi
    rw [getElem!_pos (bucketOrder N search.edges) v (by omega)]
    exact Array.getElem_mem_toList _
  have hfw : first ≤ search.edges.size := hchain.ptr_le hes
  let s₃ := s₂.setReg 58 first
  have hx₃ : Exec w (.assign 58 (.read Field.outgoingFirst.array (.reg 56))) s₂ s₃ 3 :=
    exec_ld (by simp [s₂, s₁]; omega)
      (by simp only [s₂, s₁, State.setReg_regs_self, State.setReg_regs_ne _ _ (show 56 ≠ 57 by decide)]
          rw [← hc.1 _ (by simp [Field.array])] at hfirst; exact hfirst) (by omega)
  have hc₃ : Common N M s₀ s₃ := ((hc.setReg (by omega) _).setReg (by omega) _).setReg (by omega) _
  have hrc := restEdges_cons search (bucketOrder N search.edges) hk
  rw [← hvdef] at hrc
  have hb53 := hst.budget53
  have hb54 := hst.budget54
  have hb55 := hst.budget55
  have hpos53 := hst.pos53
  have hpos54 := hst.pos54
  have hpos55 := hst.pos55
  have h53₃ : s₃.regs 53 = s.regs 53 := by simp [s₃, s₂, s₁]
  have h54₃ : s₃.regs 54 = s.regs 54 := by simp [s₃, s₂, s₁]
  have h55₃ : s₃.regs 55 = s.regs 55 := by simp [s₃, s₂, s₁]
  have hes₃ : EdgeState N M search s₀ (restEdges search (bucketOrder N search.edges) (k + 1)) k v (bucketOrder N search.edges)[v]!
      results none s₃ := by
    refine ⟨hc₃, by simp [s₃, s₂, s₁, hst.flag], by simp [s₃, s₂, s₁, hst.r52],
      by simp [s₃, s₂, s₁], ?_, hes, hst.size, ?_, by omega, by omega, by omega,
      by omega, by omega, by omega⟩
    · rw [show s₃.regs 58 = first by simp [s₃]]
      exact hchain.of_arrs_eq ((hc₃.1 _ (by simp [Field.array])))
    · rw [show s₃.regs 57 = 0 by simp [s₃, s₂]]
      exact ((hst.rep.setReg ⟨by decide, by decide, by decide⟩ _).setReg
        ⟨by decide, by decide, by decide⟩ _).setReg ⟨by decide, by decide, by decide⟩ _
  -- The edge loop.
  obtain ⟨s₄, t₄, hx₄, hm⟩ := edgeLoop_spec hin hes₃
  have hrp := restPot_cons search (bucketOrder N search.edges) hk
  rw [← hvdef] at hrp
  rw [hout] at hm
  obtain ⟨hst₄,ht₄⟩ := hm
  have start : Exec w setup s s₄ (3+(2+(3+t₄))) := hx₁.seq (hx₂.seq (hx₃.seq hx₄))
  have book₄ := book_setup start book
  let d := cutAt search v
  let sD := s₄.setReg 62 d
  have lim : optionWord (search.depth[v]?.join) ≤ N := by
    cases e : search.depth[v]?.join with
    | none => simp [optionWord]
    | some j => exact hin.bounded.2.2.2.1 ⟨v,hv⟩ j e
  have deq : optionWord (search.depth[v]?.join) - 2 = d := by
    unfold d cutAt
    cases search.depth[v]?.join <;> simp [optionWord]
  have set : Exec w (.assign 62 threshold) s₄ sD 5 := by
    have read : (Expr.read Field.depth.array (.reg 56)).eval w s₄ =
        some (optionWord (search.depth[v]?.join)) := eval_read
      (eval_reg (by rw [hst₄.r56];omega)) (by rw [hst₄.r56];exact depth_read hin hst₄.common hv)
        (by omega)
    apply Exec.assign
    rw [threshold,eval_op read (eval_const (show 2 < 2^w by omega))]
    simp [BinOp.eval,BinOp.raw,deq,checkWord_of_lt (by omega : d < 2^w)]
  have cut : sD.regs 62 = d := by simp [sD]
  have repD : RepAt sD N M rs summary (sD.regs 57) := by
    simp only [sD,State.setReg_regs_ne _ _ (show 57 ≠ 62 by decide)]
    exact hst₄.rep.setReg ⟨by decide,by decide,by decide⟩ _
  have logD : Book M p sD := by simpa [Book,Stored,Capacity,sD] using book₄
  obtain ⟨t,c,recEx,fee,st,cap,common,rep,regs,limit⟩ :=
    recorder hin (hst₄.common.setReg (.inr (show 52 ≤ 62 by decide)) d) repD healthy
      (show sD.regs 62 ≤ N+M+1 by rw [cut];omega) logD.1 logD.2.2 logD.2.1
      (by rw [cut]; exact room)
  have orig := adjusted hin t
  have tcut : t.regs 62 = d := (regs 62 (by decide)).trans cut
  rw [cut] at fee st
  obtain ⟨s₅,t₅,hx₅,hc₅,hrep₅,hr₅,ht₅⟩ :=
    trimStep orig common rep (by rw [tcut];omega)
  rw [tcut] at hrep₅ ht₅
  have kept (j : ℕ) (hj : 30 ≤ j) (ne : j ≠ 62) : t.regs j = s₄.regs j := by
    rw [regs j hj]; simp [ne]
  have h52₅ : s₅.regs 52 = k := by
    rw [hr₅ 52 (by decide) (by omega),kept 52 (by decide) (by decide),hst₄.r52]
  have h56₅ : s₅.regs 56 = v := by
    rw [hr₅ 56 (by decide) (by omega),kept 56 (by decide) (by decide),hst₄.r56]
  have memo₅ := keptMemo (start.seq (set.seq (recEx.seq hx₅)))
  have slot : s₅.regs 56 < (s₅.arrs 203).length := by rw [h56₅,memo₅,memo];exact hv
  obtain ⟨hintTime,hintStep,hintLimit⟩ := peek_spec (w := w) hrep₅ post hc₅.2.2.1
    (by omega) (by omega) (by omega)
    (by rw [hr₅ 27 (by decide) (by omega),limit]) slot (by omega)
  obtain ⟨hcM,repM⟩ := extra hc₅ hrep₅ _ (hint M (trim summary d))
  obtain ⟨s₆,hx₆,hc₆,hrep₆,h52₆,hr₆⟩ :=
    storeStep orig hcM repM hst₄.size h56₅ hv (by simp;omega)
  simp only [State.writeArr_regs] at h52₆ hr₆
  have e6 : ∀ j : ℕ, j = 35 ∨ j = 53 ∨ j = 54 ∨ j = 55 → s₆.regs j = s₄.regs j := by
    intro j hj
    rw [hr₆ j (by omega),hr₅ j (by omega) (by omega),kept j (by omega) (by omega)]
  have hb53' := hst₄.budget53
  have hb54' := hst₄.budget54
  have hb55' := hst₄.budget55
  have hp53 := hst₄.pos53
  have hp54 := hst₄.pos54
  have hp55 := hst₄.pos55
  simp only [List.length_nil, Nat.add_zero] at hb53' hb54' hb55'
  have g53 := e6 53 (by omega)
  have g54 := e6 54 (by omega)
  have g55 := e6 55 (by omega)
  refine ⟨_,_,_,start.seq (set.seq (recEx.seq (hx₅.seq (hintStep.seq hx₆)))),orig,
      ⟨hc₆,by rw [e6 35 (by omega)]; exact hst₄.flag,by rw [h52₆,h52₅],hk,by simp [hst₄.size],
        hrep₆,by omega,by omega,by omega,by omega,by omega,by omega⟩,
      book_finish (hx₅.seq (hintStep.seq hx₆)) ⟨limit,cap,st⟩,?_,?_⟩
  · rw [hx₆.arrs_eq_of_not_mem_writtenArrs (by decide),State.writeArr_arrs_self,memo₅,h56₅]
  have hset := arraySum_set weight rs v (trim summary d) (by rw [hst₄.size]; exact hv)
  unfold d at fee ht₅ hset
  omega

end DFlat.Ram.Undo
