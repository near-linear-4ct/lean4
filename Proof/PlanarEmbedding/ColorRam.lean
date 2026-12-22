module

public import LoggedSolve
public import Recovered
public import DecodeRam
public import GraphMinor.Compute.PlanarityRam
import GraphMinor.Compute.PlanarityRamWord

/-! End-to-end LR side assignment in the word RAM, using the DFS
and bucket phases of GraphMinor.Compute.PlanarityRam. The output
is one bit for each oriented search record; bits of tree edges are
irrelevant to the recovered back-edge coloring. -/

@[expose] public section
namespace DFlat.Ram
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity
open Undo

def prepareLog : Cmd := .seq (.seq (.assign 27 (.reg 36)) allocLog) (.alloc 203 (.len Field.depth.array))

private theorem prepareLog_spec {N M w : ℕ} {s : State} {search : Search}
    (hin : SolveInput N M w search s) (harena : SolverArenasAt N M s) (size : s.regs 36 = M) :
    ∃ s' t, Exec w prepareLog s s' t ∧ t = 3*M+7 + (1+N) ∧
      SolveInput N M w search s' ∧ SolverArenasAt N M s' ∧ Book M [] s' ∧ (s'.arrs 203).length = N := by
  have := hin.word
  have setup := Exec.assign (r := 27) (show (Expr.reg 36).eval w s = some M by
    simp [size,show M < 2^w by omega])
  obtain ⟨u,t,ex,tm,cap,st,mc⟩ := allocLog_spec (M := M) (w := w) (s := s.setReg 27 M)
    (by omega) (by simp)
  have set := setup.seq ex
  have L : (u.arrs Field.depth.array).length = N := by
    rw [set.arrs_eq_of_not_mem_writtenArrs (by decide)]
    exact hin.searchAt.2.2.2.2.2.1.1
  have resize := Exec.alloc (a := 203)
    (show (Expr.len Field.depth.array).eval w u = some N by simp [L,show N < 2^w by omega])
  have e := set.seq resize
  have mem (j : ℕ) (h : j < 200) : u.arrs j = s.arrs j := by
    apply set.arrs_eq_of_not_mem_writtenArrs
    have sub : (Cmd.seq (.assign 27 (.reg 36)) allocLog).writtenArrs ⊆ {200,201,202} := by decide
    intro m
    have t := sub m
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    rcases t with rfl|rfl|rfl <;> contradiction
  let t := u.setArr 203 (List.replicate N 0)
  have fields (f : Field) : t.arrs f.array = s.arrs f.array := by
    have lt : f.array < 200 := by cases f <;> decide
    exact (State.setArr_arrs_ne _ _ (Nat.ne_of_lt (Nat.lt_trans lt (by decide : 200 < 203)))).trans
      (mem _ lt)
  refine ⟨t,_,e,by simp;omega,⟨hin.word,?_,hin.bounded,?_⟩,?_,?_,by simp [t]⟩
  · simpa only [SearchAt,PrefixAt,fields,show t.regs 37 = s.regs 37 from e.regs_eq_of_not_mem_writtenRegs (by decide),
      show t.regs 39 = s.regs 39 from e.regs_eq_of_not_mem_writtenRegs (by decide)] using hin.searchAt
  · intro v hv
    obtain ⟨ptr,h,chain⟩ := hin.outgoing v hv
    exact ⟨ptr,by rw [fields];exact h,chain.of_arrs_eq (fields _)⟩
  · intro f hf
    rw [fields]
    exact harena _ hf
  · exact Book.transport (s := u) ⟨mc,cap,st⟩ rfl rfl (by simp [t]) (by simp [t]) (by simp [t])

def recoverProgram : Cmd :=
  .seq unpack (.seq depthFirstSearchProg (.seq bucketSortProg
    (.seq (allocateFields solverFields) (.seq prepareLog (.seq recordedSolver play)))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem preservesSearch {N M w steps : ℕ} {s t : State} {search : Search}
    (run : Exec w (.seq recordedSolver play) s t steps)
    (old : SearchAt N M s search)
    (out : OutgoingAt N s (bucketOrder N search.edges)) :
    SearchAt N M t search ∧ OutgoingAt N t (bucketOrder N search.edges) := by
  have fields (f : Field) (lt : f.array < 50) : t.arrs f.array = s.arrs f.array := by
    apply run.arrs_eq_of_not_mem_writtenArrs
    have mask : (Cmd.seq recordedSolver play).writtenArrs ⊆
        {1,50,51,52,53,54,55,56,57,58,59,60,61,62,200,201,202,203} := by decide +kernel
    intro h
    have bad := mask h
    cases f <;> simp [Field.array] at lt bad
  constructor
  · simpa only [SearchAt,PrefixAt,fields .depth (by decide),fields .parent (by decide),
      fields .parentEdge (by decide),fields .tail (by decide),fields .head (by decide),
      fields .tree (by decide),fields .low (by decide),fields .low2 (by decide),
      fields .key (by decide),fields .postorder (by decide),
      run.regs_eq_of_not_mem_writtenRegs (r := 37) (by decide +kernel),
      run.regs_eq_of_not_mem_writtenRegs (r := 39) (by decide +kernel)] using old
  · intro v hv
    obtain ⟨ptr,h,chain⟩ := out v hv
    exact ⟨ptr,by rw [fields _ (by decide)];exact h,chain.of_arrs_eq (fields _ (by decide))⟩

set_option maxHeartbeats 1500000 in
/-- Start with only the CSR array. In linear time output the back-edge
assignment matching the DFS records and satisfying both constraints.
The list of records and the reconstructed coloring in the conclusion
are mathematical witnesses, not program inputs. -/
theorem recoverWithHints_spec {N : ℕ} {G : SimpleGraph (Fin N)} {x : List ℕ}
    (h : CSR G x) (plane : Planar G) (w : ℕ) (hw : wordSize 42 N ≤ w)
    (s : State) (input : s.arrs inArr = x) :
    ∃ t steps, Exec w recoverProgram s t steps ∧ steps ≤ 14000*(N+1) ∧
      ∃ (search : Search) (color : Coloring N),
        depthFirstSearch (List.ofFn (rowView N x)).toArray = some search ∧
        SearchAt N (2*Nat.card G.edgeSet) t search ∧
        OutgoingAt N t (bucketOrder N search.edges) ∧
        SearchBounded N search ∧ (t.arrs outArr).length = 2*Nat.card G.edgeSet+1 ∧
        Hints (2*Nat.card G.edgeSet) G search search.postorder t ∧
        (t.arrs outArr)[2*Nat.card G.edgeSet]? = some 0 ∧
        Signed G (search.forest N) color ∧
        ∀ i, i < search.edges.size → ∀ u v : Fin N,
          search.edges[i]!.source = u.val → search.edges[i]!.target = v.val →
          (t.arrs outArr)[i]? = some (bit (color (u,v))) := by
  classical
  have sparse := planar_sparse plane
  have m : G.edgeFinset.card = Nat.card G.edgeSet := by
    rw [G.edgeFinset_card,Nat.card_eq_fintype_card]
  have bound : G.edgeFinset.card ≤ 3*N := by rw [m];exact sparse
  have size := Nat.le_trans (planar_width (k := 14) bound) hw
  have two := Nat.le_trans (wordSize_mono_left (by decide : 2 ≤ 42) N) hw
  obtain ⟨r,valid,rfl⟩ := h
  have csr : CSR G (encode r) := ⟨r,valid,rfl⟩
  obtain ⟨u,k,unpacked,fee,_,a,b,data,hN⟩ := unpack_spec valid two s input
  have hadj := split_arrays valid a b data
  let M := totalAdjEntries r
  have hM : M = 2 * G.edgeFinset.card := totalAdjEntries_eq_two_mul_card_edgeFinset valid
  obtain ⟨hwordDFS,hword,hwordSolver⟩ := assembly_word_bounds 4 G.edgeFinset.card N M w hM size
  have small : (u.arrs 32).length < 2^w := by rw [data,entries_length valid];omega
  obtain ⟨search,s1,t1,hsearch,hx1,ht1,hs1,hb,hm,hpost,_,hpo,_,hN1,hM1⟩ :=
    depthFirstSearchProg_refines N G r w u hwordDFS hadj small hN
  obtain ⟨s2,t2,hx2,ht2,hs2,hout⟩ :=
    bucketSortProg_refines search s1 hs1 hb hm hN1 hM1 hword
  have hdr := bucketSortProg_headers hx2
  obtain ⟨hx3,ht3⟩ := allocateSolver_exec N M w s2 (hdr.1.trans hN1) (hdr.2.trans hM1) hword
  let s3 := allocatedState N M solverFields s2
  have init : SolveInput N M w search s3 :=
    ⟨hwordSolver,hs2.allocate_solver,hb,hout.allocate_solver⟩
  have count : s3.regs 36 = M := ((allocatedState_preserves N M solverFields s2).1 36).trans
    (hdr.2.trans hM1)
  obtain ⟨s4,t4,hx4,ht4,h4,ar,book,memo⟩ :=
    prepareLog_spec init (allocatedSolver_arenasAt N M s2) count
  have rr : rowView N (encode r) = r := funext (row_read r)
  have dfs : depthFirstSearch (List.ofFn (rowView N (encode r))).toArray = some search := by
    rw [rr];exact hsearch
  obtain ⟨p,log,safe0,_,len,_,_,regular,color,agree,signed⟩ := csr.recover plane dfs
  have max : p.length ≤ M := Nat.le_trans len init.edges_le
  obtain ⟨s5,t5,hx5,ht5,b5,hints⟩ := solver_spec h4 ar hpost hpo regular log book max memo
  have rng : safe M p := by
    intro ins mi
    obtain ⟨idx,j⟩ := safe0 ins mi
    exact ⟨Nat.lt_of_lt_of_le idx init.edges_le,
      fun k e eq => Nat.lt_of_lt_of_le (j k e eq) init.edges_le⟩
  obtain ⟨s6,t6,hx6,ht6,sentinel,lenout,cells⟩ := play_spec rng (by omega) (by omega)
    (show 2 < 2^w by omega) s5 ⟨b5.1,b5.2.2⟩
  obtain ⟨finalSearch,finalOut⟩ := preservesSearch (hx5.seq hx6) h4.searchAt h4.outgoing
  rw [m] at hM
  rw [hM] at finalSearch hints
  have hintOut : Hints (2*Nat.card G.edgeSet) G search search.postorder s6 := by
    unfold Hints
    rw [hx6.arrs_eq_of_not_mem_writtenArrs (by decide)]
    exact hints
  refine ⟨_,_,unpacked.seq (hx1.seq (hx2.seq (hx3.seq (hx4.seq (hx5.seq hx6))))),
    ?_,search,color,dfs,finalSearch,finalOut,hb,by rw [lenout,hM],hintOut,?_,signed,?_⟩
  · change t6 ≤ M+31*p.length+10 at ht6
    change t2 ≤ 150*(N+M+1) at ht2
    rw [entries_length valid] at fee
    omega
  · rw [← hM,cells M le_rfl,sentinel]; rfl
  · intro i hi a b x y
    rw [agree i hi a b x y]
    exact cells i (Nat.le_trans hi.le init.edges_le)

theorem recoverProgram_spec {N : ℕ} {G : SimpleGraph (Fin N)} {x : List ℕ}
    (h : CSR G x) (plane : Planar G) (w : ℕ) (hw : wordSize 42 N ≤ w)
    (s : State) (input : s.arrs inArr = x) :
    ∃ t steps, Exec w recoverProgram s t steps ∧ steps ≤ 14000*(N+1) ∧
      ∃ (search : Search) (color : Coloring N),
        depthFirstSearch (List.ofFn (rowView N x)).toArray = some search ∧
        SearchAt N (2*Nat.card G.edgeSet) t search ∧
        OutgoingAt N t (bucketOrder N search.edges) ∧
        Signed G (search.forest N) color ∧
        ∀ i, i < search.edges.size → ∀ u v : Fin N,
          search.edges[i]!.source = u.val → search.edges[i]!.target = v.val →
          (t.arrs outArr)[i]? = some (bit (color (u,v))) := by
  obtain ⟨_,_,a,b,_,_,p,q,r,_,_,_,_,d,e⟩ := recoverWithHints_spec h plane w hw s input
  exact ⟨_,_,a,b,_,_,p,q,r,d,e⟩

end DFlat.Ram
