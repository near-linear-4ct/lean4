module

public import DartCode
import GraphMinor.Compute.PlanarityRamWord

/-! The rotation-producing word RAM program. Its input array is CSR.
At completion the forward and reverse darts of search edge i have
ids 2i and 2i+1. Arrays 220 and 221 store vertex rotation successors
and facial successors respectively. -/

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity
open GraphMinor.LRPlanarity.SearchTree PortEuler

variable {n : ℕ} [NeZero n] {M w : ℕ} {s : Search} {G : SimpleGraph (Fin n)}
    {sign color : Arc n → Color} {r : Fin n} {t : State}

def Serialized {T : Forest n} {order : ContourOrder n}
    (E : Numbering G s) (dfs : T.IsDFS G) (ok : ValidContourOrder T G order) (t : State) :=
  ∀ a : Dart G, (t.arrs 220)[Token.id (E.name a)]? = some (Token.id (E.name (spin dfs ok a))) ∧
    (t.arrs 221)[Token.id (E.name a)]? = some (Token.id (E.name (faceStep dfs ok a)))

section
variable [Routing n] (data : TreeData G s sign color r) (E : Numbering G s)

include data E
theorem named (a : Dart G) : E.name a ∈ row s sign r a.val.1 := by
  have mem := (localOrder_mem data.facts.dfs data.good a.val.1 a.val.2).mpr a.property
  rw [← (row_spec data _).2] at mem
  obtain ⟨x,m,e⟩ := List.mem_map.mp mem
  obtain ⟨h,f⟩ := (row_spec data _).1 x m
  rw [E.complete a x ⟨h,Prod.ext f e⟩]
  exact m

theorem next_name (a : Dart G) :
    (row s sign r a.val.1).formPerm (E.name a) = E.name (spin data.facts.dfs data.good a) := by
  have h := named data E a
  have image := (row_spec data a.val.1).2
  have mem := List.formPerm_apply_mem_of_mem h
  obtain ⟨size,src⟩ := (row_spec data _).1 _ mem
  refine (E.complete (spin data.facts.dfs data.good a) _ ⟨size,Prod.ext src ?_⟩).symm
  have nd := localOrder_nodup data.facts.dfs data.good a.val.1
  rw [← image] at nd
  have e := map_successor (dest n s) _ (row_unique data a.val.1) nd h
  rw [image,show dest n s (E.name a) = a.val.2 from congrArg Prod.snd (E.spec a).2] at e
  exact e

theorem table_output {o : Links} (size : s.edges.size ≤ M) (store : Stores M o t)
    (correct : CorrectRows s sign r n o) :
    Serialized E data.facts.dfs data.good t := by
  have value (a : Dart G) : o (E.name a) = Token.id (E.name (spin data.facts.dfs data.good a)) := by
    rw [correct _ a.val.1.isLt _ (named data E a),next_name data E]
  intro a
  constructor
  · exact (store.cells _ (Nat.le_trans (E.spec a).1.le size)).1.trans (congrArg some (value a))
  · have rev := (store.cells _ (Nat.le_trans (E.spec (reverse a)).1.le size)).2
    rw [E.rev,Token.rev_rev] at rev
    have same := value (reverse a)
    rw [E.rev] at same
    exact rev.trans (congrArg some same)

end

def rotationProgram := Cmd.seq orderedProgram (.seq targets makeAll)

/-- The IR is connected and nontrivial here because isolated components
have no nonempty face orbit in the downstream rotation representation. -/
structure Result (G : SimpleGraph (Fin n)) (x : List ℕ) (s : Search) (order : ContourOrder n)
    (E : Numbering G s) (t : State) : Prop where
  computed : depthFirstSearch (List.ofFn (rowView n x)).toArray = some s
  search : SearchAt n (2*Nat.card G.edgeSet) t s
  dfs : (s.forest n).IsDFS G
  valid : ValidContourOrder (s.forest n) G order
  nonalternating : Nonalternating (contourWord (s.forest n) order)
  spherical : n + Nat.card (Faces dfs valid) = Nat.card G.edgeSet + 2
  arrays : Serialized E dfs valid t

set_option maxHeartbeats 1200000 in
theorem rotationProgram_spec {x : List ℕ}
    (h : CSR G x) (plane : Planar G) (conn : G.Connected) (edge : Nonempty (Dart G))
    (w : ℕ) (hw : wordSize 42 n ≤ w) (a : State) (input : a.arrs inArr = x) :
    ∃ t steps, Exec w rotationProgram a t steps ∧ steps ≤ 16000*(n+1) ∧
      ∃ (search : Search) (order : ContourOrder n) (E : Numbering G search), Result G x search order E t := by
  obtain ⟨u,k,ex,tm,search,c,sigma,base,cfg,eq,good,high,prep,ready,rows,ok,_,na⟩ :=
    orderedProgram_spec h plane w hw a input
  let M := 2*Nat.card G.edgeSet
  have sparse := planar_sparse plane
  have bound : M ≤ 6*n := by unfold M;omega
  have positive := Nat.pos_of_ne_zero (NeZero.ne n)
  have words := linear_word_bound 16 n w (Nat.le_trans
    (wordSize_mono_left (by decide : 16+2 ≤ 42) _) hw)
  have f := facts h eq
  obtain ⟨r,root⟩ := single_root f.dfs conn
  let _ : Routing n := cfg
  have info : TreeData G search sigma c r := ⟨f,root,high,rows,ok,na⟩
  have ctx : Context w M G search sigma base := ⟨prep,f,by omega⟩
  obtain ⟨v,k₁,walk,time,seen⟩ := targets_spec ctx root ready
  have engine : Engine w M G search sigma r v := ⟨⟨_,ctx,seen⟩,by omega⟩
  obtain ⟨t,k₂,emit,cost,kept,o,store,correct⟩ := makeAll_spec engine info
  obtain ⟨num⟩ := numbering h eq
  have output := table_output info num engine.limit store correct
  have run := walk.seq emit
  have cells (i : Field) (lt : i.array < 50) : t.arrs i.array = base.arrs i.array :=
    (kept i.array (by omega)).trans (seen.mem i.array (by omega))
  have low (j : ℕ) (h : j < 80) : t.regs j = base.regs j := by
    have untouched : j ∉ (Cmd.seq targets makeAll).writtenRegs := by
      have sub : (Cmd.seq targets makeAll).writtenRegs ⊆ {80,81,82,85,86,87,84,88,90,91} := by decide +kernel
      intro p
      have q := sub p
      simp only [Finset.mem_insert,Finset.mem_singleton] at q
      rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
    rw [run.regs_eq_of_not_mem_writtenRegs untouched]
    exact ready.keepRegs j h
  have preserved : SearchAt n M t search := by
    simpa only [SearchAt,PrefixAt,cells .depth (by decide),cells .parent (by decide),
      cells .parentEdge (by decide),cells .tail (by decide),cells .head (by decide),
      cells .tree (by decide),cells .low (by decide),cells .low2 (by decide),
      cells .key (by decide),cells .postorder (by decide),low 37 (by decide),low 39 (by decide)]
      using prep.search
  refine ⟨_,_,ex.seq run,?_,search,_,num,eq,preserved,f.dfs,ok,na,
    euler f.dfs ok conn edge na,output⟩
  omega

end DFlat.Ram.Flex
