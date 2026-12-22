module

public import FastLog
public import GraphMinor.LRPlanarity.Solver

/-! A constructive companion to the postorder solver. Parent constraints
control colors on the surviving edges. The reverse log places colors on
the erased edges. The proof uses GraphMinor's existing projection theorem.
-/

@[expose] public section
namespace DFlat.Ram.Undo
open GraphMinor GraphMinor.LRPlanarity

def emit (d : ℕ) : Option Summary → List Instruction
  | none => []
  | some s => (fastRecord d s).reverse

def walk (s : Search) (out : Array (List ℕ)) :
    List ℕ → Array (Option Summary) → Option (List Instruction)
  | [], _ => some []
  | v :: vs, r => do
    let (r',q) ← solveOutgoing s out[v]! r none
    let d := (s.depth[v]?.join).getD 0 - 1
    let rest ← walk s out vs (r'.set! v (trim q d))
    return rest ++ emit d q

/-- Forward pass with an explicit stack of saved instructions. Only the
new batch is traversed in each concatenation. -/
def forward (s : Search) (out : Array (List ℕ)) :
    List ℕ → Array (Option Summary) → List Instruction → Option (List Instruction)
  | [], _, acc => some acc
  | v::vs,r,acc => do
    let (r',q) ← solveOutgoing s out[v]! r none
    let d := (s.depth[v]?.join).getD 0 - 1
    forward s out vs (r'.set! v (trim q d)) (emit d q ++ acc)

theorem forward_eq (s : Search) (out : Array (List ℕ)) (l : List ℕ)
    (r : Array (Option Summary)) (acc : List Instruction) :
    forward s out l r acc = (walk s out l r).map (· ++ acc) := by
  induction l generalizing r acc with
  | nil => rfl
  | cons v vs ih =>
    rw [walk,forward]
    cases solveOutgoing s out[v]! r none with
    | none => rfl
    | some t =>
      obtain ⟨u,q⟩ := t
      simp [ih]
      generalize walk _ _ _ _ = result
      cases result <;> rfl

def script (n : ℕ) (s : Search) :=
  forward s (bucketOrder n s.edges) s.postorder (Array.replicate n none) []

def charge (d : ℕ) : Option Summary → ℕ
  | none => 1
  | some t => totalProbes d t

def cost (s : Search) (out : Array (List ℕ)) : List ℕ → Array (Option Summary) → ℕ
  | [],_ => 0
  | v::vs,r =>
    match solveOutgoing s out[v]! r none with
    | none => 0
    | some (r',q) =>
      let d := (s.depth[v]?.join).getD 0 - 1
      charge d q +
        cost s out vs (r'.set! v (trim q d))

def probeCount (n : ℕ) (s : Search) :=
  cost s (bucketOrder n s.edges) s.postorder (Array.replicate n none)

private theorem cost_order (s : Search) (o : Array (List ℕ)) (l p : List ℕ)
    (r : Array (Option Summary)) :
    cost { s with postorder := p } o l r = cost s o l r := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih =>
    simp only [cost,solveOutgoing_with_postorder]
    cases solveOutgoing s o[x]! r none with
    | none => rfl
    | some t => obtain ⟨a,b⟩ := t; simp [ih]

private theorem walk_order (s : Search) (o : Array (List ℕ)) (l p : List ℕ)
    (r : Array (Option Summary)) :
    walk { s with postorder := p } o l r = walk s o l r := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih =>
    simp only [walk,solveOutgoing_with_postorder]
    cases solveOutgoing s o[x]! r none with
    | none => rfl
    | some t => obtain ⟨a,b⟩ := t; simp [ih]

variable {N : ℕ} [NeZero N] {G : SimpleGraph (Fin N)}
  {lists : Fin N → List ℕ} {s : Search} {v u : Fin N} {q : Option Summary}

def active (G : SimpleGraph (Fin N)) (s : Search) (v : Fin N) :=
  edgeSet N s ((s.forest N).allReturnsAt G v)

def good (G : SimpleGraph (Fin N)) (s : Search) (v : Fin N) (c : Paint) :=
  ∃ ext : Paint, (s.forest N).SubtreeFormula G v (toColoring N s ext) ∧
    ∀ i ∈ active G s v, ext i = c i

def bound (T : Forest N) (v : Fin N) := T.depth v - 1

structure Before (G : SimpleGraph (Fin N)) (s : Search) (v : Fin N)
    (q : Option Summary) : Prop where
  rep : SummaryRep N G s q ((s.forest N).allReturnsAt G v)
  proj : ProjectsTo (fun c => (s.forest N).SubtreeFormula G v (toColoring N s c))
    (active G s v) (SummaryFormula q)

structure Ready (G : SimpleGraph (Fin N)) (s : Search) (u v : Fin N)
    (q : Option Summary) : Prop where
  rep : SummaryRep N G s q ((s.forest N).returns G (u,v))
  proj : ProjectsTo (fun c => (s.forest N).SubtreeFormula G v (toColoring N s c))
    (edgeSet N s ((s.forest N).returns G (u,v))) (SummaryFormula q)

theorem Before.child (p : Before G s v q) (dfs : (s.forest N).IsDFS G)
    (e : (s.forest N).TreeEdge (u,v)) :
    Ready G s u v (trim q (bound (s.forest N) v)) := by
  have eq : bound (s.forest N) v = (s.forest N).depth u := by
    rw [bound,(dfs.2.1 _ _ e).2,Nat.add_sub_cancel]
  rw [eq]
  have le : ∀ b ∈ (s.forest N).allReturnsAt G v, (s.forest N).depth b.2 ≤
      (s.forest N).depth u := by
    intro b hb
    have := hb.2.2
    rw [(dfs.2.1 u v e).2] at this
    omega
  obtain ⟨r,t⟩ := p.rep.trim _ le
  have re := Forest.returns_treeEdge_eq_filter_allReturnsAt dfs e
  rw [← re] at r t
  refine ⟨r,ProjectsTo.trans p.proj t ?_⟩
  rw [re]
  exact fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩

theorem Before.depth (p : Before G s v q) :
    ∀ b ∈ summaryNodes q, b.depth ≤ bound (s.forest N) v := by
  intro b h
  have m : b.edge ∈ nodeSet (summaryNodes q) := ⟨b,h,rfl⟩
  rw [p.rep.nodes_eq] at m
  have hi := m.2.2.2.2
  rw [(p.rep.nodes_wf b h).2.2,bound]
  omega

theorem Before.restore (p : Before G s v q) (dfs : (s.forest N).IsDFS G) (c : Paint)
    (parent : ∀ u, (s.forest N).TreeEdge (u,v) → good G s u c) :
    good G s v (run (emit (bound (s.forest N) v) q) c) := by
  have tr : SummaryFormula (trim q (bound (s.forest N) v)) c := by
    cases e : (s.forest N).parent v with
    | none =>
      have empty := Forest.allReturnsAt_eq_empty_of_root dfs e
      rw [p.rep.none_iff.mpr empty]
      trivial
    | some u =>
      obtain ⟨ext,ok,agree⟩ := parent u e
      apply ((p.child dfs e).proj c).mpr
      refine ⟨ext,((s.forest N).subtreeFormula_iff _ _ _).mp ok |>.2 v e,?_⟩
      intro i hi
      apply agree i
      rw [active,Forest.allReturnsAt_eq_biUnion]
      exact ⟨hi.1,hi.2.1,(u,v),⟨rfl,.inl e⟩,hi.2.2⟩
  apply (p.proj _).mp
  cases q with
  | none => trivial
  | some t =>
    rw [emit,fast_eq t _ (p.rep.some_spec _ rfl).1 p.depth,run_reverse _ _ (p.rep.some_spec _ rfl).1]
    exact Undo.restore (p.rep.some_spec _ rfl).1 p.depth tr

def dst (p : List Instruction) := p.map Instruction.dst

def safe (M : ℕ) (p : List Instruction) : Prop :=
  ∀ a ∈ p, a.dst < M ∧ ∀ i b, a.src = some (i,b) → i < M

theorem Before.log (p : Before G s v q) :
    let l := emit (bound (s.forest N) v) q
    (dst l).Nodup ∧ safe s.edges.size l ∧
    ∀ i ∈ dst l, i ∈ active G s v ∧
      (s.forest N).depth (arcOfIdx N s i).2 = bound (s.forest N) v := by
  cases q with
  | none => exact ⟨by simp [dst,emit], by simp [safe,emit],by simp [dst,emit]⟩
  | some t =>
    let d := bound (s.forest N) v
    have nd := (p.rep.some_spec t rfl).1
    have dep := p.depth
    rw [emit,fast_eq t _ nd dep]
    have ht (i) (m : i ∈ dst (record d t)) : i ∈ active G s v ∧
        (s.forest N).depth (arcOfIdx N s i).2 = d := by
      rw [dst,writes] at m
      obtain ⟨b,h,rfl⟩ := List.mem_map.mp m
      obtain ⟨mem,off⟩ := List.mem_filter.mp h
      have a : b.edge ∈ nodeSet (summaryNodes (some t)) := ⟨b,mem,rfl⟩
      have le : b.depth ≤ d := dep _ mem
      rw [p.rep.nodes_eq] at a
      simp [erased,live] at off
      exact ⟨a,((p.rep.nodes_wf b mem).2.2).symm.trans (by omega)⟩
    refine ⟨by simpa [dst] using (targets nd dep).1,?_,by simpa [dst] using ht⟩
    intro a m
    rw [List.mem_reverse] at m
    refine ⟨(ht a.dst (List.mem_map_of_mem m)).1.1,?_⟩
    intro i b eq
    obtain ⟨g,mg,hg⟩ := List.mem_flatMap.mp m
    have ref : reference d g = some (i,b) := by
      rcases List.mem_append.mp hg with l|r
      · obtain ⟨u,_,rfl⟩ := List.mem_map.mp l
        exact eq
      · obtain ⟨u,_,rfl⟩ := List.mem_map.mp r
        exact eq
    obtain ⟨u,hu,rfl,_⟩ := ref_in g d i b ref
    exact (p.rep.nodes_wf u (group_mem mg hu)).1

def closed (T : Forest N) (l : List ℕ) : Prop :=
  ∀ v u : Fin N, v.val ∈ l → T.parent v = some u → u.val ∈ l

omit [NeZero N] in
theorem closed.ancestor {T : Forest N} {l : List ℕ} (h : closed T l) {x y : Fin N}
    (anc : T.Ancestor x y) (m : y.val ∈ l) : x.val ∈ l := by
  induction anc with
  | refl => exact m
  | tail _ p ih => exact ih (h _ _ m p)

def openSlots (G : SimpleGraph (Fin N)) (s : Search) (l : List ℕ) (r : Array (Option Summary)) :=
  ∀ u v : Fin N, u.val ∈ l → v.val ∉ l → (s.forest N).TreeEdge (u,v) → Ready G s u v r[v.val]!

def orderOK (G : SimpleGraph (Fin N)) (s : Search) (out : Array (List ℕ)) :=
  ∀ v : Fin N, let os := out[v.val]!
    os.Nodup ∧ (∀ i, i ∈ os ↔ i < s.edges.size ∧ (s.edges[i]!).source = v.val) ∧
    os.Pairwise (fun i j => (s.forest N).key G (arcOfIdx N s i) ≤
      (s.forest N).key G (arcOfIdx N s j))

def footprint (G : SimpleGraph (Fin N)) (s : Search) (l : List ℕ) (p : List Instruction) :=
  ∀ i ∈ dst p, ∃ u : Fin N, u.val ∈ l ∧ i ∈ active G s u

def Healthy (size : ℕ) (cur : Option Summary) : Prop :=
  ∀ t, cur = some t → t.Valid ∧ ∀ b ∈ t.nodes, b.edge < size

def FitsSlot {N} (G : SimpleGraph (Fin N)) (s : Search) (x : ℕ) (q : Option Summary) :=
  (∀ t, q = some t → t.Valid) ∧
  ∀ [NeZero N], ∀ u v : Fin N, v.val = x → (s.forest N).TreeEdge (u,v) →
    SummaryRep N G s q ((s.forest N).returns G (u,v))

private theorem slot_order (G : SimpleGraph (Fin N)) (s : Search) (p : List ℕ) :
    FitsSlot G {s with postorder := p} = FitsSlot G s := by
  funext x q
  apply propext
  constructor <;> rintro ⟨vld,h⟩ <;> refine ⟨vld,?_⟩ <;> intro _ u v m e <;>
    have a := h u v m e <;> exact ⟨a.sub_back,a.nodes_wf,a.nodes_eq,a.none_iff,a.some_spec⟩

def Regular (P : ℕ → Option Summary → Prop) (s : Search) (out : Array (List ℕ)) :
    List ℕ → Array (Option Summary) → Prop
  | [],_ => True
  | v::vs,r =>
    match solveOutgoing s out[v]! r none with
    | none => False
    | some (r',q) =>
      let d := (s.depth[v]?.join).getD 0 - 1
      Healthy s.edges.size q ∧ P v (trim q d) ∧ Regular P s out vs (r'.set! v (trim q d))

def RegularRun (n : ℕ) (s : Search) (P : ℕ → Option Summary → Prop) :=
  Regular P s (bucketOrder n s.edges) s.postorder (Array.replicate n none)

private theorem regular_order (P : ℕ → Option Summary → Prop) (s : Search) (o : Array (List ℕ)) (l p : List ℕ)
    (r : Array (Option Summary)) :
    Regular P { s with postorder := p } o l r = Regular P s o l r := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih =>
    simp only [Regular,solveOutgoing_with_postorder]
    cases solveOutgoing s o[x]! r none with
    | none => rfl
    | some t => obtain ⟨a,b⟩ := t; simp [ih]

private theorem walk_ok (valid : Compute.IsAdjListFamily G lists)
    (inv : DFSInv N G lists s []) (all : ∀ v < N, s.Visited v)
    (sat : ∃ color, (s.forest N).ForkConstraints G color ∧ (s.forest N).WeakAlignment G color)
    (out : Array (List ℕ)) (ord : orderOK G s out)
    (l : List ℕ) (goodIds : ∀ i ∈ l, i < N)
    (nd : l.Nodup) (cl : closed (s.forest N) l)
    (post : l.Pairwise (fun x y => s.parent[y]?.join ≠ some x))
    (r : Array (Option Summary)) (sz : r.size = N) (slots : openSlots G s l r) :
    ∃ p, walk s out l r = some p ∧ safe s.edges.size p ∧ (dst p).Nodup ∧
      footprint G s l p ∧ Regular (FitsSlot G s) s out l r ∧ cost s out l r ≤ 7*p.length + 6*l.length ∧ ∀ v : Fin N, v.val ∈ l → good G s v (run p (fun _ => .left)) := by
  have dfs := inv.isDFS_of_nil all
  induction l generalizing r with
  | nil => exact ⟨[],rfl,by simp [safe],by simp [dst],by simp [footprint,dst],trivial,by simp [cost],by simp⟩
  | cons j l ih =>
    let v : Fin N := ⟨j,goodIds j (.head _)⟩
    have new : v.val ∉ l := (List.nodup_cons.mp nd).1
    have late (u : Fin N) (e : (s.forest N).TreeEdge (u,v)) : u.val ∈ l := by
      rcases List.mem_cons.mp (cl v u (.head _) e) with eq|m
      · have h : u = v := Fin.ext eq
        subst u
        have := (dfs.2.1 v v e).2
        omega
      · exact m
    have noChild (w : Fin N) (m : w.val ∈ l) : (s.forest N).parent w ≠ some v :=
      fun e => (List.pairwise_cons.mp post).1 w.val m ((inv.forest_parent_some_iff v w).mp e)
    have sub : closed (s.forest N) l := by
      intro w u m e
      exact (List.mem_cons.mp (cl w u (.tail _ m) e)).resolve_left
        (fun eq => noChild w m (e.trans (congrArg some (Fin.ext eq))))
    have children (w : Fin N) (e : (s.forest N).TreeEdge (v,w)) : Ready G s v w r[w.val]! := by
      apply slots _ _ (.head _) _ e
      intro m
      rcases List.mem_cons.mp m with eq|m
      · have t : w = v := Fin.ext eq
        subst w
        have := (dfs.2.1 v v e).2
        omega
      · exact new (sub w v m e)
    obtain ⟨nod,mem,pair⟩ := ord v
    have step := solveOutgoing_spec valid inv all v out[j]! nod mem pair r sz
      (fun w e => ⟨(children w e).rep,(children w e).proj⟩)
    cases o : solveOutgoing s out[j]! r none with
    | none => rw [o] at step; exact False.elim (step sat)
    | some res =>
      obtain ⟨rs,q⟩ := res
      rw [o] at step
      obtain ⟨size,keep,rep,proj⟩ := step
      have raw : Before G s v q := ⟨rep,proj⟩
      let d := bound (s.forest N) v
      let next := rs.set! j (trim q d)
      have slots' : openSlots G s l next := by
        intro u w mu mw e
        change Ready _ _ _ _ (rs.set! j (trim q d))[w.val]!
        rw [getElem!_set!_OptionSummary rs j _ _ (by rw [size]; exact v.isLt)]
        by_cases eq : w.val = j
        · rw [ite_eq_left eq]
          have h : w = v := Fin.ext eq
          subst w
          exact raw.child dfs e
        · have no : (s.forest N).parent w ≠ some v := fun f =>
            new ((Option.some.inj (show some u = some v from Eq.trans (show (s.forest N).parent w =
              some u from e).symm f)) ▸ mu)
          rw [ite_eq_right eq,keep w no]
          exact slots u w (.tail _ mu) (fun h => (List.mem_cons.mp h).elim eq mw) e
      obtain ⟨p,runp,range,np,fp,reg,budget,rest⟩ := ih (fun i h => goodIds i (.tail _ h))
        (List.nodup_cons.mp nd).2 sub (List.pairwise_cons.mp post).2 next
        (by simp [next,size]) slots'
      let log := emit d q
      obtain ⟨nlog,slog,hit⟩ := raw.log
      have avoid (u : Fin N) (m : u.val ∈ l) (i : ℕ) (a : i ∈ active G s u) :
          i ∉ dst log := by
        intro t
        obtain ⟨b,eq⟩ := hit i t
        have left := b.2.2.2.1
        have right := a.2.2.2.1
        have lt := a.2.2.2.2
        rw [bound] at eq
        have le : (s.forest N).depth v ≤ (s.forest N).depth u := by omega
        exact new (sub.ancestor (Forest.ancestor_of_ancestor_of_depth_le dfs left right le) m)
      refine ⟨p ++ log,?_,?_,?_,?_,?_,?_,?_⟩
      · simp only [walk,o]
        change (do let rest ← walk s out l next; pure (rest ++ log)) = _
        rw [runp]
        rfl
      · intro a m
        exact (List.mem_append.mp m).elim (range a) (slog a)
      · rw [dst,List.map_append,List.nodup_append]
        refine ⟨np,nlog,?_⟩
        rintro i hi _ hj rfl
        obtain ⟨u,m,a⟩ := fp i hi
        exact avoid u m i a hj
      · intro i hi
        rw [dst,List.map_append] at hi
        rcases List.mem_append.mp hi with a|a
        · obtain ⟨u,m,x⟩ := fp i a
          exact ⟨u,.tail _ m,x⟩
        · exact ⟨v,.head _,(hit i a).1⟩
      · rw [Regular,o]
        refine ⟨?_,⟨?_,?_⟩,reg⟩
        · intro t ht
          subst q
          exact ⟨(rep.some_spec _ rfl).1,fun b hb => (rep.nodes_wf b hb).1⟩
        · intro t ht
          cases q with
          | none => contradiction
          | some u => exact (trimStatement u d (rep.some_spec u rfl).1 raw.depth).2.2 t ht
        · intro _ u z vz edge
          have eq : z = v := Fin.ext vz
          subst z
          exact (raw.child dfs edge).rep
      · have fee : charge d q ≤ 7*log.length+6 := by
          cases q with
          | none => simp [log,emit,charge]
          | some t => simpa [log,emit,charge] using probes_le t d (raw.rep.some_spec _ rfl).1
        rw [cost,o,List.length_cons,List.length_append]
        change charge d q + cost s out l next ≤ _
        omega
      · intro w m
        rw [run,List.foldl_append]
        rcases List.mem_cons.mp m with eq|mw
        · have h : w = v := Fin.ext eq
          subst w
          exact raw.restore dfs _ (fun u e => rest u (late u e))
        · obtain ⟨ext,form,agree⟩ := rest w mw
          exact ⟨ext,form,fun i a => (agree i a).trans (untouched _ (avoid w mw i a)).symm⟩

private theorem vertex_ok (valid : Compute.IsAdjListFamily G lists)
    (inv : DFSInv N G lists s []) (all : ∀ v < N, s.Visited v)
    {c : Paint} (h : good G s v c) :
    (s.forest N).VertexConstraint G v (toColoring N s c) := by
  obtain ⟨ext,form,eq⟩ := h
  have dfs := inv.isDFS_of_nil all
  have vc := ((s.forest N).subtreeFormula_iff _ _ _).mp form |>.1
  have same (b : Arc N) (m : b ∈ (s.forest N).allReturnsAt G v) :
      toColoring N s ext b = toColoring N s c b :=
    eq _ (idxOfArc_mem_edgeSet (S := (s.forest N).allReturnsAt G v) valid inv all (fun _ q => q.1) m)
  have fork {a b : Arc N} (ha : (s.forest N).Outgoing G v a)
      {r : Arc N} (hr : r ∈ (s.forest N).forkSet G a b) :
      toColoring N s ext r = toColoring N s c r := by
    apply same
    rw [Forest.allReturnsAt_eq_biUnion]
    exact ⟨a,ha,hr.1⟩
  refine ⟨?_,vc.2.congr_on (fun b hb => same b hb.1)⟩
  intro a b ha hb ne
  have t := vc.1 a b ha hb ne
  refine ⟨t.1.congr_on (fun _ m => fork ha m),t.2.1.congr_on (fun _ m => fork hb m),?_⟩
  intro r hr u hu
  rw [← fork ha hr,← fork hb hu]
  exact t.2.2 r hr u hu

/-- Uses the same proved lowpoints and bucket order as the upstream LR
solver. This lemma only changes the packaging of those prerequisites. -/
theorem bucket_ok (valid : Compute.IsAdjListFamily G lists)
    (inv : DFSInv N G lists s []) (all : ∀ v < N, s.Visited v)
    (eq : depthFirstSearch (List.ofFn lists).toArray =
      some {s with postorder := s.postorder.reverse}) :
    orderOK G s (bucketOrder N s.edges) := by
  have dfs := inv.isDFS_of_nil all
  have keys (i) (hi : i < s.edges.size) :
      (s.edges[i]!).key = (s.forest N).key G (arcOfIdx N s i) := by
    obtain ⟨e,a,b,_,_,key⟩ := lowpointsStatement N G lists _ valid eq i hi
    have same : e = arcOfIdx N s i := Prod.ext
      (Fin.ext (a.symm.trans (arcOfIdx_fst_val inv hi).symm))
      (Fin.ext (b.symm.trans (arcOfIdx_snd_val inv hi).symm))
    rw [← same]
    exact key
  have bound (i) (hi : i < s.edges.size) :
      (s.edges[i]!).source < N ∧ (s.edges[i]!).key ≤ 2*N := by
    rw [keys i hi]
    exact ⟨(inv.edges_valid i hi).1,Forest.key_le_two_mul_N dfs _⟩
  intro v
  obtain ⟨nd,mem,ord⟩ := bucketOrderStatement N s.edges bound v v.isLt
  refine ⟨nd,mem,?_⟩
  apply List.Pairwise.imp_of_mem _ ord
  intro i j hi hj e
  rwa [← keys i ((mem i).mp hi).1,← keys j ((mem j).mp hj).1]

theorem script_ok (valid : Compute.IsAdjListFamily G lists)
    (eq : depthFirstSearch (List.ofFn lists).toArray = some s)
    (pass : lrTest lists = true) :
    ∃ p, script N s = some p ∧ safe s.edges.size p ∧ (dst p).Nodup ∧ p.length ≤ s.edges.size ∧
       probeCount N s ≤ 7*p.length + 6*s.postorder.length ∧ RegularRun N s (FitsSlot G s) ∧
       let color := toColoring N s (run p (fun _ => .left))
       (s.forest N).ForkConstraints G color ∧ (s.forest N).WeakAlignment G color := by
  have sat := (solverStatement N G lists _ valid eq).mp pass
  obtain ⟨u,e,inv,all⟩ := depthFirstSearch_spec valid
  obtain rfl := Option.some.inj (e.symm.trans eq)
  have ids (i) (m : i ∈ u.postorder.reverse) : i < N :=
    inv.postorder_lt _ (List.mem_reverse.mp m)
  have mem (v : Fin N) : v.val ∈ u.postorder.reverse := by
    have := (inv.visited_iff v).mp (all v v.isLt)
    simpa using this
  have nd : u.postorder.reverse.Nodup := by
    simpa using inv.nodup_verts
  obtain ⟨p,walked,ok,unique,_,reg,budget,localGood⟩ :=
    walk_ok valid inv all sat _ (bucket_ok valid inv all e) u.postorder.reverse ids nd
      (fun _ v _ _ => mem v) (List.pairwise_reverse.mpr inv.postorder_order)
      (Array.replicate N none) (by simp) (fun _ v _ n _ => False.elim (n (mem v)))
  refine ⟨p,?_,ok,unique,?_,?_,?_,?_⟩
  · unfold script
    rw [forward_eq,walk_order,walked]
    simp
  · have sub : dst p ⊆ List.range u.edges.size := by
      intro i m
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
      exact List.mem_range.mpr (ok _ ma).1
    simpa [dst] using unique.length_le_of_subset sub
  · rw [probeCount,cost_order]
    exact budget
  · rw [RegularRun,regular_order,slot_order]
    exact reg
  · apply (Forest.fork_and_align_iff_forall_vertexConstraint (inv.isDFS_of_nil all) _).mpr
    exact fun v => vertex_ok valid inv all (localGood v (mem v))

end DFlat.Ram.Undo
