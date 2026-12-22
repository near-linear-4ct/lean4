module

public import Outgoing

/-! The signed DFS expanded to a list of search record ids. Each
record occurs at most once, and dropping the tree records gives exactly
the source rank list used by the contour theorem. -/

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity
open GraphMinor.LRPlanarity.SearchTree

variable {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {s : Search} {color sign : Arc n → Color}

/-- Search's specification uses the internal postorder before its
final reversal. The edge records and forest are unchanged. -/
def raw (s : Search) := {s with postorder := s.postorder.reverse}

structure SearchFacts (G : SimpleGraph (Fin n)) (s : Search) : Prop where
  valid : ∃ r, IsAdjListFamily G r ∧ DFSInv n G r (raw s) [] ∧
    (∀ v < n, (raw s).Visited v) ∧ Undo.orderOK G (raw s) (bucketOrder n s.edges)

theorem facts {x : List ℕ} (g : CSR G x)
    (eq : depthFirstSearch (List.ofFn (rowView n x)).toArray = some s) : SearchFacts G s := by
  have adj : IsAdjListFamily G (rowView n x) := g.rows
  obtain ⟨a,e,inv,all⟩ := depthFirstSearch_spec adj
  obtain rfl := Option.some.inj (e.symm.trans eq)
  refine ⟨rowView n x,adj,?_⟩
  rw [show raw {a with postorder := a.postorder.reverse} = a by simp [raw]]
  exact ⟨inv,all,Undo.bucket_ok adj inv all e⟩

theorem SearchFacts.dfs (f : SearchFacts G s) : (s.forest n).IsDFS G := by
  obtain ⟨_,_,inv,all,_⟩ := f.valid
  exact inv.isDFS_of_nil all

def RowsAt (s : Search) (sign : Arc n → Color) (v : Fin n) := orderedIds n s sign v.val

theorem SearchFacts.row (f : SearchFacts G s) (sign : Arc n → Color) (v : Fin n) :
    (RowsAt s sign v).Nodup ∧
    (∀ i, i ∈ RowsAt s sign v ↔ i < s.edges.size ∧ (arcOfIdx n s i).1 = v) := by
  obtain ⟨_,_,inv,_,ord⟩ := f.valid
  obtain ⟨nd,mem,_⟩ := ord v
  have p := row_perm n s sign v
  refine ⟨p.symm.nodup nd,fun i => p.mem_iff.trans ((mem _).trans ?_)⟩
  apply and_congr_right
  intro h
  exact ⟨fun e => Fin.ext ((arcOfIdx_fst_val inv h).trans e),fun e =>
    (arcOfIdx_fst_val inv h).symm.trans (congrArg Fin.val e)⟩

theorem SearchFacts.record (f : SearchFacts G s) {i : ℕ} (hi : i < s.edges.size) :
    let a := arcOfIdx n s i
    (s.edges[i]!).source = a.1.val ∧ (s.edges[i]!).target = a.2.val ∧
      ((s.edges[i]!).tree = true ∧ (s.forest n).TreeEdge a ∧ s.parentEdge[a.2.val]?.join = some i ∨
       (s.edges[i]!).tree = false ∧ (s.forest n).BackEdge G a) := by
  obtain ⟨_,adj,inv,all,_⟩ := f.valid
  have tgt : (s.edges[i]!).target = (arcOfIdx n s i).2.val := (arcOfIdx_snd_val inv hi).symm
  refine ⟨(arcOfIdx_fst_val inv hi).symm,tgt,?_⟩
  rcases arcOfIdx_tree_or_back adj inv all hi with ⟨tr,parent⟩|b
  · exact .inl ⟨tr,parent,(inv.parentEdge_iff _ (Fin.isLt _) _).mpr ⟨hi,tr,tgt⟩⟩
  · exact .inr b

theorem SearchFacts.injective (f : SearchFacts G s) {i j : ℕ} (hi : i < s.edges.size)
    (hj : j < s.edges.size) (e : arcOfIdx n s i = arcOfIdx n s j) : i = j := by
  obtain ⟨_,_,inv,_,_⟩ := f.valid
  exact arcOfIdx_inj inv hi hj e

def visits (s : Search) (sign : Arc n → Color) : ℕ → Fin n → List ℕ
  | 0,_ => []
  | k+1,v => (RowsAt s sign v).flatMap fun i =>
    i :: if (s.edges[i]!).tree then visits s sign k (arcOfIdx n s i).2 else []

def branch (s : Search) (sign : Arc n → Color) (k i : ℕ) :=
  i :: if (s.edges[i]!).tree then visits s sign k (arcOfIdx n s i).2 else []

theorem visits_spec (f : SearchFacts G s) (sign : Arc n → Color) (k : ℕ) (v : Fin n) :
    (visits s sign k v).Nodup ∧ ∀ i ∈ visits s sign k v,
      i < s.edges.size ∧ (s.forest n).Ancestor v (arcOfIdx n s i).1 := by
  induction k generalizing v with
  | zero => simp [visits]
  | succ k ih =>
    obtain ⟨nd,arcs⟩ := f.row sign v
    have part (i : ℕ) (m : i ∈ RowsAt s sign v) (j : ℕ) (t : j ∈ branch s sign k i) :
        j < s.edges.size ∧
          (j = i ∨ (s.forest n).parent (arcOfIdx n s i).2 = some v ∧
            (s.forest n).Ancestor (arcOfIdx n s i).2 (arcOfIdx n s j).1 ∧
            v ≠ (arcOfIdx n s j).1) := by
      obtain ⟨hi,src⟩ := (arcs i).mp m
      rcases List.mem_cons.mp t with rfl|r
      · exact ⟨hi,.inl rfl⟩
      rcases (f.record hi).2.2 with ⟨tr,p,_⟩|⟨tr,_⟩
      · rw [tr,ite_eq_left rfl] at r
        obtain ⟨hj,a⟩ := (ih _).2 j r
        have parent : (s.forest n).parent (arcOfIdx n s i).2 = some v :=
          p.trans (congrArg some src)
        have d := depth_of_parent f.dfs parent
        have le := depth_le_of_ancestor f.dfs a
        exact ⟨hj,.inr ⟨parent,a,fun e => by rw [← e] at le;omega⟩⟩
      · simp [tr] at r
    change ((RowsAt s sign v).flatMap (branch s sign k)).Nodup ∧ _
    constructor
    · apply List.pairwise_flatMap.mpr
      constructor
      · intro i m
        obtain ⟨hi,src⟩ := (arcs i).mp m
        change (branch s sign k i).Nodup
        rw [branch,List.nodup_cons]
        split
        · rename_i tree
          refine ⟨?_,(ih _).1⟩
          intro r
          have a := ((ih _).2 i r).2
          rcases (f.record hi).2.2 with ⟨_,p,_⟩|⟨z,_⟩
          · have d := depth_of_parent f.dfs p
            have := depth_le_of_ancestor f.dfs a
            omega
          · exact Bool.noConfusion (z.symm.trans tree)
        · simp
      · apply List.Pairwise.imp_of_mem _ nd
        intro i j mi mj ne a ma b mb eq
        subst b
        obtain ⟨hi,si⟩ := (arcs i).mp mi
        obtain ⟨hj,sj⟩ := (arcs j).mp mj
        rcases (part i mi a ma).2 with rfl|⟨pi,ai,di⟩
        · rcases (part j mj _ mb).2 with rfl|⟨_,_,d⟩
          · exact ne rfl
          · exact d si.symm
        rcases (part j mj a mb).2 with rfl|⟨pj,aj,_⟩
        · exact di sj.symm
        exact ne (f.injective hi hj (Prod.ext (si.trans sj.symm) (child_unique f.dfs pi pj ai aj)))
    · intro j h
      rw [visits] at h
      obtain ⟨i,m,r⟩ := List.mem_flatMap.mp h
      obtain ⟨hj,q⟩ := part i m j r
      refine ⟨hj,?_⟩
      rcases q with rfl|⟨p,a,_⟩
      · rw [((arcs _).mp m).2];exact ancestor_refl _
      · exact ancestor_trans (ancestor_of_parent p) a

theorem visits_length (f : SearchFacts G s) (sign : Arc n → Color) (k : ℕ) (v : Fin n) :
    (visits s sign k v).length ≤ s.edges.size := by
  obtain ⟨nd,mem⟩ := visits_spec f sign k v
  simpa using nd.length_le_of_subset (l₂ := List.range s.edges.size)
    (fun i h => List.mem_range.mpr (mem i h).1)

def onlyBack (s : Search) (l : List ℕ) := l.filter (fun i => !(s.edges[i]!).tree)

theorem visits_sources [Routing n] (f : SearchFacts G s)
    (same : ∀ v, Routing.selected (s.forest n) G color v = (RowsAt s sign v).map (arcOfIdx n s))
    (k : ℕ) (v : Fin n) :
    (onlyBack s (visits s sign k v)).map (arcOfIdx n s) =
      traceEnumeration (s.forest n) G color k v := by
  induction k generalizing v with
  | zero => simp [visits,onlyBack,traceEnumeration]
  | succ k ih =>
    rw [traceEnumeration,same,List.flatMap_map,visits,onlyBack,List.filter_flatMap,List.map_flatMap]
    apply List.flatMap_congr
    intro i m
    have hi := ((f.row sign v).2 _ |>.mp m).1
    rcases (f.record hi).2.2 with ⟨tr,p,_⟩|⟨tr,b⟩
    · simp [tr,p,← ih,onlyBack]
    · simp [tr,not_treeEdge_of_backEdge f.dfs b]

end DFlat.Ram.Flex
