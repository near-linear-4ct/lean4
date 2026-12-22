module

public import Flex
public import Representative
public import ColorRam
import GraphMinor.LRPlanarity.ForkOrder

/-! From the actual unsigned LR buckets to a signed order. Preserve the
given bucket order on right edges and reverse it on left edges. -/

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.LRPlanarity

variable {n : ℕ} {G : SimpleGraph (Fin n)} {T : Forest n} {color : Coloring n}

def bySide (sign : Arc n → Color) (l : List (Arc n)) :=
  let left := fun e => decide (sign e = .left)
  (l.filter left).reverse ++ l.filter (fun e => !left e)

theorem perm_bySide (sign : Arc n → Color) (l : List (Arc n)) : (bySide sign l).Perm l :=
  ((List.reverse_perm _).append_right _).trans (List.filter_append_perm _ _)

theorem ordered_bySide (sign : Arc n → Color) (l : List (Arc n))
    (keys : l.Pairwise (fun a b => T.key G a ≤ T.key G b)) :
    (bySide sign l).Pairwise (orderedBy T G sign) := by
  unfold bySide
  dsimp only
  let left := fun e => decide (sign e = .left)
  have isR : ∀ e ∈ l.filter (fun e => !left e), sign e = .right := by
    intro e m
    cases h : sign e with
    | left => simp [left,h] at m
    | right => rfl
  rw [List.pairwise_append,List.pairwise_reverse]
  refine ⟨?_,?_,?_⟩
  · apply List.Pairwise.imp_of_mem _ (keys.filter left)
    intro a b ma mb e
    simp only [orderedBy,of_decide_eq_true (List.mem_filter.mp ma).2,
      of_decide_eq_true (List.mem_filter.mp mb).2]
    exact e
  · apply List.Pairwise.imp_of_mem _ (keys.filter (fun e => !left e))
    intro a b ma mb e
    simp only [orderedBy,isR a ma,isR b mb]
    exact e
  · intro a ma b mb
    simp only [orderedBy,of_decide_eq_true (List.mem_filter.mp (List.mem_reverse.mp ma)).2,isR b mb]

/-- This condition only asks for the sign of one deepest return when
one exists. Ties at that depth can be resolved by the implementation. -/
def MaxSigns (T : Forest n) (G : SimpleGraph (Fin n)) (color : Coloring n)
    (sign : Arc n → Color) : Prop :=
  ∀ e, (T.returns G e).Nonempty → ∃ m ∈ T.returns G e,
    (∀ c ∈ T.returns G e, T.depth c.2 ≤ T.depth m.2) ∧ sign e = color m

def Buckets (T : Forest n) (G : SimpleGraph (Fin n)) (b : Fin n → List (Arc n)) : Prop :=
  ∀ v, (b v).Nodup ∧ (∀ e, e ∈ b v ↔ T.Outgoing G v e) ∧
    (b v).Pairwise (fun x y => T.key G x ≤ T.key G y)

/-- Package data specific to this run for the polymorphic contour
theorem. Data at other argument triples are immaterial. -/
theorem route {sign : Arc n → Color} {b : Fin n → List (Arc n)}
    (high : MaxSigns T G color sign) (bk : Buckets T G b) :
    ∃ r : Routing n, r.selected T G color = fun v => bySide sign (b v) := by
  classical
  let orient := fun (U : Forest n) (H : SimpleGraph (Fin n)) (c : Coloring n) =>
    if U = T ∧ H = G ∧ c = color then sign else U.edgeColor H c
  let pick := fun (U : Forest n) (H : SimpleGraph (Fin n)) (c : Coloring n) =>
    if U = T ∧ H = G ∧ c = color then fun v => bySide sign (b v) else U.signedOutgoing H c
  refine ⟨⟨orient,pick,?_,?_,?_,?_⟩,by simp [pick]⟩
  · intro U H c e he
    by_cases p : U = T ∧ H = G ∧ c = color
    · obtain ⟨rfl,rfl,rfl⟩ := p
      simpa [orient] using high e he
    · simp only [orient,ite_eq_right p]
      exact ForkOrder.exists_edgeColor_eq c he
  · intro U H c v e
    by_cases p : U = T ∧ H = G ∧ c = color
    · obtain ⟨rfl,rfl,rfl⟩ := p
      simpa [pick] using (perm_bySide sign (b v)).mem_iff.trans ((bk v).2.1 e)
    · simp only [pick,ite_eq_right p]
      exact ForkOrder.mem_signedOutgoing c v e
  · intro U H c v
    unfold pick
    split
    · exact (perm_bySide sign _).symm.nodup (bk v).1
    · exact ForkOrder.nodup_signedOutgoing c v
  · intro U H c v
    by_cases p : U = T ∧ H = G ∧ c = color
    · obtain ⟨rfl,rfl,rfl⟩ := p
      simpa [orient,pick] using ordered_bySide sign _ (bk v).2.2
    · simp only [pick,orient,ite_eq_right p]
      exact ForkOrder.pairwise_signedOutgoing c v

theorem valid_bySide {sign : Arc n → Color} {b : Fin n → List (Arc n)}
    (high : MaxSigns T G color sign) (bk : Buckets T G b)
    (dfs : T.IsDFS G) (fc : T.ForkConstraints G color) (wa : T.WeakAlignment G color) :
    ∃ r : Routing n, r.selected T G color = (fun v => bySide sign (b v)) ∧
      let order := @traceOrder n r T G color
      ValidContourOrder T G order ∧ IsPortWord T G (contourWord T order) ∧
      Nonalternating (contourWord T order) := by
  obtain ⟨r,eq⟩ := route high bk
  exact ⟨r,eq,@valid n r G T color dfs fc wa⟩

open Undo

/-- There is exactly one forward record for every outgoing arc. -/
def outgoingRows (n : ℕ) [NeZero n] (s : Search) (v : Fin n) :=
  ((bucketOrder n s.edges)[v.val]!).map (arcOfIdx n s)

theorem actual_buckets [NeZero n] {s : Search} {x : List ℕ}
    (h : CSR G x)
    (eq : depthFirstSearch (List.ofFn (rowView n x)).toArray = some s) :
    Buckets (s.forest n) G (outgoingRows n s) := by
  have adj : GraphMinor.Compute.IsAdjListFamily G (rowView n x) := h.rows
  obtain ⟨t,e,inv,all⟩ := depthFirstSearch_spec adj
  obtain rfl := Option.some.inj (e.symm.trans eq)
  change Buckets (t.forest n) G (outgoingRows n t)
  intro v
  obtain ⟨nd,mem,keys⟩ := bucket_ok adj inv all e v
  unfold outgoingRows
  refine ⟨?_,?_,List.pairwise_map.mpr keys⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    exact fun {_ _} hi hj ne eq => ne (arcOfIdx_inj inv ((mem _).mp hi).1 ((mem _).mp hj).1 eq)
  · intro a
    rw [List.mem_map]
    constructor
    · rintro ⟨i,mi,rfl⟩
      obtain ⟨hi,src⟩ := (mem _).mp mi
      exact ⟨Fin.ext ((arcOfIdx_fst_val inv hi).trans src),
        (arcOfIdx_tree_or_back adj inv all hi).imp And.right And.right⟩
    · rintro ⟨src,good⟩
      obtain ⟨hi,arc⟩ := idxOfArc_spec adj inv all good
      refine ⟨_,(mem _).mpr ⟨hi,?_⟩,arc⟩
      rw [← arcOfIdx_fst_val inv hi,arc,src]

/-- The highest live return of any summary can be read from the
anchor or one of the two heads of the top block. -/
theorem deepest (s : Summary) (ok : s.Valid) :
    firstMax s ∈ s.nodes ∧ ∀ u ∈ s.nodes, u.depth ≤ (firstMax s).depth := by
  cases h : s.blocks with
  | nil =>
    have mem : firstMax s ∈ s.anchor := by
      simp only [firstMax,h]
      cases ha : s.anchor with
      | nil => exact False.elim (ok.1 ha)
      | cons a l => exact .head _
    simp only [Summary.nodes,h,List.flatMap_nil,List.append_nil]
    exact ⟨mem,fun u hu => ((ok.2.1 _ hu).trans (ok.2.1 _ mem).symm).le⟩
  | cons q qs =>
    have pair := ok.2.2.2.1
    rw [h,List.pairwise_cons] at pair
    have good := ok.2.2.1 q (by simp [h])
    have high : firstMax s ∈ q.nodes ∧ ∀ u ∈ q.nodes, u.depth ≤ (firstMax s).depth := by
      have upper {a : ReturnNode} {l : List ReturnNode} (ord : OrderedNodes (a::l)) :
          ∀ u ∈ a::l, u.depth ≤ a.depth := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl|m
        · exact Nat.le_refl _
        · exact (List.pairwise_cons.mp ord).1 _ m
      have ne := good.1
      have ol := good.2.1
      have or' := good.2.2.1
      simp only [firstMax,h,Block.nodes] at ne ⊢
      cases l : q.left with
      | nil =>
        cases r : q.right with
        | nil => simp [l,r] at ne
        | cons b bs =>
          rw [r] at or'
          exact ⟨.head _, upper or'⟩
      | cons a as =>
        rw [l] at ol
        cases r : q.right with
        | nil => rw [List.append_nil]; exact ⟨.head _,upper ol⟩
        | cons b bs =>
          rw [r] at or'
          dsimp only
          split
          · exact ⟨List.mem_append_right _ (.head _),fun u m =>
              (List.mem_append.mp m).elim (fun t => Nat.le_trans (upper ol _ t) (by omega)) (upper or' _)⟩
          · exact ⟨List.mem_append_left _ (.head _),fun u m =>
              (List.mem_append.mp m).elim (upper ol _) (fun t => Nat.le_trans (upper or' _ t) (by omega))⟩
    rw [Summary.nodes,h,List.flatMap_cons]
    refine ⟨List.mem_append_right _ (List.mem_append_left _ high.1),?_⟩
    intro u m
    rcases List.mem_append.mp m with a|b
    · rw [ok.2.1 u a]
      exact Nat.le_of_lt (good.2.2.2 _ high.1)
    rcases List.mem_append.mp b with g|l
    · exact high.2 _ g
    obtain ⟨q',m',r⟩ := List.mem_flatMap.mp l
    exact pair.1 q' m' _ high.1 u r

theorem maximal_return [NeZero n] {lists : Fin n → List ℕ} {s : Search}
    (valid : GraphMinor.Compute.IsAdjListFamily G lists)
    (inv : DFSInv n G lists s []) (all : ∀ v < n, s.Visited v)
    {summary : Summary} {e : Arc n}
    (rep : SummaryRep n G s (some summary) ((s.forest n).returns G e)) :
    let b := arcOfIdx n s (firstMax summary).edge
    b ∈ (s.forest n).returns G e ∧
      ∀ u ∈ (s.forest n).returns G e, (s.forest n).depth u.2 ≤ (s.forest n).depth b.2 := by
  obtain ⟨m,hi⟩ := deepest summary (rep.some_spec _ rfl).1
  have present : (firstMax summary).edge ∈ nodeSet (summaryNodes (some summary)) :=
    ⟨_,m,rfl⟩
  rw [rep.nodes_eq] at present
  refine ⟨present.2.2,?_⟩
  intro u hu
  have index := idxOfArc_mem_edgeSet valid inv all rep.sub_back hu
  rw [← rep.nodes_eq] at index
  obtain ⟨q,hq,eq⟩ := index
  have correct := rep.nodes_wf q hq
  have depth : q.depth = (s.forest n).depth u.2 := by
    rw [correct.2.2,eq,(idxOfArc_spec valid inv all (.inr (rep.sub_back hu))).2]
  rw [← depth,← (rep.nodes_wf _ m).2.2]
  exact hi q hq

/-- Read a signed bucket for any tree edge from the representative
of the child's trimmed summary. Non-tree edges are their own returns. -/
def useMax [NeZero n] (s : Search) (z : Fin n → Option Summary) (c : Coloring n) (e : Arc n) :=
  if (s.forest n).parent e.2 = some e.1 then
    match z e.2 with
    | none => Color.left
    | some q => c (arcOfIdx n s (firstMax q).edge)
  else c e

theorem signs_from_summaries [NeZero n] {lists : Fin n → List ℕ} {s : Search}
    (valid : GraphMinor.Compute.IsAdjListFamily G lists)
    (inv : DFSInv n G lists s []) (all : ∀ v < n, s.Visited v)
    (z : Fin n → Option Summary) (c : Coloring n)
    (slots : ∀ u v, (s.forest n).TreeEdge (u,v) →
      SummaryRep n G s (z v) ((s.forest n).returns G (u,v))) :
    MaxSigns (s.forest n) G c (useMax s z c) := by
  intro e ne
  by_cases tr : (s.forest n).TreeEdge e
  · have rep := slots e.1 e.2 tr
    cases h : z e.2 with
    | none =>
      have nil := rep.none_iff.mp h
      exact False.elim (ne.ne_empty nil)
    | some summary =>
      rw [h] at rep
      obtain ⟨m,d⟩ := maximal_return valid inv all rep
      refine ⟨_,m,d,?_⟩
      unfold useMax
      unfold Forest.TreeEdge at tr
      rw [ite_eq_left tr,h]
  · obtain ⟨u,m⟩ := ne
    have eq (b) (mb : b ∈ (s.forest n).returns G e) : b = e :=
      (mb.2.resolve_right (fun p => tr p.1)).2
    have me : e ∈ (s.forest n).returns G e := eq u m ▸ m
    exact ⟨e,me,fun a ma => by rw [eq a ma],by unfold Forest.TreeEdge at tr;rw [useMax,ite_eq_right tr]⟩

end DFlat.Ram.Flex
