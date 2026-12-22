module

public import TourRoot
import all GraphMinor.LRPlanarity.ContourWord

/-! Dart ids are twice the DFS edge number, plus one for the reverse
direction. The row at a vertex starts with its parent incidence and
visits each signed outgoing event with the two target lists in order. -/

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.LRPlanarity GraphMinor.LRPlanarity.SearchTree
open GraphMinor.LRPlanarity.ContourWord Undo

variable {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {color sign : Arc n → Color}
    {s : Search} {r u v : Fin n}

abbrev Token := ℕ × Bool
def Token.id (a : Token) := 2*a.1 + a.2.toNat
def Token.rev (a : Token) : Token := (a.1,!a.2)
def Token.arc (n : ℕ) [NeZero n] (s : Search) (a : Token) : Arc n :=
  if a.2 then (arcOfIdx n s a.1).swap else arcOfIdx n s a.1

def hist (s : Search) (sign : Arc n → Color) (r : Fin n) :=
  onlyBack s (visits s sign (n+1) r)

def revToken (i : ℕ) : Token := (i,true)

noncomputable def incoming (s : Search) (sign : Arc n → Color) (r u : Fin n) (side : Color) :=
  (group n s sign (hist s sign r) (tag u side)).map revToken

noncomputable def bundle (s : Search) (sign : Arc n → Color) (r : Fin n) (i : ℕ) : List Token :=
  let u := (arcOfIdx n s i).2
  if s.edges[i]!.tree then incoming s sign r u .left ++ [(i,false)] ++ incoming s sign r u .right
  else [(i,false)]

def toParent (s : Search) (v : Fin n) := (s.parentEdge[v.val]?.join).toList.map revToken

noncomputable def row (s : Search) (sign : Arc n → Color) (r v : Fin n) :=
  toParent s v ++ (RowsAt s sign v).flatMap (bundle s sign r)

def At (n : ℕ) [NeZero n] (s : Search) (v : Fin n) (a : Token) :=
  a.1 < s.edges.size ∧ (Token.arc n s a).1 = v

def dest (n : ℕ) [NeZero n] (s : Search) (a : Token) := (Token.arc n s a).2

omit [NeZero n] in
theorem sign_back {T : Forest n} (dfs : T.IsDFS G) (high : MaxSigns T G color sign)
    {e : Arc n} (b : T.BackEdge G e) : sign e = color e := by
  have non : (T.returns G e).Nonempty := ⟨e,b,.inl ⟨b,rfl⟩⟩
  obtain ⟨a,h,_,eq⟩ := high e non
  rw [eq,(h.2.resolve_right (fun h => not_treeEdge_of_backEdge dfs b h.1)).2]

theorem parent_spec (f : SearchFacts G s) (v : Fin n) :
    (∀ i ∈ toParent s v, At n s v i) ∧
      (toParent s v).map (dest n s) = ((s.forest n).parent v).toList := by
  obtain ⟨_,_,inv,all,_⟩ := f.valid
  rw [toParent]
  cases p : (s.forest n).parent v with
  | none =>
    have e : (raw s).parent[v.val]?.join = none := by
      cases h : (raw s).parent[v.val]?.join with
      | none => rfl
      | some a =>
        obtain ⟨ha,_⟩ := inv.parent_spec v a h
        have := (inv.forest_parent_some_iff ⟨a,ha⟩ v).mpr h
        change (s.forest n).parent v = some _ at this
        rw [p] at this
        contradiction
    rw [show s.parentEdge[v.val]?.join = none from (inv.root_depth v (all _ v.isLt) e).2]
    simp
  | some u =>
    have h := (inv.forest_parent_some_iff u v).mp p
    obtain ⟨i,hi,tr,src,tgt⟩ := (inv.parent_iff_edge _ v.isLt _).mp h
    have e : s.parentEdge[v.val]?.join = some i :=
      (inv.parentEdge_iff _ v.isLt _).mpr ⟨hi,tr,tgt⟩
    have back : (arcOfIdx n s i).2 = v := Fin.ext ((arcOfIdx_snd_val inv hi).trans tgt)
    have start : (arcOfIdx n s i).1 = u := Fin.ext ((arcOfIdx_fst_val inv hi).trans src)
    rw [e]
    simp [revToken,At,Token.arc,dest,show i < s.edges.size from hi,back,start]

variable [Routing n]

structure TreeData (G : SimpleGraph (Fin n)) (s : Search) (sign color : Arc n → Color)
    (r : Fin n) : Prop where
  facts : SearchFacts G s
  roots : ContourWord.roots (s.forest n) = [r]
  max : MaxSigns (s.forest n) G color sign
  rows : ∀ v, Routing.selected (s.forest n) G color v = (RowsAt s sign v).map (arcOfIdx n s)
  good : ValidContourOrder (s.forest n) G (traceOrder (s.forest n) G color)
  planes : Nonalternating (contourWord (s.forest n) (traceOrder (s.forest n) G color))

variable (d : TreeData G s sign color r)
include d

theorem history_eq :
    (hist s sign r).map (arcOfIdx n s) = traceRanks (s.forest n) G color := by
  rw [hist,visits_sources d.facts d.rows]
  change _ = (ContourWord.roots (s.forest n)).flatMap (traceEnumeration (s.forest n) G color (n+1))
  rw [d.roots,List.flatMap_singleton]

theorem incoming_spec (p : (s.forest n).parent u = some v) (side : Color) :
    (∀ a ∈ incoming s sign r u side, At n s v a) ∧
      (incoming s sign r u side).map (dest n s) =
        (targetsOf (s.forest n) G color v u side).map neighbor := by
  have rep : ∀ i ∈ hist s sign r,
      i < s.edges.size ∧ (s.forest n).BackEdge G (arcOfIdx n s i) := by
    intro i h
    obtain ⟨m,e⟩ := List.mem_filter.mp h
    have hi := ((visits_spec d.facts sign (n+1) r).2 i m).1
    refine ⟨hi,?_⟩
    rcases (d.facts.record hi).2.2 with ⟨t,_⟩|⟨_,b⟩
    · simp [t] at e
    · exact b
  constructor
  · intro a m
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
    obtain ⟨hh,code⟩ := List.mem_filter.mp (List.mem_reverse.mp hi)
    obtain ⟨lim,back⟩ := rep i hh
    have k := (tag_eq.mp (of_decide_eq_true code)).1
    have e := (route_spec _ back).1
    rw [k,p] at e
    exact ⟨lim,(Option.some.inj e).symm⟩
  · have key : ∀ a, (s.forest n).BackEdge G a →
        (s.forest n).Ancestor (routeTo (s.forest n) a) a.1 ∧
        (s.forest n).depth (routeTo (s.forest n) a) = (s.forest n).depth a.2 + 1 :=
      fun _ h => ⟨(route_spec _ h).2,depth_of_parent d.facts.dfs (route_spec _ h).1⟩
    rw [targets_by_stack d.facts.dfs color v u p _ key side,← history_eq d]
    have filters : (hist s sign r).filter (fun i => decide (keyAt n s sign i = tag u side)) =
        (hist s sign r).filter ((linkTargets (routeTo (s.forest n)) color u side) ∘ arcOfIdx n s) := by
      apply List.filter_congr
      intro i m
      simp [keyAt,linkTargets,tag_eq,sign_back d.facts.dfs d.max (rep i m).2]
    simp only [incoming,group,List.filter_map,filters,List.map_reverse,List.map_map]
    apply congrArg List.reverse
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,dest,Token.arc,revToken,↓reduceIte,sig]
    cases arcOfIdx n s i
    rfl

theorem bundle_spec {i : ℕ} (m : i ∈ RowsAt s sign v) :
    (∀ a ∈ bundle s sign r i, At n s v a) ∧
    (bundle s sign r i).map (dest n s) =
      (edgeBlock (s.forest n) G color v (arcOfIdx n s i)).map neighbor := by
  obtain ⟨hi,src⟩ := ((d.facts.row sign v).2 i).mp m
  have atId : At n s v (i,false) := ⟨hi,src⟩
  rcases (d.facts.record hi).2.2 with ⟨tr,edge,_⟩|⟨tr,back⟩
  · have child : (s.forest n).parent (arcOfIdx n s i).2 = some v :=
      edge.trans (congrArg some src)
    obtain ⟨left,l⟩ := incoming_spec d child .left
    obtain ⟨right,t⟩ := incoming_spec d child .right
    rw [edgeBlock_tree edge]
    simp only [bundle,tr,↓reduceIte,List.map_append,l,t]
    refine ⟨?_,rfl⟩
    intro a h
    simp only [List.mem_append,List.mem_singleton] at h
    rcases h with (h|rfl)|h
    · exact left a h
    · exact atId
    · exact right a h
  · rw [edgeBlock_back (not_treeEdge_of_backEdge d.facts.dfs back)]
    simp only [bundle,tr,Bool.false_eq_true,↓reduceIte,List.mem_singleton]
    refine ⟨fun _ e => e.symm ▸ atId,?_⟩
    simp [dest,Token.arc]
    cases arcOfIdx n s i
    rfl

theorem row_spec (v : Fin n) :
    (∀ a ∈ row s sign r v, At n s v a) ∧
    (row s sign r v).map (dest n s) =
      localOrder (s.forest n) (traceOrder (s.forest n) G color) v := by
  obtain ⟨loc,par⟩ := parent_spec d.facts v
  constructor
  · intro a m
    rcases List.mem_append.mp m with m|m
    · exact loc _ m
    obtain ⟨i,mi,h⟩ := List.mem_flatMap.mp m
    exact (bundle_spec d mi).1 _ h
  · rw [row,localOrder,List.map_append,par,traceOrder_eq,d.rows,List.flatMap_map,
      List.map_flatMap,List.map_flatMap]
    exact congrArg _ (List.flatMap_congr (fun _ m => (bundle_spec d m).2))

theorem row_unique (v : Fin n) : (row s sign r v).Nodup := by
  have h := localOrder_nodup d.facts.dfs d.good v
  rw [← (row_spec d v).2] at h
  exact List.Nodup.of_map _ h

theorem different_rows {v w : Fin n} (x : Token) (a : x ∈ row s sign r v)
    (b : x ∈ row s sign r w) : v = w :=
  ((row_spec d v).1 _ a).2.symm.trans ((row_spec d w).1 _ b).2

end DFlat.Ram.Flex
