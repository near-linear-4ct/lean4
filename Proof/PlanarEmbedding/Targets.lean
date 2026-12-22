module

public import Signs

/-! Reversing the source traversal produces each target list in the
desired order. At a back edge from u to v, the key of the list is
the DFS ancestor of u at depth d(v)+1, together with the computed sign.
No sorting or repeated scan of the global contour is needed. -/

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.LRPlanarity GraphMinor.LRPlanarity.SearchTree
open GraphMinor.LRPlanarity.ContourWord

variable {n : ℕ} {T : Forest n} {G : SimpleGraph (Fin n)} {color : Coloring n}
variable [Routing n]

theorem ranks_spec (dfs : T.IsDFS G) (color : Coloring n) :
    (traceRanks T G color).Nodup ∧ ∀ a, a ∈ traceRanks T G color ↔ T.BackEdge G a := by
  rw [traceRanks_eq]
  have ok := isPortWord dfs (validContourOrder_signed dfs color)
  refine ⟨ok.1.filterMap (fun a b u p q => sourceEdge_inj a b u p q),?_⟩
  intro a
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨b,_|_⟩,h,e⟩
    · contradiction
    · exact Option.some.inj e ▸ (ok.2 _).mp h
  · exact fun m => ⟨⟨a,true⟩,(ok.2 _).mpr m,rfl⟩

def sig (b : Arc n) : ContourEvent n := .port ⟨b,false⟩

theorem targets_reverse (dfs : T.IsDFS G) (color : Coloring n) (v w : Fin n) (side : Color)
    (choose : Arc n → Bool)
    (spec : ∀ a, T.BackEdge G a → (choose a ↔ a.2 = v ∧ T.Ancestor w a.1 ∧ color a = side)) :
    targetsOf T G color v w side = ((traceRanks T G color).filter choose).reverse.map sig := by
  obtain ⟨nd,mem⟩ := ranks_spec dfs color
  let l := traceRanks T G color
  let t := targetsOf T G color v w side
  let rank := fun ev : ContourEvent n => match ev with
    | .child _ => 0
    | .port p => l.idxOf p.edge
  let R := fun a b => rank b < rank a
  let _ : Std.Irrefl R := ⟨fun _ => Nat.lt_irrefl _⟩
  let _ : Std.Antisymm R := ⟨fun _ _ a b => False.elim (Nat.lt_asymm a b)⟩
  have dec : t.Pairwise R := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    have at_i : t[i] ∈ t := List.getElem_mem hi
    have at_j : t[j] ∈ t := List.getElem_mem hj
    obtain ⟨a,ha,_,_,_,ei⟩ := mem_targetsOf.mp at_i
    obtain ⟨b,hb,_,_,_,ej⟩ := mem_targetsOf.mp at_j
    have unique : t.Nodup := nodup_targetsOf _ _ _
    have lt : t.idxOf t[i] < t.idxOf t[j] := by
      rw [unique.idxOf_getElem i hi,unique.idxOf_getElem j hj]
      exact ij
    rw [ei] at at_i lt ⊢
    rw [ej] at at_j lt ⊢
    change l.idxOf b < l.idxOf a
    apply Nat.lt_of_le_of_ne (rank_le_of_targetsOf at_i at_j lt)
    intro eq
    have same := (List.idxOf_inj ((mem b).mpr hb)).mp eq
    rw [same] at lt
    exact Nat.lt_irrefl _ lt
  have inc : l.Pairwise (fun a b => l.idxOf a < l.idxOf b) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    rw [nd.idxOf_getElem i hi,nd.idxOf_getElem j hj]
    exact ij
  apply List.Pairwise.eq_of_mem_iff dec
  · rw [List.pairwise_map,List.pairwise_reverse]
    exact inc.filter choose
  · intro ev
    rw [mem_targetsOf,List.mem_map]
    constructor
    · rintro ⟨a,ha,h₁,h₂,h₃,rfl⟩
      exact ⟨a,List.mem_reverse.mpr (List.mem_filter.mpr
        ⟨(mem a).mpr ha,(spec a ha).mpr ⟨h₁,h₂,h₃⟩⟩),rfl⟩
    · rintro ⟨a,m,rfl⟩
      obtain ⟨x,y⟩ := List.mem_filter.mp (List.mem_reverse.mp m)
      have ha := (mem a).mp x
      obtain ⟨p,q,r⟩ := (spec a ha).mp y
      exact ⟨a,ha,p,q,r,rfl⟩

omit [Routing n] in
theorem stack_key (dfs : T.IsDFS G) (v w : Fin n) (parent : T.parent w = some v)
    (e : Arc n) (back : T.BackEdge G e) (key : Fin n)
    (anc : T.Ancestor key e.1) (rank : T.depth key = T.depth e.2 + 1) :
    key = w ↔ e.2 = v ∧ T.Ancestor w e.1 := by
  have depth := depth_of_parent dfs parent
  constructor
  · rintro rfl
    have near : T.Ancestor v e.1 := ancestor_trans (ancestor_of_parent parent) anc
    exact ⟨Forest.eq_of_ancestor_of_depth_eq dfs back.2.1 near (by omega),anc⟩
  · rintro ⟨h,k⟩
    rw [h] at rank
    exact Forest.eq_of_ancestor_of_depth_eq dfs anc k (by omega)

def linkTargets (key : Arc n → Fin n) (color : Coloring n)
    (w : Fin n) (side : Color) (a : Arc n) : Bool :=
  decide (key a = w ∧ color a = side)

theorem targets_by_stack (dfs : T.IsDFS G) (color : Coloring n)
    (v w : Fin n) (parent : T.parent w = some v)
    (key : Arc n → Fin n)
    (lookup : ∀ a, T.BackEdge G a → T.Ancestor (key a) a.1 ∧
      T.depth (key a) = T.depth a.2+1) (side : Color) :
    targetsOf T G color v w side =
      ((traceRanks T G color).filter (linkTargets key color w side)).reverse.map sig := by
  apply targets_reverse dfs
  intro a ha
  obtain ⟨anc,rank⟩ := lookup a ha
  rw [linkTargets,decide_eq_true_eq,stack_key dfs v w parent a ha _ anc rank,and_assoc]

end DFlat.Ram.Flex
