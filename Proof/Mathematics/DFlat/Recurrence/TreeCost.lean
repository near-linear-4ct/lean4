import DFlat.Recurrence.Tree

/-! Relate the labelled cycle decomposition to the numeric budget in
§13.3. Neither the large-component threshold nor the child sizes are
chosen independently of the actual modified cells. -/
namespace DFlat.Recurrence.Tree

variable {α β : Type} {rim : β → Rim} {todo : List (Option β)}
    {cs : List (Cell α β)} {K : Nat}

/-- Original vertices and separating rings are counted in different
lists. Each non-root cell consumes one child label. -/
theorem Layout.length (layout : Layout rim todo cs) :
    cs.length = (cs.flatMap Cell.kids).length + todo.length := by
  induction layout with
  | nil => rfl
  | @cons c rest cells _ _ ih =>
    simp only [List.length_cons,List.length_append,List.length_map,List.flatMap_cons] at ih ⊢
    omega

theorem Layout.forget (layout : Layout rim todo cs) (size : Cell α β → Nat)
    (fits : ∀ c ∈ cs, size c ≤ ceiling rim c) :
    ∃ ps, Forest (todo.map (tag rim)) ps ∧ ps.map Piece.size = cs.map size ∧
      ps.map Piece.own = cs.map (fun c => c.own.length) ∧
      ps.map Piece.rim = cs.map (fun c => tag rim c.key) ∧
      ps.map Piece.kids = cs.map (fun c => c.kids.map rim) := by
  induction layout with
  | nil => exact ⟨[],.nil,rfl,rfl,rfl,rfl⟩
  | @cons c todo cs valid _ ih =>
    obtain ⟨ps,next,sz,own,outer,kids⟩ := ih (fun a m => fits a (List.mem_cons_of_mem _ m))
    have children : (c.kids.map some ++ todo).map (tag rim) =
        c.kids.map rim ++ todo.map (tag rim) := by
      simp only [List.map_append,List.map_map]
      rfl
    rw [children] at next
    let p : Piece := {
      rim := tag rim c.key
      kids := c.kids.map rim
      proper := by
        intro r hr
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
        exact valid.1 b hb
      own := c.own.length
      disjoint := by rw [List.length_map]; exact valid.2.1
      leaf := by
        intro h
        have bound := valid.2.2 (List.map_eq_nil_iff.mp h)
        cases e : tag rim c.key <;> simp only [e,Floor] at bound ⊢ <;> trivial
      size := size c
      modified := fits c List.mem_cons_self }
    refine ⟨p::ps,Forest.cons (p:=p) (todo:=todo.map (tag rim)) (ps:=ps) next,?_,?_,?_,?_⟩ <;>
      simp only [List.map_cons,sz,own,outer,kids] <;> rfl

/-- The number and order of the modified sizes are preserved, and the
budget counts exactly one cycle per non-root cell. -/
theorem Layout.forest (layout : Layout rim [none] cs) (size : Cell α β → Nat)
    (fits : ∀ c ∈ cs, size c ≤ ceiling rim c) :
    ∃ ps, Forest [.root] ps ∧ ps.map Piece.size = cs.map size ∧
      total Piece.own ps = (cs.flatMap Cell.own).length ∧
      cycles ps = (cs.flatMap Cell.kids).length := by
  obtain ⟨ps,h,sz,own,_⟩ := layout.forget size fits
  refine ⟨_,h,sz,?_,?_⟩
  · rw [total,own,List.length_flatMap]
  · have eq : ps.length = cs.length := by
      simpa only [List.length_map] using congrArg List.length sz
    have count := count_root h
    have children := layout.length
    rw [List.length_singleton] at children
    omega

/-- The sizes actually passed to recursive calls, in traversal order. -/
def recursive (n c : Nat) (size : Cell α β → Nat) (cs : List (Cell α β)) :=
  (cs.map size).filter (fun m => 100 * (n + 7*c) < m*c)

theorem recursive_eq {ps : List Piece} {size : Cell α β → Nat}
    (n c : Nat) (eq : ps.map Piece.size = cs.map size) :
    recursive n c size cs = large n c ps := by
  rw [recursive,← eq,large]
  clear eq
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : 100 * (n+7*c) < p.size*c
    · simp [big,h]; simpa only [big] using ih
    · simp [big,h]; simpa only [big] using ih

/-- Numerical interface to Branch.cut, including its shrinkage bound.
The constant K may be any valid density denominator. Positivity follows
from the existence of at least one ring and the local vertex budget. -/
theorem Layout.cost (layout : Layout rim [none] cs) (size : Cell α β → Nat)
    (fits : ∀ c ∈ cs, size c ≤ ceiling rim c)
    (pos : 0 < (cs.flatMap Cell.kids).length)
    (many : (cs.flatMap Cell.own).length ≤ K * (cs.flatMap Cell.kids).length) :
    let N := (cs.flatMap Cell.own).length
    let c := (cs.flatMap Cell.kids).length
    ∃ ps, Forest [.root] ps ∧ ps.map Piece.size = cs.map size ∧
      total Piece.own ps = N ∧ cycles ps = c ∧
      Branch K N (large N c ps) ∧
      2*K*(large N c ps).sum + N ≤ 2*K*N ∧
      2*(large N c ps).sum + c ≤ 2*N ∧
      total Piece.size ps ≤ N + 7*c ∧
      quadratic N c ps ≤ (100 * (K+7) * 8) * N := by
  obtain ⟨ps,h,sz,own,kids⟩ := layout.forest size fits
  refine ⟨ps,h,sz,own,kids,?_⟩
  rw [← own,← kids] at many ⊢
  rw [← kids] at pos
  have hk : 0 < K := by
    have lower := owned ps
    cases K with
    | zero => rw [Nat.zero_mul] at many; omega
    | succ => omega
  have cut := Branch.cut h pos many
  have b := budget h pos
  exact ⟨cut,cut.shrink hk,b.2.2.2,b.1,small_total h pos many⟩

theorem Layout.branch (layout : Layout rim [none] cs) (size : Cell α β → Nat)
    (fits : ∀ c ∈ cs, size c ≤ ceiling rim c)
    (pos : 0 < (cs.flatMap Cell.kids).length)
    (many : (cs.flatMap Cell.own).length ≤ K * (cs.flatMap Cell.kids).length) :
    let N := (cs.flatMap Cell.own).length
    let c := (cs.flatMap Cell.kids).length
    Branch K N (recursive N c size cs) ∧
      2*K*(recursive N c size cs).sum + N ≤ 2*K*N := by
  obtain ⟨ps,_,sz,_,_,cut,shrink,_⟩ := layout.cost size fits pos many
  dsimp only
  rw [recursive_eq _ _ sz]
  exact ⟨cut,shrink⟩

end DFlat.Recurrence.Tree
