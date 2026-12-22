import DFlat.Plane.Decompose

/-! Charge the recursive calls in the tree's preorder and compare them
with the calls made in the implementation's processing order. -/
namespace DFlat.Plane.Rotation.Laminar
open Recurrence Recurrence.Tree

/-- The recursion threshold of §13.3, applied to the actual modified
size of a cell. -/
def cellBig (N rings size : Nat) : Bool :=
  decide (100 * (N+7*rings) < size*rings)

/-- Pair every recursive input size with its actual running time. -/
def cellCalls {α : Type} (N rings : Nat) (size cost : α → Nat) (order : List α) :
    List (Nat × Nat) :=
  (order.filter (fun c => cellBig N rings (size c))).map (fun c => (size c,cost c))

theorem cellCalls_perm {α : Type} {order cs : List α} (perm : order.Perm cs)
    (N rings : Nat) (size cost : α → Nat) :
    (cellCalls N rings size cost order).Perm (cellCalls N rings size cost cs) :=
  (perm.filter _).map _

theorem cellCalls_sizes {α β : Type} (N rings : Nat) (size cost : Cell α β → Nat)
    (order : List (Cell α β)) :
    (cellCalls N rings size cost order).map Prod.fst = recursive N rings size order := by
  rw [cellCalls,recursive,List.map_map,List.filter_map]
  rfl

private theorem cell_small_size {K N rings size : Nat} (many : N ≤ K*rings) (pos : 0 < rings)
    (small : cellBig N rings size = false) : size ≤ 100*(K+7) := by
  have le : size*rings ≤ 100*(N+7*rings) := Nat.le_of_not_gt (of_decide_eq_false small)
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc,Nat.add_mul]
  exact Nat.le_trans le (Nat.mul_le_mul_left 100 (Nat.add_le_add_right many _))

private theorem perm_sum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  simp only [List.sum_eq_foldr]
  exact p.foldr_eq' (f:=Nat.add) (fun x _ y _ z => Nat.add_left_comm y x z) 0

variable {n e f K : Nat} {G : Rotation n e f} {L : List (List (Dart e))}
  {root : Fin (n+1)} {D : Domains n L} {cs order : List (Part n L)}

/-- The branch is certified in the original preorder. The two lists of
size and cost pairs preserve which cost belongs to each recursive size. -/
structure CellTime (D : Domains n L) (K : Nat) (cs order : List (Part n L))
    (size cost : Part n L → Nat) : Prop where
  branch : Branch K (n+1) ((cellCalls (n+1) L.length size cost cs).map Prod.fst)
  calls_perm :
    (cellCalls (n+1) L.length size cost order).Perm (cellCalls (n+1) L.length size cost cs)
  cost_sum :
    ((cellCalls (n+1) L.length size cost order).map Prod.snd).sum =
      ((cellCalls (n+1) L.length size cost cs).map Prod.snd).sum
  large_size : ∀ c ∈ order, cellBig (n+1) L.length (size c) = true → 0 < size c ∧ size c < n+1
  small_size : ∀ c ∈ order, cellBig (n+1) L.length (size c) = false → size c ≤ 100*(K+7)
  size_sum : (order.map size).sum ≤ n+1+7*L.length
  ceiling_sum : (order.map (ceiling D.rim)).sum ≤ n+1+7*L.length

theorem Decomposition.cell_time (d : Decomposition G L root D cs)
    (many : n+1 ≤ K*L.length) (size cost : Part n L → Nat)
    (fits : ∀ c ∈ cs, size c ≤ ceiling D.rim c) (perm : order.Perm cs) :
    CellTime D K cs order size cost := by
  have density : 0 < K := by
    apply Nat.pos_of_ne_zero
    intro h
    subst K
    simp at many
  have hasRings : 0 < L.length := by
    apply Nat.pos_of_ne_zero
    intro h
    simp [h] at many
  obtain ⟨branch,_,_,sizes⟩ := d.shrink many size fits
  obtain ⟨_,_,_,ceilings⟩ := d.shrink many (ceiling D.rim) (fun _ _ => Nat.le_refl _)
  have calls := cellCalls_perm perm (n+1) L.length size cost
  refine ⟨?_,calls,perm_sum (calls.map Prod.snd),?_,?_,?_,?_⟩
  · rwa [cellCalls_sizes]
  · intro c hc big
    have mem : size c ∈ recursive (n+1) L.length size cs :=
      List.mem_filter.mpr ⟨List.mem_map_of_mem (perm.mem_iff.mp hc),big⟩
    exact branch.child density (Nat.succ_pos n) mem
  · exact fun _ _ h => cell_small_size many hasRings h
  · rw [perm_sum (perm.map size)]
    exact sizes
  · rw [perm_sum (perm.map (ceiling D.rim))]
    exact ceilings

end DFlat.Plane.Rotation.Laminar
