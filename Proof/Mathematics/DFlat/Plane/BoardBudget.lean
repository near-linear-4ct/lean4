import DFlat.Plane.BoardSize

/-! Each hub adds one vertex. A list of weighted witnesses bounds that
increase when it covers every hub face. -/

namespace DFlat.Plane.Tile.Board

variable {n e f : Nat} {G : Rotation n e f} (B : Board G)

theorem vertices_length : B.vertices.length =
    n+1 + ((List.finRange (f+1)).filter fun j => hub (B.kind j)).length := by
  simp only [vertices, List.length_append, List.length_map, List.length_finRange]

private theorem length_filterMap_le_weight {α β : Type} (xs : List α)
    (pick : α → Option β) (w : α → Nat)
    (positive : ∀ x ∈ xs, ∀ y, pick x = some y → 1 ≤ w x) :
    (xs.filterMap pick).length ≤ (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have rest := ih (fun a mem => positive a (List.mem_cons_of_mem _ mem))
    cases eq : pick x with
    | none =>
      simp [eq]
      omega
    | some y =>
      have head := positive x List.mem_cons_self y eq
      simp [eq]
      omega

/-- Each witness contributes at most one covered hub, even when several
witnesses choose the same face. -/
theorem vertices_le_weight {α : Type} (xs : List α) (face : α → Option (J f)) (w : α → Nat)
    (cover : ∀ j, hub (B.kind j) = true → ∃ x ∈ xs, face x = some j)
    (positive : ∀ x ∈ xs, ∀ j, face x = some j → hub (B.kind j) = true → 1 ≤ w x) :
    B.vertices.length ≤ n+1+(xs.map w).sum := by
  let hubs := (List.finRange (f+1)).filter fun j => hub (B.kind j)
  let pick (x : α) := (face x).filter fun j => hub (B.kind j)
  have sub : hubs ⊆ xs.filterMap pick := by
    intro j mem
    have isHub : hub (B.kind j) = true := (List.mem_filter.mp mem).2
    obtain ⟨x,hx,eq⟩ := cover j isHub
    exact List.mem_filterMap.mpr ⟨x,hx,by simp [pick,eq,isHub]⟩
  have nd : hubs.Nodup := (List.nodup_finRange _).filter _
  have count := nd.length_le_of_subset sub
  have cost : (xs.filterMap pick).length ≤ (xs.map w).sum := by
    apply length_filterMap_le_weight
    intro x hx j hj
    cases eq : face x with
    | none => simp [pick,eq] at hj
    | some z =>
      have ⟨same,isHub⟩ : z = j ∧ hub (B.kind j) = true := by simpa [pick,eq] using hj
      subst j
      exact positive x hx z eq isHub
  rw [B.vertices_length]
  exact Nat.add_le_add_left (Nat.le_trans count cost) _

end DFlat.Plane.Tile.Board
