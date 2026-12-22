import DFlat.Recurrence.Time
import RamReduction

/-! Charge the actual costs of a finite recursive execution to the size
fourColoringTimeScale of its calls, then use the bound in the word RAM reduction. -/

namespace DFlat.Recurrence

/-- A certificate indexed by the root size and total cost. Each child entry
contains its own size and cost, and contributes once to the parent cost.
A leaf can use `Branch.terminal` with the empty list. -/
inductive CallTreeCost (A K : Nat) : Nat → Nat → Prop where
  | node {n localCost : Nat} {children : List (Nat × Nat)}
      (localBound : localCost ≤ frame A n)
      (branch : Branch K n (children.map Prod.fst))
      (subtrees : ∀ child ∈ children, CallTreeCost A K child.1 child.2) :
      CallTreeCost A K n (localCost + (children.map Prod.snd).sum)

private theorem sum_child_costs (scale : Nat) (children : List (Nat × Nat))
    (bound : ∀ child ∈ children, child.2 ≤ child.1 * scale) :
    (children.map Prod.snd).sum ≤ (children.map Prod.fst).sum * scale := by
  induction children with
  | nil => simp
  | cons child rest ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (bound child List.mem_cons_self)
      (ih (fun next mem => bound next (List.mem_cons_of_mem _ mem)))

/-- Structural induction accounts for every direct child, including repeated
sizes and the empty child list at a leaf. -/
theorem CallTreeCost.time_bound {A K n cost : Nat} (tree : CallTreeCost A K n cost)
    (hk : 0 < K) : cost ≤ frame (A * (2*K)) n := by
  induction tree with
  | @node n localCost children localBound branch subtrees ih =>
    have shrink := branch.shrink hk
    have sizes_le : (children.map Prod.fst).sum ≤ n :=
      Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans shrink) (by omega)
    have childBound : (children.map Prod.snd).sum ≤
        (A * (2*K)) * (children.map Prod.fst).sum * (n.log2 + 1) := by
      rw [Nat.mul_assoc (A * (2*K)), Nat.mul_left_comm (A * (2*K))]
      apply sum_child_costs
      intro child mem
      have size_le : child.1 ≤ n := (List.le_sum_of_mem (List.mem_map_of_mem mem)).trans sizes_le
      have log_le : child.1.log2 ≤ n.log2 := by
        simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b := 2) size_le)
      apply Nat.le_trans (ih child mem)
      rw [← Nat.mul_assoc child.1, Nat.mul_comm child.1 (A * (2*K))]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right log_le _)
    apply Nat.le_trans (Nat.add_le_add localBound childBound)
    unfold frame
    rw [← Nat.add_mul, Nat.add_comm, Nat.mul_assoc A (2*K), ← Nat.mul_add,
      Nat.mul_assoc A (2*K)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A shrink)

end DFlat.Recurrence

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane

/-- The fixed program produces a proper coloring and admits a call-tree
certificate covering its execution cost on every triangulation input. -/
def TriangulationTreeSpec (P : Cmd) (A K c : Nat) : Prop :=
  ∀ n m f, ∀ R : Rotation n m f, 4 ≤ n+1 → R.Triangulated →
    ∀ w, wordSize c (n+1) ≤ w → ∀ s : State, s.regs 30 = n+1 →
      Endpoints s R → Arrays s R → Degrees s R →
        ∃ t k cost, Exec w P s t k ∧ k ≤ cost ∧ Recurrence.CallTreeCost A K (n+1) cost ∧
          ∃ paint : Fin (n+1) → Fin 4,
            t.arrs outArr = List.ofFn (fun i => (paint i).val) ∧
            Outside.Coloring R.H paint

private theorem frame_le_budget (C N : Nat) : Recurrence.frame C N ≤ C * fourColoringTimeScale N := by
  rw [Recurrence.frame, fourColoringTimeScale, ← Nat.mul_assoc, Nat.log2_eq_log_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.le_succ _))
    (Nat.add_le_add_right (Nat.log_mono_right (by omega)) _)

/-- The solver uses the original program and the uniform time constant
`max 1 (A * (2*K))`. -/
theorem triangulationSolver_of_tree {P : Cmd} {A K c : Nat} (hk : 0 < K) (hc : 1 ≤ c)
    (solve : TriangulationTreeSpec P A K c) : TriangulationSolver := by
  let C := max 1 (A * (2*K))
  refine ⟨P,C,c,le_max_left _ _,hc,?_⟩
  intro n m f R big tri w width s size ends arrays deg
  obtain ⟨t,k,cost,run,covered,tree,output⟩ := solve n m f R big tri w width s size ends arrays deg
  have bound := (tree.time_bound hk).trans (frame_le_budget _ _)
  have expand := Nat.mul_le_mul_right (fourColoringTimeScale (n+1)) (le_max_right 1 (A * (2*K)))
  exact ⟨t,k,run,covered.trans (bound.trans expand),output⟩

theorem target_of_triangulation_tree {P : Cmd} {A K c : Nat} (hk : 0 < K) (hc : 1 ≤ c)
    (solve : TriangulationTreeSpec P A K c) : HasNLogNFourColoringAlgorithm :=
  target_of_triangulation (triangulationSolver_of_tree hk hc solve)

end DFlat.Ram.Physical
