import CellSweep
import ColoringTimeBound

namespace DFlat.Ram
open GraphMinor.Compute (inArr outArr)
open GraphMinor.Compute renaming Cmd → WordRAMProgram, State → WordRAMState, Exec → WordRAMExec
open scoped Asymptotics

/-- Theorem 1.1 of Inoue et al., arXiv:2603.24880v4.
A single deterministic program in GraphMinor's word-RAM model four-colors
planar graphs in `O(n log n)` steps.

The input array contains the compressed sparse row (CSR) encoding:
the vertex and edge counts, `n + 1` offsets into the concatenated neighbor
lists, and the neighbor lists. The order within each neighbor list is arbitrary. -/
theorem planar_four_coloring_in_nlogn :
    ∃ (program : WordRAMProgram), ∃ wordSizeFactor ≥ 1, ∃ (stepBound : ℕ → ℕ),
      -- stepBound is O(n log n)
      (Nat.cast ∘ stepBound : ℕ → ℝ) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) * Real.log n) ∧
      ∀ (n : ℕ) (graph : SimpleGraph (Fin n)) (csrWords : List ℕ) (initial : WordRAMState),
        let wordWidth := wordSizeFactor * (Nat.log 2 (n + 2) + 1)
        Nonempty (GraphMinor.HP25.PlaneEmbedding graph Set.univ) →
        CSR graph csrWords →
        initial.arrs inArr = csrWords →
          ∃ (final : WordRAMState), ∃ steps ≤ stepBound n,
            WordRAMExec wordWidth program initial final steps ∧
            -- The output of the program represents a valid four-coloring of the input graph
            ∃ color : Fin n → Fin 4,
              final.arrs outArr = List.ofFn (fun vertex => (color vertex).val) ∧
              ∀ u v, graph.Adj u v → color u ≠ color v :=
  Recovery.DriverLoop.four_coloring_program_correct.with_asymptotic_bound

end DFlat.Ram
