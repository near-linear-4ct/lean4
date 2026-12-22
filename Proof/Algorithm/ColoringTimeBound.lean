import Ram.SpecificationLemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace DFlat.Ram
open Filter GraphMinor.Compute
open scoped Asymptotics

private theorem fourColoringTimeScale_isBigO :
    (fun n : ℕ => (fourColoringTimeScale n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) * Real.log n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨6 / Real.log 2, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hnReal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logTwoLe : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hnReal
  have powLe : (2 : ℝ) ^ Nat.log 2 (n + 2) ≤ (n : ℝ) + 2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
  have logPowLe := Real.log_le_log (by positivity) powLe
  rw [Real.log_pow] at logPowLe
  have logAddLe : Real.log ((n : ℝ) + 2) ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (n : ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) (by linarith)
  have logScaleLe :
      (Nat.log 2 (n + 2) : ℝ) + 1 ≤ (3 / Real.log 2) * Real.log n := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ logTwoPos).2
    rw [add_mul, one_mul]
    linarith
  change ‖(fourColoringTimeScale n : ℝ)‖ ≤ (6 / Real.log 2) * ‖(n : ℝ) * Real.log n‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (logTwoPos.le.trans logTwoLe))]
  simp only [fourColoringTimeScale, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc
    ((n : ℝ) + 1) * ((Nat.log 2 (n + 2) : ℝ) + 1)
      ≤ (2 * (n : ℝ)) * ((3 / Real.log 2) * Real.log n) :=
        mul_le_mul (by linarith) logScaleLe (by positivity) (by positivity)
    _ = (6 / Real.log 2) * ((n : ℝ) * Real.log n) := by ring

theorem HasNLogNFourColoringAlgorithm.with_asymptotic_bound
    (correct : HasNLogNFourColoringAlgorithm) :
    ∃ (program : Cmd), ∃ wordSizeFactor ≥ 1, ∃ (stepBound : ℕ → ℕ),
      (Nat.cast ∘ stepBound : ℕ → ℝ) =O[atTop] (fun n : ℕ => (n : ℝ) * Real.log n) ∧
      ∀ (n : ℕ) (graph : SimpleGraph (Fin n)) (csrWords : List ℕ) (initial : State),
        Planar graph →
        CSR graph csrWords →
        initial.arrs inArr = csrWords →
          ∃ (final : State), ∃ steps ≤ stepBound n,
            Exec (wordSize wordSizeFactor n) program initial final steps ∧
            IsFourColoringOutput graph (final.arrs outArr) := by
  obtain ⟨program, timeConstant, wordSizeFactor, _, wordPositive, run⟩ := correct
  refine ⟨program, wordSizeFactor, wordPositive, fun n => timeConstant * fourColoringTimeScale n,
    ?_, ?_⟩
  · simpa only [Function.comp_def, Nat.cast_mul] using
      fourColoringTimeScale_isBigO.const_mul_left (timeConstant : ℝ)
  · intro n graph csrWords initial planar csr initialWords
    obtain ⟨final, steps, execution, withinBound, output⟩ :=
      run ⟨n, graph, csrWords, planar, csr⟩ initial initialWords
    exact ⟨final, steps, withinBound, execution, output⟩

end DFlat.Ram
