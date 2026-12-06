/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceExecutionModels
public import Mathlib.Probability.Distributions.Geometric
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- The actual first-head count has mean2; any implementation bounded by c instructions per iteration has mean≤2c. -/
theorem fair_coin_loop_expected_time :
    (∫⁻ k, (k + 1 : ℝ≥0∞) ∂sourceFairCoinTrials.toMeasure) = 2 ∧
    ∀ (Z : ℕ → ℕ) (c : ℕ), (∀ k, Z k ≤ c * (k + 1)) →
      (∫⁻ k, (Z k : ℝ≥0∞) ∂sourceFairCoinTrials.toMeasure) ≤ 2 * c := by sorry

/-- The recorded first-head count and actual accumulated instruction cost are tied in one finite RAM implementation. -/
theorem fair_coin_loop_actual_program :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d c : ℕ, 0 < C ∧ 0 < c ∧
      ANTLocal.RandomIntRAM.ExpectedWithin program []
        (fun out => ∃ n : ℕ, 1 ≤ n ∧ out = [(n : ℤ)]) (2 * c : ℝ≥0∞) C d ∧
      (∀ n : ℕ, 1 ≤ n →
        ANTLocal.RandomIntRAM.outcomeProbability program ANTLocal.RandomIntRAM.noOracles []
          (fun out => out = [(n : ℤ)]) = (2 : ℝ≥0∞)^(-(n : ℤ))) ∧
      (∀ fuel state,
        state ∈ (ANTLocal.RandomIntRAM.run program ANTLocal.RandomIntRAM.noOracles [] fuel).support →
        state.status = .done → ∃ n : ℕ, 1 ≤ n ∧
          ANTLocal.IntRAM.outputMatches state.core.memory [(n : ℤ)] ∧ state.time ≤ c * n) := by sorry

end AntStatements.Ch9
