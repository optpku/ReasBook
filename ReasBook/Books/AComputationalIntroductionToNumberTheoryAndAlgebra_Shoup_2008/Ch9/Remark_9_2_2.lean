/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceExecutionModels
public import Mathlib.Probability.Distributions.Geometric
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- The first loop counts the first positive-indexed head; no zero-based first-hit contradiction. -/
def sourceFirstHeadWord (n : ℕ) : List Bool := List.replicate n false ++ [true]

theorem first_head_word_and_counter :
    (∀ n, (sourceFirstHeadWord n).length = n + 1 ∧
      sourceWordWeight (sourceFirstHeadWord n) = (2 : ℝ≥0∞)^(-((n+1 : ℕ) : ℤ))) ∧
    (∫⁻ n, (n + 1 : ℝ≥0∞) ∂sourceFairCoinTrials.toMeasure) = 2 := by sorry

end AntStatements.Ch9
