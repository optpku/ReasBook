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

/-- Exact infinite total-expectation calculation for Example9.9, with all terms nonnegative. -/
theorem two_loop_infinite_expectation_calculation :
    (∫⁻ o, (o.2 : ℝ≥0∞) ∂sourceTwoLoopLaw.toMeasure) =
      ∑' k : ℕ, (2 : ℝ≥0∞)^(k+1) * (2 : ℝ≥0∞)^(-((k+1 : ℕ) : ℤ)) ∧
    (∑' k : ℕ, (2 : ℝ≥0∞)^(k+1) * (2 : ℝ≥0∞)^(-((k+1 : ℕ) : ℤ))) =
      ∑' k : ℕ, (1 : ℝ≥0∞) ∧
    (∑' k : ℕ, (1 : ℝ≥0∞)) = ⊤ := by sorry

end AntStatements.Ch9
