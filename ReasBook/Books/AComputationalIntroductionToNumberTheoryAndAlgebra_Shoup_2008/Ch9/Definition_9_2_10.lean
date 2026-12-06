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

/-- The first loop is geometric with p=1/2 and the conditional second loop geometric with p=2^-k. -/
theorem two_loop_conditional_distribution (k j : ℕ) (hk : 1 ≤ k) :
    sourceTwoLoopLaw.toMeasure.real {o | o.1 = k} = (2 : ℝ) ^ (-(k : ℤ)) ∧
    sourceTwoLoopLaw.toMeasure.real {o | o.1 = k ∧ o.2 = j + 1} /
      sourceTwoLoopLaw.toMeasure.real {o | o.1 = k} =
        (1 - ((2 : ℝ) ^ k)⁻¹)^j * ((2 : ℝ)^k)⁻¹ ∧
    (∫⁻ o, (o.1 : ℝ≥0∞) ∂sourceTwoLoopLaw.toMeasure) = 2 ∧
    (∑' j : ℕ, (j + 1 : ℝ≥0∞) * sourceTwoLoopLaw (k,j+1)) /
      (∑' j : ℕ, sourceTwoLoopLaw (k,j+1)) = (2 : ℝ≥0∞)^k ∧
    (∫⁻ o, (o.2 : ℝ≥0∞) ∂sourceTwoLoopLaw.toMeasure) = ⊤ := by sorry

end AntStatements.Ch9
