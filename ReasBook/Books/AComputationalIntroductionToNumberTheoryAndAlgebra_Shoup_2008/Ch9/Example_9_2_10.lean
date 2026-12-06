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

/-- Recovered complete Example9.9: the two repeat loops have the actual joint first-hit law. -/
theorem two_repeat_loops_halting_and_runtime :
    sourceTwoLoopLaw.toMeasure {o | 0 < o.1 ∧ 0 < o.2} = 1 ∧
    (∫⁻ o, (o.1 : ℝ≥0∞) ∂sourceTwoLoopLaw.toMeasure) = 2 ∧
    (∫⁻ o, (o.2 : ℝ≥0∞) ∂sourceTwoLoopLaw.toMeasure) = ⊤ ∧
    (∫⁻ o, (o.1 + o.2 : ℝ≥0∞) ∂sourceTwoLoopLaw.toMeasure) = ⊤ := by sorry

end AntStatements.Ch9
