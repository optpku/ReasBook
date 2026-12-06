/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace AntStatements.Ch8

/-- Selection changes the prior, so the population posterior cannot be substituted.
Both test rates remain strictly positive, as in the source example. -/
theorem riskPrior_not_population_analysis (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1)
    (hchanged : q ≠ 1 / 100) :
    ((98 / 100) * q) / ((98 / 100) * q + (5 / 100) * (1 - q)) ≠ 98 / 593 := by sorry

end AntStatements.Ch8
