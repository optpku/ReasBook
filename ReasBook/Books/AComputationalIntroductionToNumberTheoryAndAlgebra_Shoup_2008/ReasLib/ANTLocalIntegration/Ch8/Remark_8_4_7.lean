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


/-- The computation following Example 8.31 separates the individual Bernoulli moments and their sums. -/
theorem bernoulli_individual_and_sum_moments {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (X : Fin n → Ω → ℝ)
    (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hsuccess : ∀ i, μ.real {ω | X i ω = 1} = p) (hind : iIndepFun X μ) :
    (∀ i, (∫ ω, X i ω ∂μ) = p ∧ variance (X i) μ = p * (1 - p)) ∧
    (∫ ω, ∑ i, X i ω ∂μ) = n * p ∧
      variance (fun ω => ∑ i, X i ω) μ = n * p * (1 - p) := by sorry

end AntStatements.Ch8
