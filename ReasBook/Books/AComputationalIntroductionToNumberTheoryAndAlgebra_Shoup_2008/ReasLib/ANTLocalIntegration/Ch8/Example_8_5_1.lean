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


/-- Printed Example 8.33. Ten thousand fair flips have expected count5000 and upper-tail bound exp(-100). -/
theorem fair_coin_ten_thousand {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin 10000 → Ω → ℝ)
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hsuccess : ∀ i, μ.real {ω | X i ω = 1} = 1 / 2) (hind : iIndepFun X μ) :
    (∫ ω, ∑ i, X i ω ∂μ) = 5000 ∧
      μ.real {ω | 6000 ≤ ∑ i, X i ω} ≤ Real.exp (-100) := by sorry

/-- The three bounds computed in printed Example 8.33 for the same event. -/
theorem fair_coin_ten_thousand_three_bounds {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin 10000 → Ω → ℝ)
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hsuccess : ∀ i, μ.real {ω | X i ω = 1} = 1 / 2) (hind : iIndepFun X μ) :
    let heads := fun ω ↦ ∑ i, X i ω
    let chance := μ.real {ω | 6000 ≤ heads ω}
    (∫ ω, heads ω ∂μ) = 5000 ∧ variance heads μ = 2500 ∧
      chance ≤ 5 / 6 ∧ chance ≤ 1 / 400 ∧ chance ≤ Real.exp (-100) := by sorry

end AntStatements.Ch8
