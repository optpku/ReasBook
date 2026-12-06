/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceLeftoverHash
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch8

/-- Uniform constants2 and1/10 witness the two fair-coin deviation statements. -/
theorem fair_coin_fluctuation_scale {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hsuccess : ∀ i, μ.real {ω | X i ω = 1} = 1 / 2) (hind : iIndepFun X μ) :
    let mean := fun ω => (∑ i, X i ω) / n
    μ.real {ω | 2 / Real.sqrt n ≤ |mean ω - 1 / 2|} ≤ 1 / 2 ∧
    1 / 2 ≤ μ.real {ω | (1 / 10) / Real.sqrt n ≤ |mean ω - 1 / 2|} := by sorry

end AntStatements.Ch8
