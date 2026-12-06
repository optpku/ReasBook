/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch8

/-- Independence and finite expectations imply product integrability and factorization. -/
theorem independent_product_expectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → ℝ)
    (hX : Integrable X μ) (hY : Integrable Y μ) (hXY : IndepFun X Y μ) :
    Integrable (fun ω => X ω * Y ω) μ ∧
      (∫ ω, X ω * Y ω ∂μ) = (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) := by sorry

/-- The finite-family extension of equation8.22. -/
theorem mutually_independent_product_expectation {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Integrable (X i) μ) (hind : iIndepFun X μ) :
    Integrable (fun ω => ∏ i, X i ω) μ ∧
      (∫ ω, ∏ i, X i ω ∂μ) = ∏ i, ∫ ω, X i ω ∂μ := by sorry

/-- A zero-one variable always has finite expectation, equal to the probability of one. -/
theorem discrete_indicator_expectation {Ω : Type*} [Countable Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (h01 : ∀ ω, X ω = 0 ∨ X ω = 1) :
    Integrable X μ ∧ (∫ ω, X ω ∂μ) = μ.real {ω | X ω = 1} := by sorry

/-- The tail-sum identity permits positive infinite expectation. -/
theorem discrete_natural_expectation_tail_sum {Ω : Type*} [Countable Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℕ) :
    (∫⁻ ω, (X ω : ℝ≥0∞) ∂μ) = ∑' n : ℕ, μ {ω | n + 1 ≤ X ω} := by sorry

end AntStatements.Ch8
