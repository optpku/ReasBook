/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRNSampling
public import Mathlib.Data.Nat.Log
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- The exact source RN process has fresh mutually independent uniform trials and stops at the first decoded y<m. -/
theorem rn_algorithm_specification {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) [NeZero m]
    (draw : ℕ → Ω → Fin (2 ^ sourceRNWidth m))
    (hlaw : ∀ i, HasLaw (draw i)
      (PMF.uniformOfFintype (Fin (2 ^ sourceRNWidth m))).toMeasure μ)
    (hind : iIndepFun draw μ) :
    IsLeast {ell : ℕ | m ≤ 2 ^ ell} (sourceRNWidth m) ∧
    (∀ i, μ {ω | (draw i ω).val < m} = (m : ℝ≥0∞) / 2 ^ sourceRNWidth m) ∧
    μ {ω | ∃ i, (draw i ω).val < m} = 1 ∧
    (∀ᵐ ω ∂μ, sourceRNOutput m draw ω < m ∧
      ∀ i < sourceFirstAccept draw (sourceRNAccept m) ω, m ≤ (draw i ω).val) := by sorry

end AntStatements.Ch9
