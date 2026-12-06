/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import Mathlib.Analysis.Convex.Integral
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_1_HashFamily
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace AntStatements.Ch8


/-- Printed Exercise8.75. Jensen's inequality for countably supported random variables with finite expectations. -/
theorem jensen_discrete_countable {Ω : Type*} [Countable Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (I : Set ℝ) (hI : Convex ℝ I) (f : ℝ → ℝ) (hf : ConvexOn ℝ I f)
    (X : Ω → ℝ) (hXI : ∀ ω, X ω ∈ I) (hX : Integrable X μ)
    (hfX : Integrable (fun ω => f (X ω)) μ) :
    f (∫ ω, X ω ∂μ) ≤ ∫ ω, f (X ω) ∂μ := by sorry

end AntStatements.Ch8
