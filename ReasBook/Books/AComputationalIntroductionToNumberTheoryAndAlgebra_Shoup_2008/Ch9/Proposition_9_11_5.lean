/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomFactored
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceNoisyFactored
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceDiscreteDistance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- The ideal factored-output law is exactly uniform; all incorrectly factored outputs lie off its support. -/
theorem rfn_distance_equals_error (m : ℕ) [NeZero m] (hm : 2 ≤ m) (test : SourcePrimalityTest) :
    sourceDiscreteStatisticalDistance ((sourceNoisyRFNFinal m test).map Prod.fst) (sourceRFNFinalLaw m) =
      (sourceNoisyRFNFinal m test).toMeasure.real {o | o.2 = true} ∧
    sourceDiscreteStatisticalDistance ((sourceNoisyRFNFinal m test).map Prod.fst) (sourceRFNFinalLaw m) ≤
      sourceRFNDelta m test / sourceGFactor m := by sorry

theorem rfn_distance_uniform_bigO :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (hm : 2 ≤ m),
      letI : NeZero m := ⟨by omega⟩
      ∀ (test : SourcePrimalityTest) (ε : ℝ), 0 ≤ ε → sourceFalsePositiveBound test ε →
      sourceDiscreteStatisticalDistance ((sourceNoisyRFNFinal m test).map Prod.fst) (sourceRFNFinalLaw m) ≤
        C * (m.size : ℝ)^2 * ε := by sorry

end AntStatements.Ch9
