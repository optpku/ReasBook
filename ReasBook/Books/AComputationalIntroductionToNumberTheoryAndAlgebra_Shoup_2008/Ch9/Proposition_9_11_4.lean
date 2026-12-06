/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomFactored
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceNoisyFactored
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- Conditional rejection-sampling error is bounded by delta/g(m). -/
theorem rfn_final_error_bound (m : ℕ) [NeZero m] (hm : 2 ≤ m) (test : SourcePrimalityTest) :
    (sourceNoisyRFNFinal m test).toMeasure.real {o | o.2 = true} =
      (sourceNoisyRFNTrial m test).toMeasure.real ({o | sourceNoisyRFNError o} ∩ sourceNoisyRFNAccept) /
        (sourceNoisyRFNTrial m test).toMeasure.real sourceNoisyRFNAccept ∧
    (sourceNoisyRFNFinal m test).toMeasure.real {o | o.2 = true} ≤
      sourceRFNDelta m test / sourceGFactor m := by sorry

end AntStatements.Ch9
