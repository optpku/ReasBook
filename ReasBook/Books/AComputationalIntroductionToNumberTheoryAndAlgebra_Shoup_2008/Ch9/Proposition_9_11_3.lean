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

/-- Every integer in1..m is equally likely to be the correctly factored output of the noisy algorithm. -/
theorem rfn_correct_final_output_mass (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (test : SourcePrimalityTest) (t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) :
    (sourceNoisyRFNFinal m test).toMeasure.real {o | o.1.prod = t ∧ o.2 = false} =
      sourceGFactor m * (1 - sourceRFNDelta m test) /
        (m * (sourceNoisyRFNTrial m test).toMeasure.real sourceNoisyRFNAccept) := by sorry

end AntStatements.Ch9
