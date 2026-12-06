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

/-- The actual first iteration conditional probability of a particular correctly factored result. -/
theorem rfn_correct_first_output_conditional (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (test : SourcePrimalityTest) (t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) :
    let μ := (sourceNoisyRFNTrial m test).toMeasure
    μ.real ({o | (sourceNoisyRFNFactors o).prod = t ∧ ¬ sourceNoisyRFNError o} ∩ sourceNoisyRFNAccept) /
      μ.real sourceNoisyRFNAccept =
        sourceGFactor m * (1 - sourceRFNDelta m test) / (m * μ.real sourceNoisyRFNAccept) := by sorry

end AntStatements.Ch9
