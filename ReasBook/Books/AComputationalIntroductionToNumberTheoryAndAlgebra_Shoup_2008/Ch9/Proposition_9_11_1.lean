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

/-- Correct acceptance mass is g(m)(1-delta), derived from the actual independent RS/test/threshold experiment. -/
theorem rfn_correct_acceptance_mass (m : ℕ) [NeZero m] (hm : 2 ≤ m) (test : SourcePrimalityTest) :
    let μ := (sourceNoisyRFNTrial m test).toMeasure
    μ.real (sourceNoisyRFNAccept ∩ {o | ¬ sourceNoisyRFNError o}) =
      sourceGFactor m * (1 - sourceRFNDelta m test) := by sorry


theorem rfn_correct_first_acceptance_conditional (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (test : SourcePrimalityTest) (t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) :
    let μ := (sourceNoisyRFNTrial m test).toMeasure
    let B := {o : SourceNoisyRFNInput m | (sourceNoisyRFNFactors o).prod = t ∧
      ¬ sourceNoisyRFNError o}
    μ.real (sourceNoisyRFNAccept ∩ B) / μ.real B = (t : ℝ) / m := by sorry

end AntStatements.Ch9
