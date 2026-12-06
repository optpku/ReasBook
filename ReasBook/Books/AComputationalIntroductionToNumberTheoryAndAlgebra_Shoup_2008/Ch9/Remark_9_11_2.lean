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

/-- Union-bound error through the real count of tested RS entries, its logarithmic mean, and the final asymptotic bound. -/
theorem rfn_delta_from_tester_bound (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (test : SourcePrimalityTest) (ε : ℝ) (hε : 0 ≤ ε) (htest : sourceFalsePositiveBound test ε) :
    sourceRFNDelta m test ≤ ε *
      ((∫ ns, (ns.val.length : ℝ) ∂(sourceRSPathLaw m (by omega)).toMeasure) - 1) ∧
    (∫ ns, (ns.val.length : ℝ) ∂(sourceRSPathLaw m (by omega)).toMeasure) ≤ Real.log m + 2 ∧
    sourceRFNDelta m test ≤ ε * (Real.log m + 1) := by sorry

theorem rfn_error_uniform_bigO :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (hm : 2 ≤ m),
      letI : NeZero m := ⟨by omega⟩
      ∀ (test : SourcePrimalityTest) (ε : ℝ), 0 ≤ ε → sourceFalsePositiveBound test ε →
      (sourceNoisyRFNFinal m test).toMeasure.real {o | o.2 = true} ≤ C * (m.size : ℝ)^2 * ε := by sorry

end AntStatements.Ch9
