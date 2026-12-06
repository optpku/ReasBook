/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceNoisyFactored
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomPrime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceDiscreteDistance
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- The accepted-composite error has to account for prime density, not merely one test's false-positive rate. -/
theorem rp_error_prime_density_bound (m : ℕ) (hm : 2 ≤ m) (test : SourcePrimalityTest)
    (ε : ℝ) (hε : 0 ≤ ε) (htest : sourceFalsePositiveBound test ε) :
    (sourceRPOutput m hm test).toMeasure.real {n | ¬ n.Prime} ≤
      ε * ((m : ℝ) - 1) / sourcePrimeCounting m := by sorry

theorem rp_error_uniform_bigO :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (hm : 2 ≤ m) (test : SourcePrimalityTest) (ε : ℝ),
      0 ≤ ε → sourceFalsePositiveBound test ε →
      (sourceRPOutput m hm test).toMeasure.real {n | ¬ n.Prime} ≤ C * m.size * ε := by sorry

end AntStatements.Ch9
