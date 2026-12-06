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

/-- Distance from the uniform prime law equals exactly the probability of a composite output. -/
theorem rp_distance_equals_composite_probability (m : ℕ) (hm : 2 ≤ m)
    (test : SourcePrimalityTest) :
    sourceDiscreteStatisticalDistance (sourceRPOutput m hm test)
      (PMF.uniformOfFinset ((Finset.Icc 2 m).filter Nat.Prime) (by sorry)) =
      (sourceRPOutput m hm test).toMeasure.real {n | ¬ n.Prime} := by sorry

theorem rp_distance_uniform_bigO :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (hm : 2 ≤ m) (test : SourcePrimalityTest) (ε : ℝ),
      0 ≤ ε → sourceFalsePositiveBound test ε →
      sourceDiscreteStatisticalDistance (sourceRPOutput m hm test)
        (PMF.uniformOfFinset ((Finset.Icc 2 m).filter Nat.Prime) (by sorry)) ≤
          C * m.size * ε := by sorry

end AntStatements.Ch9
