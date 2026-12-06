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

/-- Output is the actual first-trial distribution conditioned on acceptance; every prime gets equal mass. -/
theorem rp_output_uniform_on_primes (m : ℕ) (hm : 2 ≤ m) (test : SourcePrimalityTest) :
    let μ := (sourcePrimeTrial (Finset.Icc 2 m) (by sorry) test).toMeasure
    (∀ j : ℕ, 2 ≤ j → j ≤ m →
      sourceRPOutput m hm test j = μ ({o | o.1 = j} ∩ {o | o.2 = true}) / μ {o | o.2 = true}) ∧
    (∀ j : ℕ, j.Prime → j ≤ m → (sourceRPOutput m hm test j).toReal =
      1 / (((m : ℝ) - 1) * μ.real {o | o.2 = true})) ∧
    (∀ j k : ℕ, j.Prime → k.Prime → j ≤ m → k ≤ m →
      sourceRPOutput m hm test j = sourceRPOutput m hm test k) := by sorry

end AntStatements.Ch9
