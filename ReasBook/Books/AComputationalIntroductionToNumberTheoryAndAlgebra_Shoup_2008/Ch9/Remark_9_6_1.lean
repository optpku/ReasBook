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

/-- The prime-count lower bound in the ell-bit window and both RP probability estimates are uniform in the tester. -/
theorem fixed_bit_prime_generation :
    (∀ ℓ : ℕ, 2 ≤ ℓ → ((sourcePrimeWindow ℓ).filter Nat.Prime).Nonempty) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ ℓ : ℕ in atTop,
      c * (2 : ℝ)^ℓ / ℓ ≤ (((sourcePrimeWindow ℓ).filter Nat.Prime).card : ℝ)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (test : SourcePrimalityTest),
      let law := sourcePrimeRejection (sourcePrimeWindow ℓ) (by sorry) (by sorry) test
      (∫⁻ o, (o.1 : ℝ≥0∞) ∂law.toMeasure) ≤ ENNReal.ofReal (C * ℓ) ∧
      ∀ ε : ℝ, 0 ≤ ε → sourceFalsePositiveBound test ε →
        law.toMeasure.real {o | ¬ o.2.1.Prime} ≤ C * ℓ * ε := by sorry

end AntStatements.Ch9
