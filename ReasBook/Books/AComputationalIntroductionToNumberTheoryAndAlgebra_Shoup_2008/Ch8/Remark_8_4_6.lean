/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_4_5
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Remark 8.4.6: the tail sum of Theorem 8.4.5 is finite

For a nonnegative integer-valued random variable with finite image, the tail probabilities
`P[X > i]` vanish once `i` reaches the maximum of the image. The infinite tail sum of
Theorem 8.4.5 therefore reduces to a finite sum up to that cutoff.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

public noncomputable section

namespace ProbabilityTheory

namespace PMF

/-- Remark 8.4.6: since an `ℕ`-valued variable `X` has finite image, the tail sum
`∑' i, P[X ≥ i + 1]` appearing in Theorem 8.4.5 is finite, i.e. the real-valued tail series
`∑' i : ℕ, natTailProbability p X i` is summable. -/
theorem tail_summable_of_finite_range {Ω : Type u} (p : PMF Ω) (X : Ω → ℕ)
    (hX : (Set.range X).Finite) :
    Summable fun i : ℕ ↦ natTailProbability p X i := sorry

/-- Only the indices strictly below the maximum image value contribute to the tail sum. -/
theorem tsum_tail_eq_sum_finiteRange {Ω : Type u} (p : PMF Ω) (X : Ω → ℕ)
    (hX : (Set.range X).Finite) :
    ∑' i : ℕ, natTailProbability p X i =
      ∑ i ∈ Finset.range (hX.toFinset.sup id), natTailProbability p X i := sorry

end PMF

end ProbabilityTheory

end

/-
Canonical reuse block: the finite-sample tail-sum identity of Theorem 8.4.5 whose series
Remark 8.4.6 shows to be finite.
-/
#check fun {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (p : PMF Ω) (X : Ω → ℕ) ↦ PMF.expectation_nat_eq_tsum_tail p X
