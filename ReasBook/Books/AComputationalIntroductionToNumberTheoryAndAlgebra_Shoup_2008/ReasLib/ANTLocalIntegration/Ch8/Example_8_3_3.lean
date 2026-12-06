/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_8_CoinToss

/-!
# Example 8.3.3: image and binomial mass of the head count

For the coin-toss experiment `T : CoinToss` with `n` tosses and head probability `p`, and tail
probability `q = 1 - p` (`unitInterval.symm T.p`), the source's events `Aᵢ` (toss `i` is heads,
`i : Fin T.n`) are the coordinate events `{ω | ω i = BernoulliTrial.heads}` and `Xᵢ` is their
indicator. The random variable `X = X₁ + ⋯ + Xₙ` is the head count `headCount T`, the sum over
`i : Fin T.n` of the indicators of those coordinate events. The image of `X` is `{0, …, n}`, and
`P[X = k] = n.choose k · pᵏ · qⁿ⁻ᵏ` for `k = 0, …, n`. (The source prose heads this example as
"Example 8.18".)
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

public section

namespace ProbabilityTheory.CoinToss

/-- Example 8.3.3 (1): for `T : CoinToss` with `n = T.n` tosses, the random variable
`X = headCount T` (the sum of the indicators `Xᵢ` of the events `Aᵢ` that toss `i` is heads)
has image `{0, …, n}`, i.e. `Set.range (headCount T) = {k : ℕ | k ≤ T.n}`. -/
theorem headCount_range (T : CoinToss) : Set.range (headCount T) = {k : ℕ | k ≤ T.n} :=
  sorry

/-- Example 8.3.3 (2): for `T : CoinToss` with `n = T.n` tosses, head probability `p = T.p` and
tail probability `q = 1 - p` (`unitInterval.symm T.p`), the random variable
`X = headCount T` satisfies `P[X = k] = n.choose k · pᵏ · qⁿ⁻ᵏ` for `k = 0, …, n`, stated as
`law T (exactlyKHeads T k) = n.choose k · pᵏ · qⁿ⁻ᵏ` in `ENNReal`. -/
theorem example_8_3_3_probability (T : CoinToss) {k : ℕ} (hk : k ≤ T.n) :
    law T (exactlyKHeads T k) =
      (Nat.choose T.n k : ENNReal) * (unitInterval.toNNReal T.p : ENNReal) ^ k *
        (unitInterval.toNNReal (unitInterval.symm T.p) : ENNReal) ^ (T.n - k) :=
  sorry

/-- The total number of heads is the sum of the individual Bernoulli indicators. -/
theorem headCount_eq_sum_indicators (T : CoinToss) (ω : sampleSpace T) :
    headCount T ω = ∑ i : Fin T.n, if ω i = BernoulliTrial.heads then 1 else 0 := by sorry

end ProbabilityTheory.CoinToss

end
