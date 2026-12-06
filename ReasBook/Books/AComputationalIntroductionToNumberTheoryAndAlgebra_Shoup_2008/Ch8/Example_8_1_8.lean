/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_8_CoinToss

/-!
# Example 8.1.8: independent coin tosses and the binomial event

Tossing a coin `n` times with head probability `p` is modelled by the product distribution
`P = P₁ⁱⁿ` on the `2 ^ n` outcome tuples. `CoinToss` owns the sample space, the product law, the
head count, and the event `A_k` of exactly `k` heads; this file records the source formulas for
the sample-space size, a single tuple, the size and probability of `A_k`, and the fair-coin case.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

namespace CoinToss

/-- Example 8.1.8 (1): the sample space `Ω` of the product distribution `P = P₁ⁱⁿ` consists of the
`2 ^ n` tuples `ω = (ω₁, …, ωₙ)` with each `ωᵢ` either heads or tails. -/
theorem example_8_1_8_card_sampleSpace (T : CoinToss) :
    Fintype.card (sampleSpace T) = 2 ^ T.n := card_sampleSpace T

/-- Example 8.1.8 (2): if the tuple `ω` has `k` heads and `n - k` tails, then
`P ω = pᵏ qⁿ⁻ᵏ`, where `q = σ p`; the value depends only on the head count, not on the positions
of the heads and tails. -/
theorem example_8_1_8_prob_singleton (T : CoinToss) (ω : sampleSpace T) :
    law T {ω} =
      (unitInterval.toNNReal T.p : ENNReal) ^ headCount T ω *
        (unitInterval.toNNReal (unitInterval.symm T.p) : ENNReal) ^ (T.n - headCount T ω) :=
  law_singleton T ω

/-- Example 8.1.8 (3): for each `k = 0, …, n`, the event `A_k` that the coin comes up heads exactly
`k` times consists of `Nat.choose n k` tuples. -/
theorem example_8_1_8_card_exactlyKHeads (T : CoinToss) {k : ℕ} (hk : k ≤ T.n) :
    (Finset.univ.filter fun ω : sampleSpace T ↦ headCount T ω = k).card = Nat.choose T.n k :=
  card_filter_headCount_eq T hk

/-- Example 8.1.8 (4): for each `k = 0, …, n`, the probability of the event `A_k` of exactly `k`
heads is `binom(n, k) pᵏ qⁿ⁻ᵏ`, where `q = σ p`. -/
theorem example_8_1_8_prob_exactlyKHeads (T : CoinToss) {k : ℕ} (hk : k ≤ T.n) :
    law T (exactlyKHeads T k) =
      (Nat.choose T.n k : ENNReal) * (unitInterval.toNNReal T.p : ENNReal) ^ k *
        (unitInterval.toNNReal (unitInterval.symm T.p) : ENNReal) ^ (T.n - k) :=
  apply_exactlyKHeads T hk

/-- Example 8.1.8 (5): if the coin is fair, so that `p = q = 1 / 2`, then `P` is the uniform
distribution on `Ω`: every one of the `2 ^ n` tuples has probability `2⁻ⁿ`. -/
theorem example_8_1_8_fair_uniform (n : ℕ) (ω : Fin n → Bool) :
    law ⟨n, BernoulliTrial.fairCoinProb⟩ {ω} = ((2 : ENNReal) ^ n)⁻¹ :=
  fair_law_singleton n ω

/-- Example 8.1.8 (6): for a fair coin and each `k = 0, …, n`, the probability of exactly `k`
heads is `binom(n, k) 2⁻ⁿ`. -/
theorem example_8_1_8_fair_prob_exactlyKHeads (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    law ⟨n, BernoulliTrial.fairCoinProb⟩ (exactlyKHeads ⟨n, BernoulliTrial.fairCoinProb⟩ k) =
      (Nat.choose n k : ENNReal) * ((2 : ENNReal) ^ n)⁻¹ :=
  fair_apply_exactlyKHeads n hk

end CoinToss

end ProbabilityTheory
