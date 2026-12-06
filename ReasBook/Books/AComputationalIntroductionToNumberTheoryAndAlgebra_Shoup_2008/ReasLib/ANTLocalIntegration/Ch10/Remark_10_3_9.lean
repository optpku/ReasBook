/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_3_13
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_6_RoughCount

/-!
# The `s`-rough probability `σ(m, s)` and estimate (10.8) (Shoup, Remark 10.3.9)

Source: for a uniformly chosen integer between `2` and `m`, `σ(m, s)` is the probability that it
is divisible by no prime `p ≤ s`. The heuristic independence argument of the text predicts
`σ(m, s) ≈ ∏_{p ≤ s} (1 - 1/p)` — equation (10.8) — and only an approximation is asserted, never
an identity. This file defines `Ch10.roughProbability` as the explicit ratio
`Ch10.roughCount m s / (m - 1)` of the previously owned count, names the prediction
`Ch10.sievePrediction`, and records the exact error remainder so that (10.8) is available as
"prediction plus error". No unconditional accuracy bound is asserted here.
-/

@[expose] public section

namespace Ch10

/-- Remark 10.3.9: the `s`-rough probability `σ(m, s)`, i.e. the probability that a uniformly
chosen integer in `{2, …, m}` is not divisible by any prime `p ≤ s`. It is the explicit real ratio
`Ch10.roughCount m s / (m - 1)` of the `[2, m]` rough count, over the `m - 1` sample points. -/
noncomputable def roughProbability (m s : ℕ) : ℝ :=
  (roughCount m s : ℝ) / ((m : ℝ) - 1)

/-- Unfolding lemma for `σ(m, s)`: `Ch10.roughProbability m s = Ch10.roughCount m s / (m - 1)`. -/
theorem roughProbability_def (m s : ℕ) :
    roughProbability m s = (roughCount m s : ℝ) / ((m : ℝ) - 1) :=
  sorry

/-- The `σ` probability of Remark 10.3.9 agrees, for `m ≥ 2`, with the source's rough-count ratio
`(R(m, s) - 1) / (m - 1)` over the inclusion–exclusion count `Ch10.roughNumberCount m s`. -/
theorem roughProbability_eq_countRatio {m s : ℕ} (hm : 2 ≤ m) :
    roughProbability m s =
      ((roughNumberCount m s : ℝ) - 1) / ((m : ℝ) - 1) :=
  sorry

/-- The heuristic prediction of estimate (10.8), `∏_{p ≤ s} (1 - 1/p)`, for the `s`-rough
probability: the explicit product over the primes `p ≤ s`, reusing `Ch10.roughSieveProduct`. -/
noncomputable def sievePrediction (s : ℕ) : ℝ :=
  roughSieveProduct s

/-- Unfolding lemma for the prediction of (10.8): it is the explicit product
`∏ p ∈ Nat.primesLE s, (1 - (p : ℝ)⁻¹)`. -/
theorem sievePrediction_def (s : ℕ) :
    sievePrediction s = ∏ p ∈ Nat.primesLE s, (1 - (p : ℝ)⁻¹) :=
  sorry

/-- The exact accuracy remainder of estimate (10.8): the difference between the true `s`-rough
probability `σ(m, s)` and the heuristic prediction `∏_{p ≤ s} (1 - 1/p)`. -/
noncomputable def roughProbabilityError (m s : ℕ) : ℝ :=
  roughProbability m s - sievePrediction s

/-- Unfolding lemma for the accuracy remainder of (10.8). -/
theorem roughProbabilityError_def (m s : ℕ) :
    roughProbabilityError m s = roughProbability m s - sievePrediction s :=
  sorry

/-- Estimate (10.8) made exact: `σ(m, s)` equals the heuristic prediction plus its accuracy
remainder. No smallness of the remainder is claimed here. -/
theorem roughProbability_eq_sievePrediction_add_error (m s : ℕ) :
    roughProbability m s = sievePrediction s + roughProbabilityError m s :=
  sorry

/-- The accuracy remainder of (10.8) coincides, for `m ≥ 2`, with the previously owned
`Ch10.sieveError m s`. -/
theorem roughProbabilityError_eq_sieveError {m s : ℕ} (hm : 2 ≤ m) :
    roughProbabilityError m s = sieveError m s :=
  sorry

end Ch10
