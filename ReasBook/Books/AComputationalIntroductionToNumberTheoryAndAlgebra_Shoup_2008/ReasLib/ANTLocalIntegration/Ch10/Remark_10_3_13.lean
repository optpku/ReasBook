/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_3_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_3_13_SieveEstimate

/-!
# Overview of the rigorous analysis (Shoup, Remark 10.3.13)

Source: the §10.3.1 running-time analysis of Algorithm RP is heuristic; its predicted estimate
(10.8) — that the `s`-rough probability `σ(m, s)` is well approximated by
`∏_{p ≤ s} (1 - 1/p)` — must be proved accurate enough to be made rigorous. Shoup remarks that
such accuracy estimates belong to sieve theory, that they are easier for larger `m` relative to
`s`, and that only the simplest naive estimate (Theorem 10.5) is proved; in practice `s` is best
chosen by experiment.

The remark asserts no accuracy bound of its own. The exact decomposition
`σ(m, s) = Ch10.roughSieveProduct s + Ch10.sieveError m s` is owned by `Ch10.Remark_10_3_9`
(where `σ` is `Ch10.roughProbability` and the prediction is `Ch10.sievePrediction`); the
transport API for the heuristic product — antitone in the sieve bound, bounded by `1`, and the
one-factor identity `1 - 1/p = (p - 1)/p` — lives in `Ch10.Remark_10_3_13_SieveEstimate`.
-/

@[expose] public section

namespace Ch10

/-- Remark 10.3.13: the estimate (10.8), `σ(m, s) ≈ ∏_{p ≤ s} (1 - 1/p)`, is only heuristic;
making the §10.3.1 running-time analysis rigorous requires controlling its accuracy. The larger
`m` is relative to `s`, the easier such a sieve-theory estimate is to prove, and the text proves
only the simplest naive estimate.

For `m ≥ 2`, this records the exact error decomposition of (10.8) in terms of the concrete
heuristic product and error: the `s`-rough probability `σ(m, s) = (R(m, s) - 1) / (m - 1)`, with
`Ch10.roughNumberCount m s` the integer-indexed `ℕ` specialization of the source's real-bound
rough count `R(m, s)`, equals `Ch10.roughSieveProduct s + Ch10.sieveError m s`. No smallness of
the error, and hence no accuracy estimate, is asserted here. -/
theorem roughProbability_eq_sieveProduct_add_error {m s : ℕ} (hm : 2 ≤ m) :
    ((roughNumberCount m s : ℝ) - 1) / ((m : ℝ) - 1) =
      roughSieveProduct s + sieveError m s :=
  sorry

end Ch10
