/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The geometric distribution on the positive integers

A Bernoulli trial with success probability `p > 0` is repeated independently until it succeeds,
and `k` is the total number of trials executed. The source attaches the probability
`P(k) := q ^ (k - 1) * p`, where `q := 1 - p`, to each positive integer `k`, since there are
`k - 1` failures before the single success, and observes that these probabilities sum to one. Such a
distribution is called a *geometric distribution*.

The bundled law is `ProbabilityTheory.geometricLawOnPositiveInts p : PMF ℕ+`, whose mass function
is the explicit source formula `k ↦ (1 - p) ^ (k - 1) * p`, so the sample space is the source's own
`ℕ+`. Mathlib owns the geometric law as `ProbabilityTheory.geometricMeasure p`, a probability
measure on `ℕ` indexed by the number of failures *before* the first success; the bridge
`geometricLawOnPositiveInts_apply_succ_measure` records the reindexing between the two conventions.
-/

open scoped ENNReal

@[expose] public section

namespace ProbabilityTheory

/-- The order isomorphism `ℕ ≃o ℕ+` sending the number `m` of failures before the first success to
the total number `m + 1` of trials up to and including that success. -/
noncomputable abbrev geometricTrialCount : ℕ ≃o ℕ+ :=
  OrderIso.pnatIsoNat.symm

/-- Example 8.11.2. A Bernoulli trial whose executions succeed independently with probability
`p > 0` is repeated until it succeeds, and `k` is the total number of trials executed. The geometric
distribution of `k` on the positive integers `ℕ+`, with mass `P(k) := q ^ (k - 1) * p` for
`q := 1 - p`, again with the `k - 1` failures before the one success. -/
noncomputable def geometricLawOnPositiveInts (p : unitInterval) : PMF ℕ+ :=
  PMF.map geometricTrialCount
    (MeasureTheory.Measure.toPMF (geometricMeasure p))

/-- Example 8.11.2 (1). The point mass of `geometricLawOnPositiveInts p` at the positive integer `k`
is the source value `P(k) = q ^ (k - 1) * p`, with `q = 1 - p`: a success at trial `k` preceded by
`k - 1` failures. -/
theorem geometricLawOnPositiveInts_apply (p : unitInterval) (hp : p ≠ 0) (k : ℕ) :
    geometricLawOnPositiveInts p ⟨k + 1, Nat.succ_pos k⟩ =
      ((1 : ℝ≥0∞) - ENNReal.ofNNReal (unitInterval.toNNReal p)) ^ k *
        ENNReal.ofNNReal (unitInterval.toNNReal p) := sorry

/-- Example 8.11.2 (1). The mass of `geometricLawOnPositiveInts p` at any positive integer
`k : ℕ+` is the source value `P(k) = q ^ (k - 1) * p`, with `q = 1 - p`. -/
theorem geometricLawOnPositiveInts_apply_positiveInt (p : unitInterval) (hp : p ≠ 0) (k : ℕ+) :
    geometricLawOnPositiveInts p k =
      ((1 : ℝ≥0∞) - ENNReal.ofNNReal (unitInterval.toNNReal p)) ^ ((k : ℕ) - 1) *
        ENNReal.ofNNReal (unitInterval.toNNReal p) := sorry

/-- Example 8.11.2 (2). The probabilities of the geometric distribution sum to one: for `p > 0`, the
masses `q ^ (k - 1) * p` over the positive integers form a series converging to `1`, as the source
checks. (For `p = 0` the trial never succeeds, so the source's assumption `p > 0` cannot be
dropped.) -/
theorem geometricLawOnPositiveInts_hasSum (p : unitInterval) (hp : p ≠ 0) :
    HasSum (fun k : ℕ+ ↦ geometricLawOnPositiveInts p k) 1 := sorry

/-- Bridge to the canonical mathlib owner: for `p > 0`, the mass of `geometricLawOnPositiveInts p`
at the trial count `k + 1` is the mass `geometricMeasure p` gives to the number `k` of preceding
failures. The hypothesis `p ≠ 0` is required by `geometricMeasure_singleton`. -/
theorem geometricLawOnPositiveInts_apply_succ_measure (p : unitInterval) (hp : p ≠ 0) (k : ℕ) :
    geometricLawOnPositiveInts p ⟨k + 1, Nat.succ_pos k⟩ = geometricMeasure p {k} := sorry

end ProbabilityTheory
