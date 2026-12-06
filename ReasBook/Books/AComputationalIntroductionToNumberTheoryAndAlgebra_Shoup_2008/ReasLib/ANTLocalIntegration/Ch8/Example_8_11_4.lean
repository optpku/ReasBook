/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_12_3_ProbabilityLaw

/-!
# Example 8.11.4: the tail of the geometric distribution

For the geometric distribution with success probability `p` and failure probability `q = 1 - p`,
the number of trials through the first success is at least `i ≥ 1` exactly when the first `i - 1`
trials fail, so `P[K ≥ i] = q ^ (i - 1)`. The displayed source computation
`P[A] = ∑_{k ≥ i} q ^ (k - 1) p = q ^ (i - 1) p ∑_{k ≥ 0} q ^ k = q ^ (i - 1) / (1 - q)`
is recorded separately as an identity of real series.

The positive-integer law is the reusable owner `geometricLawOnOfTail q` of
`Ch8/Exercise_8_12_3_ProbabilityLaw.lean`, with success probability `p = 1 - q`, and the event is
the tail event `tailEvent id i = {k : ℕ+ | i ≤ k}` on the sample space `ℕ+`.
-/

open MeasureTheory ProbabilityTheory

open scoped ENNReal

@[expose] public section

namespace ProbabilityTheory

/-- The tail of the `ℕ+`-indexed geometric law: for every failure probability `q : unitInterval`
and `i : ℕ+`, the event that the trial count is at least `i` has extended mass
`q ^ (i - 1)`. -/
theorem geometricLawOnOfTail_tail (q : unitInterval) (hq : (q : ℝ) < 1) (i : ℕ+) :
    geometricLawOnOfTail q (tailEvent id i) = ENNReal.ofReal ((q : ℝ) ^ ((i : ℕ) - 1)) := sorry

/-- Real form of the tail probability: `P[K ≥ i] = q ^ (i - 1)` for the `ℕ+`-indexed geometric
law with failure probability `q`. -/
theorem geometricLawOnOfTail_tail_real (q : unitInterval) (hq : (q : ℝ) < 1) (i : ℕ+) :
    (geometricLawOnOfTail q).real (tailEvent id i) = (q : ℝ) ^ ((i : ℕ) - 1) := sorry

/-- Sum-over-trials presentation of the tail of the `ℕ+`-indexed geometric law: the mass of the
event `{k | i ≤ k}` is the series of the atom masses over all trials `k ≥ i`. -/
theorem geometricLawOnOfTail_tail_eq_tsum (q : unitInterval) (i : ℕ+) :
    geometricLawOnOfTail q (tailEvent id i) =
      ∑' k : ℕ+, if i ≤ k then geometricLawOnOfTail q {k} else 0 := sorry

/-- Example 8.11.4: with success probability `p`, failure probability `q = 1 - p`, and at least
`i ≥ 1` trials executed, the probability of the tail event `{k | i ≤ k}` is `q ^ (i - 1)`. -/
theorem example_8_11_4 (p : unitInterval) (hp : 0 < (p : ℝ)) (i : ℕ+) :
    (geometricLawOnOfTail (unitInterval.symm p)).real (tailEvent id i) =
      (1 - (p : ℝ)) ^ ((i : ℕ) - 1) := sorry

/-- Example 8.11.4, displayed computation: summing the geometric masses `q ^ (k - 1) * p` over all
trial counts `k ≥ i` with `q = 1 - p` gives `q ^ (i - 1)`. -/
theorem example_8_11_4_eq_tsum (p : unitInterval) (hp : 0 < (p : ℝ)) (i : ℕ+) :
    (∑' k : ℕ+, if i ≤ k then (1 - (p : ℝ)) ^ ((k : ℕ) - 1) * (p : ℝ) else 0) =
      (1 - (p : ℝ)) ^ ((i : ℕ) - 1) := sorry

end ProbabilityTheory
