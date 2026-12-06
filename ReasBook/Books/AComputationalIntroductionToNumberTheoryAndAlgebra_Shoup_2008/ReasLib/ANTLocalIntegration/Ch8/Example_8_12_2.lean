/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_12_3_ProbabilityLaw
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_11_4
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Example 8.12.2: the expected value of a geometric random variable

For a geometric random variable `X` on the positive integers with success probability `p` and
failure probability `q = 1 - p`, Example 8.11.4 gives the tail `P[X ≥ i] = q ^ (i - 1)`, and the
infinite version of Theorem 8.12.1 then evaluates
`E[X] = ∑_{i ≥ 1} P[X ≥ i] = ∑_{i ≥ 1} q ^ (i - 1) = 1 / (1 - q) = 1 / p`.

The positive-integer law is the reusable owner `geometricLawOnOfTail q` of
`Ch8/Exercise_8_12_3_ProbabilityLaw.lean`, the sample space is `ℕ+`, and the random variable is
the coordinate `fun i : ℕ+ ↦ (i : ℝ)`, with tail events `tailEvent id i`.

The extended-`ℝ≥0∞` version of the infinite tail series, with value
`ENNReal.ofReal (1 / (1 - q))` for `q < 1`, is carried by `geometricLawOnOfTail_lintegral_id`
(entry (1)); it is a companion of the finite-real mean `geometricLawOnOfTail_mean` (entry (4)).
Entry (2) states the real-sum identity expressing the tail mass `q ^ (i - 1)` as the sum of the
atom masses over the trials `k ≥ i`; entry (3) is the corresponding geometric-series evaluation,
and entry (5) is the success-probability form `1 / p`. The finite value `1 / p` corresponds to the
nondegenerate case `p > 0`, i.e. failure probability `q < 1`.
-/

open MeasureTheory ProbabilityTheory

open scoped ENNReal BigOperators

@[expose] public section

namespace ProbabilityTheory

/-- Example 8.12.2 (1): a companion of the finite-real mean `geometricLawOnOfTail_mean` (entry (4)):
the extended-`ℝ≥0∞` version of the infinite tail series for failure probability `q < 1`,
`∫⁻ n, ofReal n ∂geometricLawOnOfTail q
= ∑_{i ≥ 1} P[X ≥ i] = ∑_{i ≥ 1} q ^ (i - 1)`, whose value is `ENNReal.ofReal (1 / (1 - q))`. The degenerate edge case `q = 1` (`p = 0`) is excluded here, so no
`1 / (1 - q)` value is asserted; the corresponding `Δ`-notation is not evaluated. -/
theorem geometricLawOnOfTail_lintegral_id (q : unitInterval) (hq : (q : ℝ) < 1) :
    ∫⁻ n : ℕ+, ENNReal.ofReal (n : ℝ) ∂geometricLawOnOfTail q =
      ENNReal.ofReal (1 / (1 - (q : ℝ))) :=
  sorry

/-- Example 8.12.2 (2): the real tail mass of the tail event `P[X ≥ i] = q ^ (i - 1)` is
stated as the series of atom masses over all trials `k ≥ i` with `i` the trial count,
`(geometricLawOnOfTail q).real (tailEvent id i) =
  ∑' k : ℕ+, if i ≤ k then (q ^ (k - 1) - q ^ k) else 0`. -/
theorem geometricLawOnOfTail_tail_tsum (q : unitInterval) (hq : (q : ℝ) < 1) (i : ℕ+) :
    (geometricLawOnOfTail q).real (tailEvent id i) =
      ∑' k : ℕ+, if i ≤ k then (q : ℝ) ^ ((k : ℕ) - 1) - (q : ℝ) ^ (k : ℕ) else 0 :=
  sorry

/-- Example 8.12.2 (3): geometric-series evaluation of the tail: for failure probability `0 < q < 1`
the atom masses over trials `k ≥ i` sum to `q ^ (i - 1)`,
`∑' k : ℕ+, if i ≤ k then q ^ (k - 1) - q ^ k else 0 = q ^ (i - 1)`. The hypothesis `0 < q` is
redundant given `q < 1` and `q ∈ [0, 1]`, and is kept only as a convenience. -/
theorem geometricLawOnOfTail_tail_hasSum (q : unitInterval) (hq : (q : ℝ) < 1)
    (i : ℕ+) :
    (∑' k : ℕ+, if i ≤ k then (q : ℝ) ^ ((k : ℕ) - 1) - (q : ℝ) ^ (k : ℕ) else 0) =
      (q : ℝ) ^ ((i : ℕ) - 1) :=
  sorry

/-- Example 8.12.2 (4): the expected value of the `ℕ+`-valued geometric random variable with failure
probability `0 < q < 1`, i.e. positive success probability `1 - q`,
`E[X] = 1 / (1 - q)`. The random variable is the trial count `fun n : ℕ+ ↦ (n : ℝ)`; finiteness of
the expectation is a conclusion, not an assumption. The infinite tail series
`E[X] = ∑_{i ≥ 1} P[X ≥ i]` is carried by the extended `ℝ≥0∞`
identity `geometricLawOnOfTail_lintegral_id`
(entry (1)) together with this finite-real identity, while entry (2) gives the real-sum
identity with tail mass `q ^ (i - 1)` and entry (3) evaluates that sum as the geometric
series; no separate real-series equality for `E[X]` is asserted here. The hypothesis `0 < q` is redundant given `q < 1`
and `q ∈ [0, 1]`, and is kept only as a convenience. -/
theorem geometricLawOnOfTail_mean (q : unitInterval) (hq : (q : ℝ) < 1) :
    ∫ n : ℕ+, (n : ℝ) ∂geometricLawOnOfTail q = 1 / (1 - (q : ℝ)) :=
  sorry

/-- Example 8.12.2 (5): success-probability form: with success probability `p > 0` and failure
probability `q = 1 - p`, the geometric random variable has expected value
`E[X] = 1 / (1 - q) = 1 / p`. -/
theorem geometricLawOnOfTail_mean_of_success (p : unitInterval) (hp : 0 < (p : ℝ)) :
    ∫ n : ℕ+, (n : ℝ) ∂geometricLawOnOfTail (unitInterval.symm p) = 1 / (p : ℝ) :=
  sorry

end ProbabilityTheory
