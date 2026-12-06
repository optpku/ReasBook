/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_11_1_Geometric
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# The truncated number of fair trials through the first success

The reusable law behind Exercise 8.4.13: fair trials are run until the first success (a head,
with success probability `1/2`), or until `n` trials have occurred, whichever comes first. The observable
number of trials is `min Y n`, where `Y : ℕ+` is the total number of trials through the first
success with mass `2⁻ᵏ` (`ProbabilityTheory.PositiveFirstHead`). Its law is the pushforward
`ProbabilityTheory.truncatedFirstHeadCount n` of `PositiveFirstHead` along `min · n`.

The point-mass, support, expectation, and finite-sum formulas are stated as separate atomic
companions so that later stopping-count items can import this module directly.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

namespace ProbabilityTheory

/-- The law of the number of fair trials carried out when a success ends the experiment, capped
at `n` trials: the pushforward of `PositiveFirstHead` along the truncation `k ↦ min k n`. -/
noncomputable def truncatedFirstHeadCount (n : ℕ) : PMF ℕ :=
  PMF.map (fun k : ℕ+ ↦ min (k : ℕ) n) PositiveFirstHead

/-- Every outcome of the truncated experiment occurs by trial `n`. -/
theorem truncatedFirstHeadCount_le (n : ℕ) {k : ℕ} (hk : k ∈ (truncatedFirstHeadCount n).support) :
    k ≤ n := sorry

/-- The truncated experiment ends with certainty at trial `n` exactly when no success occurred in
the first `n - 1` trials: the mass at `n` is the geometric tail mass `2^{-(n-1)}`. -/
theorem truncatedFirstHeadCount_apply_eq (n : ℕ) (hn : 1 ≤ n) :
    ((truncatedFirstHeadCount n n : ℝ≥0∞)).toReal = ((2 : ℝ) ^ (n - 1))⁻¹ := sorry

/-- For `k < n` the truncated experiment ends at trial `k` exactly when the first success is at
trial `k`, so the mass at `k` is `2⁻ᵏ`. -/
theorem truncatedFirstHeadCount_apply_lt (n k : ℕ) (hk : k < n) :
    ((truncatedFirstHeadCount n k : ℝ≥0∞)).toReal =
      if k = 0 then 0 else ((2 : ℝ) ^ k)⁻¹ := sorry

/-- The expected number of trials of the truncated experiment, as the discrete integral against
the pushforward law: `E[min Y n] = ∑' k : ℕ+, min k n * 2⁻ᵏ`. -/
theorem truncatedFirstHeadCount_expectation (n : ℕ) :
    ∫ k, (k : ℝ) ∂((truncatedFirstHeadCount n).toMeasure) =
      ∑' k : ℕ+, (min (k : ℕ) n : ℝ) * (PositiveFirstHead k).toReal := sorry

/-- The expected number of trials of the truncated experiment in finite-sum form:
`E[min Y n] = ∑_{k < n} 2⁻ᵏ`, for fair coin trials. -/
theorem truncatedFirstHeadCount_expectation_eq_sum (n : ℕ) :
    ∫ k, (k : ℝ) ∂((truncatedFirstHeadCount n).toMeasure) =
      ∑ k ∈ Finset.range n, ((2 : ℝ) ^ k)⁻¹ := sorry

end ProbabilityTheory
