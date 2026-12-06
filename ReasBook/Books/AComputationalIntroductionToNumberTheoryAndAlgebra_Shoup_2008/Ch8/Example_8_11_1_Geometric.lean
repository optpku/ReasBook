/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Number of fair tosses through the first head

A fair coin is tossed until it comes up heads, and `k` is the total number of tosses. The sample
space is the set of positive integers `ℕ+` and the mass of `k` is `2⁻ᵏ`. Mathlib's
`ProbabilityTheory.geometricMeasure` counts the *failures before* the first success over `ℕ`;
writing `m = k - 1`, its mass `(1 / 2) ^ m * (1 / 2)` is exactly `2⁻ᵏ`. The bundled law
`PositiveFirstHead` is obtained by reindexing that measure along the order isomorphism
`ℕ ≃o ℕ+`, so that the public object lives on the source's sample space `ℕ+`.
-/

open scoped ENNReal

@[expose] public section

namespace ProbabilityTheory

/-- The order isomorphism `ℕ ≃o ℕ+` sending the number `m` of failures before the first head to the
number `m + 1` of tosses through the first head. -/
noncomputable abbrev positiveFirstHeadIndex : ℕ ≃o ℕ+ :=
  OrderIso.pnatIsoNat.symm

/-- Example 8.11.1. The discrete probability distribution of the total number `k` of fair coin
tosses up to and including the first head, on the positive-integer sample space `ℕ+`, with mass
`P k = 2⁻ᵏ`. It is the half-parameter geometric measure on `ℕ`, reindexed along
`OrderIso.pnatIsoNat`. -/
noncomputable def PositiveFirstHead : PMF ℕ+ :=
  PMF.map positiveFirstHeadIndex
    ((geometricMeasure (⟨1 / 2, by norm_num⟩ : unitInterval)).toPMF)

/-- Example 8.11.1. The point mass of `PositiveFirstHead` at `k : ℕ+` is the source value
`2⁻ᵏ`. -/
theorem PositiveFirstHead_apply (k : ℕ+) :
    PositiveFirstHead k = ((2 : ℝ≥0∞) ^ (k : ℕ))⁻¹ := sorry

/-- Example 8.11.1. The real-valued point mass of `PositiveFirstHead` at `k : ℕ+` is the source
probability `2⁻ᵏ`. -/
theorem PositiveFirstHead_apply_real (k : ℕ+) :
    (PositiveFirstHead k).toReal = ((2 : ℝ) ^ (k : ℕ))⁻¹ := sorry

/-- Example 8.11.1. Normalization of the bundled law `PositiveFirstHead` in `ℝ≥0∞`: the
probabilities sum to one. -/
theorem PositiveFirstHead_hasSum :
    HasSum (fun k : ℕ+ => PositiveFirstHead k) 1 := sorry

/-- Example 8.11.1. The source total-mass identity over the positive integers,
`∑_{k ≥ 1} 2⁻ᵏ = 1`, together with convergence of the non-negative series. -/
theorem PositiveFirstHead_hasSum_real :
    HasSum (fun k : ℕ+ => ((2 : ℝ) ^ (k : ℕ))⁻¹) 1 := sorry

end ProbabilityTheory
