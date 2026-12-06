/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_15_ProbCompositeRPBit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

/-!
# Theorem 10.3.3: an explicit bound on `γ′(ℓ, 1)`

Source (Shoup, §10.3.3, Theorem 10.6): for all `ℓ ≥ 2`,
`γ′(ℓ, 1) ≤ ℓ² · 4^(2 − √ℓ)`, where `γ′(ℓ, k)` is the probability that Algorithm `RP′`
with a `k`-round Miller–Rabin test outputs a composite.

The failure datum `Ch10.probCompositeRPBit l k = γ′(ℓ, k)` is owned by
`Ch10.Proposition_10_3_15_ProbCompositeRPBit`.
-/

@[expose] public section

namespace Ch10

/-- Theorem 10.3.3 (source Theorem 10.6): for all `ℓ ≥ 2`, the single-round failure probability
`γ′(ℓ, 1)` of Algorithm `RP′` satisfies `γ′(ℓ, 1) ≤ ℓ² · 4^(2 − √ℓ)`. -/
theorem probCompositeRPBit_one_le_sqrt (l : ℕ) (hl : 2 ≤ l) :
    probCompositeRPBit l 1 ≤ (l : ℝ) ^ 2 * (4 : ℝ) ^ (2 - Real.sqrt (l : ℝ)) := sorry

end Ch10

end
