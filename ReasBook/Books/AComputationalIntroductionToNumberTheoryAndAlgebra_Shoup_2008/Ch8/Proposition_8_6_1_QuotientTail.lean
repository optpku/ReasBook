/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_6_1_FactorialThreshold
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# The factorial-quotient tail of `n/k!`

This module holds the numerical core of `Proposition 8.6.1` (the final step of the proof of
Theorem 8.29, §8.6, balls and bins):

* the source's observation that each term of `{n/k!}` is at most half the previous term, as an
  exact divisibility `2 · (k+1)! ∣ 2 · n` implying `n/(k+1)! ≤ (n/k!)/2` in `ℝ`;
* the resulting tail bound `∑_{ℓ ≥ 0} n/(F(n)+1+ℓ)! ≤ ∑_{ℓ ≥ 0} 2^{-ℓ} = 2`,
  covering the whole block `k > F(n)` of the source display;
Claim 2 (`F(n) ∼ log n / log log n`) is stated once, with natural logarithms, as
`BallsAndBins.factorialThreshold_isEquivalent` in `Ch8.Remark_8_6_2`. -/

public section

namespace Nat

open Filter Asymptotics

/-- Bound on the tail of the factorial quotient: each term of the block `k > F(n)` is dominated
by a successive halving of `n/(F(n)+1)! ≤ 1`, whence
`∑_{ℓ ≥ 0} n/(F(n)+1+ℓ)! ≤ ∑_{ℓ ≥ 0} 2^{-ℓ} = 2`. The index runs from `ℓ = 0` so that the
first tail term `n/(F(n)+1)!` is included. -/
theorem sum_div_factorial_tail_le_two (n : ℕ) :
    ∑' ℓ : ℕ, ((n / ((factorialThreshold n + 1) + ℓ) ! : ℕ) : ℝ) ≤ 2 := by
  sorry

end Nat

end
