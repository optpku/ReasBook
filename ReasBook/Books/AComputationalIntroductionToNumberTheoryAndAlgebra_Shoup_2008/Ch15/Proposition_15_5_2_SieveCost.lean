/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_7_1_PrimeSums
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_3_1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sieve cost of the quadratic sieve (Proposition 15.5.2 foundation)

Shoup, §15.4.2 *The quadratic sieve algorithm*, Proposition 15.5.2: the sieving procedure costs
`len(n)^{O(1)}` times `∑_{p ≤ y} z/p = z ∑_{p ≤ y} 1/p`.

This module owns the reusable cost datum `Nat.sieveCost z y = z · ∑_{p ≤ y} 1/p`, together with
the four reciprocal-prime estimates of the displayed chain: the exact finite-sum identity,
`O(z log log y)` (Theorem 5.3.1, Mertens), `z^{1+o(1)}` under the §15.4.2 subexponential regime,
and the coarser `O(log y)` bound. The source-facing traversal model is in the item file.
-/

@[expose] public section

namespace Nat

/-- The §15.4.2 reciprocal-prime work of the sieve: `z · ∑_{p ≤ y} 1/p`, one reciprocal-prime
unit of work per sieve center, summed over the primes `p ≤ y`. -/
noncomputable def sieveCost (z y : ℕ) : ℝ := (z : ℝ) * sumPrimeReciprocals (y : ℝ)

/-- The defining unfolding of `Nat.sieveCost`: `sieveCost z y = z · Σ_{p ≤ y} 1/p` as a finite
sum over the canonical primes `p ≤ ⌊y⌋₊`. -/
theorem sieveCost_def (z y : ℕ) :
    sieveCost z y = (z : ℝ) * ∑ p ∈ primesLE ⌊(y : ℝ)⌋₊, (1 / (p : ℝ)) :=
  sorry

/-- The displayed identity of the source: `sieveCost z y = z · Σ_{p ≤ y} 1/p`
`= Σ_{p ≤ y} z/p`. -/
theorem sieveCost_eq_mul_sum (z y : ℕ) :
    sieveCost z y = (z : ℝ) * ∑ p ∈ primesLE y, (1 / (p : ℝ)) :=
  sorry

/-- The displayed identity in the `Σ z/p` presentation: the reciprocal-prime work is the finite
sum of the per-prime costs `z/p`. -/
theorem sieveCost_eq_sum_div (z y : ℕ) :
    sieveCost z y = ∑ p ∈ primesLE y, (z : ℝ) / (p : ℝ) :=
  sorry

/-- Proposition 15.5.2 foundation: the reciprocal-prime work `z ∑_{p ≤ y} 1/p` is
`O(z log log y)` for each fixed sieve length `z`, by Mertens' estimate (Theorem 5.3.1), in the
regime `y ≥ 3` where `log log y` is used. -/
theorem sieveCost_isBigO_logLog (z : ℕ) :
    (fun y : ℕ ↦ sieveCost z y) =O[Filter.atTop ⊓ Filter.principal {y : ℕ | 3 ≤ y}]
      (fun y : ℕ ↦ (z : ℝ) * Real.log (Real.log (y : ℝ))) :=
  sorry

/-- Proposition 15.5.2 foundation: the coarser estimate of the source remark, `Σ_{p ≤ y} 1/p`
is `O(log y)`, equivalently the reciprocal-prime work `z ∑_{p ≤ y} 1/p` is `O(z log y)` for
each fixed `z`; this is all that the application needs. -/
theorem sieveCost_isBigO_log (z : ℕ) :
    (fun y : ℕ ↦ sieveCost z y) =O[Filter.atTop ⊓ Filter.principal {y : ℕ | 3 ≤ y}]
      (fun y : ℕ ↦ (z : ℝ) * Real.log (y : ℝ)) :=
  sorry

/-- Proposition 15.5.2 foundation: in the §15.4.2 regime where `2 ≤ y` and the sieve length `z`
grows faster than every fixed power of `y` (in particular `y ≤ z` eventually), the
reciprocal-prime work is `z^{1+o(1)}`. -/
theorem sieveCost_eq_zPow_one_add_littleO (y z : ℕ → ℕ)
    (hy : ∀ᶠ n in Filter.atTop, 2 ≤ y n) (hz : ∀ᶠ n in Filter.atTop, y n ≤ z n) :
    ∃ eps : ℕ → ℝ, Asymptotics.IsLittleO Filter.atTop eps (fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ n in Filter.atTop,
        sieveCost (z n) (y n) ≤ (z n : ℝ) ^ (1 + eps n) :=
  sorry

end Nat

end
