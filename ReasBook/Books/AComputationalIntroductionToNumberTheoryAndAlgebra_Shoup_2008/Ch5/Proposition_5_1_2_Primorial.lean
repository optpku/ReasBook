/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_1_4
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Primorial

/-!
# Strict Chebyshev estimate for the primorial (foundation of Proposition 5.1.2)

Shoup, §5.1, p.107 (between the proofs of Theorem 5.6 and Theorem 5.7): another way of
stating the Chebyshev estimate `ϑ x < (log 4) x` of Theorem 5.1.4 is
`∏_{p ≤ x} p < 4 ^ x` for `x ≥ 1`, where the product runs over the primes `p ≤ x`.

The chapter's convention (Notation 5.1.2) reads `∏_{p ≤ x} p` at the floor cutoff `⌊x⌋₊`, i.e. as
mathlib's primorial `⌊x⌋₊#`, and mathlib already owns the integer form `n# < 4 ^ n` for `n ≠ 0`
as `Nat.primorial_lt_four_pow`. The reusable statement of this module is the real-exponent form
`primorial_lt_four_pow` and its primorial bridge to the mathlib `θ` bound.
-/

@[expose] public section

open Real

/-- The Chebyshev estimate of Theorem 5.1.4 in strict `log 4` form: for `1 ≤ x` the Chebyshev theta
function satisfies `ϑ x < (log 4) · x`. This is the estimate underlying the primorial bound
`∏_{p ≤ x} p < 4 ^ x`, stated beside mathlib's non-strict `Chebyshev.theta_le_log4_mul_x`. -/
theorem Chebyshev.theta_lt_log4_mul (x : ℝ) (hx : 1 ≤ x) :
    Chebyshev.theta x < Real.log 4 * x :=
  sorry

/-- The real-exponent prime-product bound: for `1 ≤ x`, the product `∏_{p ≤ x} p` of the primes at
most `x` (read at `⌊x⌋₊`, i.e. the primorial `⌊x⌋₊#`) is strictly smaller than `4 ^ x`. This is the
source display `∏_{p ≤ x} p < 4 ^ x`, whose integer counterpart is mathlib's
`Nat.primorial_lt_four_pow`. -/
theorem Nat.primorial_lt_four_rpow (x : ℝ) (hx : 1 ≤ x) :
    (primorial ⌊x⌋₊ : ℝ) < (4 : ℝ) ^ x :=
  sorry

/-- Bridge from the theta estimate to the primorial: `Real.exp (ϑ x) = ⌊x⌋₊#`, i.e. the
exponential of the sum `∑_{p ≤ x} log p` is the product `∏_{p ≤ x} p` of the same primes. This
is `Real.exp` applied to mathlib's `Chebyshev.theta_eq_log_primorial`. -/
theorem primorial_eq_exp_theta (x : ℝ) :
    Real.exp (Chebyshev.theta x) = (primorial ⌊x⌋₊ : ℝ) :=
  sorry

end
