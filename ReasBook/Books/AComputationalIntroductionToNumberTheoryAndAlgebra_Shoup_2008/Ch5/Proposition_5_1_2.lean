/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Proposition_5_1_2_Primorial
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Proposition_5_1_2_Theta
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_1_1_Chebyshev
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_1_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_1_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_1_4

/-!
# Proposition 5.1.2: `∏_{p ≤ x} p < 4 ^ x` and `ϑ(x) = Θ(x)`

Source (Shoup, §5.1, p.107, after Theorem 5.1.4): "Another way of stating the above theorem is:
`∏_{p ≤ x} p < 4 ^ x`." The forward references of the source are Theorems 5.4, 5.5, 5.6 (the
project's `Ch5.Theorem_5_1_2`, `Ch5.Theorem_5_1_3`, `Ch5.Theorem_5_1_4`) and Theorem 5.7 (the
project's `Ch5.Theorem_5_1_5`).

The prime-product bound is the displayed inequality for `x ≥ 1`, with `∏_{p ≤ x} p` read as the
primorial `⌊x⌋₊#`; the strict theta form and the real-exponent product form are the reusable
owners of `Ch5.Proposition_5_1_2_Primorial`, and mathlib's integer version is
`primorial_lt_four_pow`. The remark `ϑ(x) = Θ(x)` is the reusable
`Chebyshev.theta_isTheta_self` of `Ch5.Proposition_5_1_2_Theta`. The source's note that
"Theorem 5.1 follows immediately from Theorems 5.4, 5.5 and 5.6" concerns the already-proved
Chebyshev theorem `Nat.primeCountingReal_isTheta_div_log`, cited below.
-/

@[expose] public section

-- Proposition 5.1.2: another way of stating the Chebyshev estimate is `∏_{p ≤ x} p < 4 ^ x` for
-- real `x ≥ 1`, the product over the primes `p ≤ x` read at `⌊x⌋₊`, i.e. as the primorial. The
-- reusable owner is `Nat.primorial_lt_four_rpow` of `Ch5.Proposition_5_1_2_Primorial`: the strict
-- real-exponent form of Theorem 5.1.4, `ϑ x < (log 4) · x`, refining
-- mathlib's `Chebyshev.theta_le_log4_mul_x`.
#check Nat.primorial_lt_four_rpow
#check Chebyshev.theta_lt_log4_mul
#check primorial_eq_exp_theta

-- Proposition 5.1.2 (2): the remark following Theorem 5.1.4, `ϑ(x) = Θ(x)`, i.e.
-- `Chebyshev.theta =Θ[atTop] (fun x : ℝ ↦ x)`, read from its owner
-- `Chebyshev.theta_isTheta_self` of `Ch5.Proposition_5_1_2_Theta`.
#check Chebyshev.theta_isTheta_self

-- The source's ranking remarks: Theorems 5.4, 5.5, 5.6 (`Ch5.Theorem_5_1_2`,
-- `Ch5.Theorem_5_1_3`, `Ch5.Theorem_5_1_4`) yield the already-proved Chebyshev theorem 5.1, and
-- "Theorem 5.7" of the source is `Ch5.Theorem_5_1_5`.
#check Nat.primeCountingReal_isTheta_div_log
#check Nat.primeCountingReal_theta_isBigO_mul_log
#check Chebyshev.theta_lt_two_log_two_mul
#check Chebyshev.theta_le_log4_mul_x
#check primorial_lt_four_pow
#check Chebyshev.theta_eq_log_primorial

end
