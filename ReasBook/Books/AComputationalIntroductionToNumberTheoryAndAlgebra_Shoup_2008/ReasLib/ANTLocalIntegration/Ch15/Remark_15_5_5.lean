/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Remark 15.5.5: the quadratic sieve reduces the exponent constant below the SEF constant

Shoup, §15.4.2 *The quadratic sieve algorithm*. The source reads

> Thus, we have reduced the constant in the exponent from `2√2` (for Algorithm SEF with the
> more accurate smoothness density estimates) to `3/(2√2) ≈ 1.061`.

The quadratic sieve bound `exp[(3/(2√2) + o(1)) s]` with jerk `s = √(log n · log log n)` is owned
by `Ch15.quadraticSieveRunningTime_le`, and the SEF bound `exp[(2√2 + o(1)) s]` by
`Ch15.expectedRunTime_le`. This item records the source's comparison of the two exponent
constants: `3/(2√2) < 2√2`, and in particular `3/(2√2) < 2`.
-/

public section

namespace Ch15

/-- **Remark 15.5.5 (1).** The quadratic sieve exponent constant `3/(2√2)` is strictly smaller
than the SEF exponent constant `2√2` of `Ch15.expectedRunTime_le`. -/
theorem quadraticSieve_constant_lt_sef_sqrt_two :
    3 / (2 * Real.sqrt 2) < 2 * Real.sqrt 2 :=
  sorry

/-- **Remark 15.5.5 (2).** The reduction over `2`: the quadratic sieve exponent constant
`3/(2√2) ≈ 1.061` is strictly smaller than `2`, since `2 < 2√2`. -/
theorem quadraticSieve_constant_lt_two :
    3 / (2 * Real.sqrt 2) < 2 :=
  sorry

end Ch15

end
