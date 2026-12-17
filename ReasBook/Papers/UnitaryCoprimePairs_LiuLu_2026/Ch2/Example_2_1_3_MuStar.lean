/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.Complex.Basic

public section

/-!
# The arithmetic function `muStar : n ↦ (-1) ^ ω(n)`

The distinct-prime-divisor count `ω(n)` is `n.primeFactors.card` in Mathlib, and
`∏ p ∈ n.primeFactors, u p` is `ArithmeticFunction.prodPrimeFactors u n`.  The
source function `muStar n = (-1) ^ ω(n)` is therefore the constant
`ℂ`-valued arithmetic function `prodPrimeFactors fun _ ↦ (-1)`, which is
exposed here with the concrete value formula and multiplicativity.
-/

namespace ArithmeticFunction

/-- Example 2.1.3. The arithmetic function `muStar n = (-1) ^ ω(n)`, where
`ω(n)` is the number of distinct prime divisors of `n`, realised as the
constant-product function `prodPrimeFactors (fun _ ↦ -1)` (so that
`muStar 0 = 0` by the `ArithmeticFunction` convention). -/
@[expose] public noncomputable def muStar : ArithmeticFunction ℂ :=
  prodPrimeFactors fun _ ↦ (-1 : ℂ)

/-- The value formula for `muStar`: for `n ≠ 0` it is
`(-1) ^ n.primeFactors.card`, and `muStar 0 = 0`. -/
public theorem muStar_apply (n : ℕ) :
    muStar n = if n = 0 then 0 else (-1 : ℂ) ^ n.primeFactors.card := by
  by_cases hn : n = 0
  · rw [hn, if_pos rfl, muStar, ArithmeticFunction.map_zero]
  · rw [if_neg hn, muStar, prodPrimeFactors_apply hn, Finset.prod_const]

/-- The source formula `muStar n = (-1) ^ ω(n)` for nonzero `n`, where
`ω(n) = n.primeFactors.card`; at `n = 0` the arithmetic-function convention
gives `muStar 0 = 0`. -/
public theorem muStar_eq_neg_one_pow_primeFactors_card {n : ℕ} (hn : n ≠ 0) :
    muStar n = (-1 : ℂ) ^ n.primeFactors.card := by
  rw [muStar_apply, if_neg hn]

/-- Example 2.1.3. The function `muStar n = (-1) ^ ω(n)` is multiplicative. -/
public theorem muStar_isMultiplicative : IsMultiplicative muStar :=
  IsMultiplicative.prodPrimeFactors fun _ ↦ (-1 : ℂ)

end ArithmeticFunction

/-- Scoped source notation `muStar n` for `ArithmeticFunction.muStar n`. -/
scoped[ArithmeticFunction.MuStar] notation3:max "muStar(" n ")" =>
  ArithmeticFunction.muStar n

/-- Scoped source notation `muStar n` for `ArithmeticFunction.muStar n`. -/
scoped[ArithmeticFunction.MuStar] notation3 "muStar " n:60 =>
  ArithmeticFunction.muStar n
