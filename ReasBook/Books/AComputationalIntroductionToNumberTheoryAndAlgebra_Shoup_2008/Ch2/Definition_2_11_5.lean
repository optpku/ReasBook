/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_1_Arithmetic

/-!
# Multiplicative arithmetic functions

Source: Shoup, §2.9 "Summations over divisors", Definition 2.11.5.
-/

public section

/-! Definition 2.11.5. An arithmetic function `f` is multiplicative if `f 1 = 1` and
`f (n * m) = f n * f m` whenever `n` and `m` are coprime positive integers.

This is mathlib's canonical predicate `ArithmeticFunction.IsMultiplicative`, a `Prop`-valued
property of `f : ArithmeticFunction R` for `[MonoidWithZero R]`:
`IsMultiplicative f ↔ f 1 = 1 ∧ ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n`.
The source's restriction to positive `n` and `m` is recorded exactly, in both directions, by
`ArithmeticFunction.IsMultiplicative.iff_ne_zero`; the two defining clauses are exposed by
`map_one` and `map_mul_of_coprime`. The positive-integer reading of an arithmetic function is
related to `f : ArithmeticFunction R` by `Shoup.ArithmeticFunction.toZeroHom`.

The value type is generalized from `ℝ` to an arbitrary `[MonoidWithZero R]`, and arithmetic
functions are total functions `ℕ → R` vanishing at `0` (the canonical owner). -/

#check @ArithmeticFunction.IsMultiplicative
#check @ArithmeticFunction.IsMultiplicative.iff_ne_zero
#check @ArithmeticFunction.IsMultiplicative.map_one
#check @ArithmeticFunction.IsMultiplicative.map_mul_of_coprime

end
