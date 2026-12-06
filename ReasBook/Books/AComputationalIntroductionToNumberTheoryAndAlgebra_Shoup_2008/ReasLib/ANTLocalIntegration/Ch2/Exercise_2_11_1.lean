/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_11_1_Multiplicativity

/-!
# Multiplicativity after dropping the condition `f (1) = 1`

Shoup, Exercise 2.46 (pipeline label `Exercise 2.11.1`). The source definition of a
multiplicative arithmetic function requires `f 1 = 1` together with the coproduct law on positive
coprime inputs. Here `IsCoprimeMultiplicative` keeps only the coproduct law, and the bridge that
extends a positive-input function by `0` at `0` is the existing `toZeroHom`.

The labeled statement records the full classification: a function satisfying the coproduct law is
either identically zero, or multiplicative in the sense of `f 1 = 1` together with the law. The
two cases are separated by `f 1 = 0 ∨ f 1 = 1`, which follows from applying the law to the pair
`m = n = 1` (`f 1 * f 1 = f 1`). In the case `f 1 = 1` the existing bridge
`isCoprimeMultiplicative_iff_map_one_and_toZeroHom_isMultiplicative` identifies the law with
mathlib multiplicativity of the extension by `0`.

Statements only; every proof body is `:= sorry`.
-/

public section

namespace Shoup.ArithmeticFunction

/-- The value-level dichotomy behind Exercise 2.11.1: applying the coproduct law to the coprime
pair `m = n = 1` forces `f 1 * f 1 = f 1`, hence `f 1 = 0` or `f 1 = 1` in a domain. -/
theorem map_one_eq_zero_or_one {R : Type u} [MulZeroOneClass R] [NoZeroDivisors R]
    (f : Shoup.ArithmeticFunction R) (hf : IsCoprimeMultiplicative f) :
    f 1 = 0 ∨ f 1 = 1 :=
  sorry

/-- Exercise 2.11.1: with the requirement `f 1 = 1` dropped but the coproduct law kept, every
solution is the zero function or else multiplicative, meaning `f 1 = 1` together with the
coproduct law on coprime positive integers. -/
theorem eq_zero_or_map_one_and_isCoprimeMultiplicative {R : Type u} [MulZeroOneClass R]
    [NoZeroDivisors R] (f : Shoup.ArithmeticFunction R) (hf : IsCoprimeMultiplicative f) :
    (∀ n : {k : ℕ // 0 < k}, f n = 0) ∨ (f 1 = 1 ∧ IsCoprimeMultiplicative f) :=
  sorry

/-- The "everywhere zero" step of Exercise 2.11.1: if a coproduct-law function vanishes at `1`,
then applying the law to `(1, n)` and cancelling the factor `f 1` in a domain forces `f n = 0`
for every positive `n`. -/
theorem map_eq_zero_of_map_one_eq_zero {R : Type u} [MulZeroOneClass R] [NoZeroDivisors R]
    (f : Shoup.ArithmeticFunction R) (hf : IsCoprimeMultiplicative f) (h1 : f 1 = 0) :
    ∀ n : {k : ℕ // 0 < k}, f n = 0 :=
  sorry

end Shoup.ArithmeticFunction

end
