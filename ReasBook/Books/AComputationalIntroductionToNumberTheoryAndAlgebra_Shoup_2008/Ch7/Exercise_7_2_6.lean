/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_1_5_DirichletRing
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.Real.Basic

/-!
# Exercise 7.2.6 (Shoup EXERCISE 7.8): the ring of arithmetic functions is an integral domain

Source (Shoup, EXERCISE 7.8, carried as item Exercise 7.2.6):

> Show that the ring `F` of arithmetic functions defined in Example 7.6 is an integral domain.

Here `F` is the carrier `Shoup.ArithmeticFunction ℝ` of real-valued functions on the positive
integers, equipped with pointwise addition and the Dirichlet product as multiplication by
`Shoup.ArithmeticFunction.instCommRing`. The statement is the canonical mathlib notion `IsDomain`,
stated first for an arbitrary commutative domain `R` and then specialized to `ℝ` as the labeled
entry. The element-level no-zero-divisor content is exposed by a companion theorem.

Statements only; every proof body is `:= sorry`.
-/

universe u
public section

namespace Shoup

namespace ArithmeticFunction

/-- The Dirichlet ring of arithmetic functions with values in a commutative domain is again a
domain: being nonzero is detected at some positive index, and the Dirichlet product satisfies
`(f * g) 1 = f 1 * g 1`. -/
noncomputable instance instIsDomain {R : Type u} [CommRing R] [IsDomain R] :
    IsDomain (Shoup.ArithmeticFunction R) where
  exists_pair_ne := sorry
  mul_left_cancel_of_ne_zero := sorry
  mul_right_cancel_of_ne_zero := sorry

/-- Exercise 7.2.6 (Shoup EXERCISE 7.8): the ring `F` of real-valued arithmetic functions defined
in Example 7.6 (with pointwise addition and the Dirichlet product) is an integral domain. -/
instance exercise_7_2_6_integral_domain : IsDomain (Shoup.ArithmeticFunction ℝ) :=
  instIsDomain

/-- Exercise 7.2.6 (Shoup EXERCISE 7.8): the integral-domain assertion in element-level form. In
the real-valued Dirichlet ring `F`, a product of two arithmetic functions is zero only if one
factor is zero, i.e. `F` has no zero divisors. -/
theorem exercise_7_2_6_noZeroDivisors (f g : Shoup.ArithmeticFunction ℝ) :
    f * g = 0 → f = 0 ∨ g = 0 :=
  sorry

end ArithmeticFunction

end Shoup

end
