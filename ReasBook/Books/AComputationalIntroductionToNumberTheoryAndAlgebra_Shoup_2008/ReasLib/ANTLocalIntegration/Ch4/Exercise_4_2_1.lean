/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_2_2_ExtendedEuclid

/-!
# Bézout coefficients for the integer gcd (Shoup §4.2, Exercise 4.2.1)

Source (Shoup, §4.2): for integers `a` and `b`, with `d := gcd(a, b)`, Theorem 1.8 gives
integers `s` and `t` with `a * s + b * t = d`, and the extended Euclidean algorithm computes
such `s` and `t` efficiently. The source's next theorem defines the computed quantities
(the coefficient sequences `s_i`, `t_i`); those belong to the following item and are not
introduced here.

This item introduces no new data owner. The labelled statement is the existence of the
coefficients over `ℤ`; the companion bridges name the concrete computable witness pair
(`Int.gcdA`, `Int.gcdB`) and the project's bundled EEA output `ExtendedEuclid`.
-/

public section

namespace ExtendedEuclid

/-- Exercise 4.2.1: for integers `a` and `b` there exist integers `s` and `t` such that
`a * s + b * t = Int.gcd a b`. This is the Bézout consequence of Theorem 1.8 for the integer
gcd `d := gcd(a, b)`. -/
theorem bezout_exists (a b : ℤ) : ∃ s t : ℤ, a * s + b * t = (Int.gcd a b : ℤ) :=
  sorry

/-- The extended Euclidean algorithm's coefficients realize Bézout's identity: the computable
pair `Int.gcdA a b`, `Int.gcdB a b` satisfies `a * Int.gcdA a b + b * Int.gcdB a b =
Int.gcd a b`. This is the explicit-witness form of `bezout_exists`. -/
theorem bezout_exists_via_gcdA (a b : ℤ) :
    a * Int.gcdA a b + b * Int.gcdB a b = (Int.gcd a b : ℤ) :=
  sorry

/-- The Bézout coefficients form a signed certificate for `(a, b)` with `d = Int.gcd a b`:
there exist `s t : ℤ` with `IsCertificate a b (Int.gcd a b : ℤ) s t`. -/
theorem bezout_exists_certificate (a b : ℤ) :
    ∃ s t : ℤ, IsCertificate a b (Int.gcd a b : ℤ) s t :=
  sorry

end ExtendedEuclid

end
