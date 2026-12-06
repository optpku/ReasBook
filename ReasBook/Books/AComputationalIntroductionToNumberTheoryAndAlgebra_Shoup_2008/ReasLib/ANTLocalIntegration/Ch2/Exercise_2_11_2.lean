/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_1_Arithmetic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_11_2_RootCount

/-!
# Exercise 2.11.2 (Shoup, Exercise 2.47): the root-count function is multiplicative

Let `f` be a polynomial with integer coefficients, and for each positive integer `n` let
`ω_f(n)` be the number of integers `x ∈ {0,…,n−1}` with `f(x) ≡ 0 [ZMOD n]`.

Translation dictionary: the residue classes modulo `n` are the elements of `ZMod n`, whose `n`
canonical representatives are `Fin n`; the reduction of `f` modulo `n` is
`f.map (Int.castRingHom (ZMod n))`, and `f(x) ≡ 0 [ZMOD n]` is
`(f.map (Int.castRingHom (ZMod n))).eval ((x : ℤ) : ZMod n) = 0`. The concrete data owner is
`Shoup.ArithmeticFunction.rootCount : Shoup.ArithmeticFunction ℕ`, and multiplicativity is the
canonical predicate `ArithmeticFunction.IsMultiplicative` for the extension by zero
`toZeroHom (rootCount f)`.

By the Chinese remainder theorem a class modulo `m * n` for coprime `m, n` is exactly a pair of
classes modulo `m` and modulo `n`, and the congruence `f(x) ≡ 0` holds for such a pair precisely
when it holds in both components (`card_rootSet_prod`), which yields multiplicativity.
-/

public section

open Polynomial

namespace Shoup

namespace ArithmeticFunction

/-- Exercise 2.11.2 (Shoup, Exercise 2.47). Let `f` be a polynomial with integer coefficients,
and for each positive integer `n` let `ω_f(n)` be the number of integers `x ∈ {0,…,n−1}` such
that `f(x) ≡ 0 [ZMOD n]`. Then `ω_f`, read as the arithmetic function
`toZeroHom (rootCount f) : ArithmeticFunction ℕ`, is multiplicative:
`ω_f(1) = 1` and `ω_f(m * n) = ω_f(m) * ω_f(n)` whenever `m` and `n` are coprime. -/
theorem rootCount_isMultiplicative (f : Polynomial ℤ) :
    (toZeroHom (rootCount f) : _root_.ArithmeticFunction ℕ).IsMultiplicative :=
  sorry

end ArithmeticFunction

end Shoup

end
