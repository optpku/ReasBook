/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_1
public import Mathlib.Data.Complex.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta

/-!
# Notation 2.11.1: arithmetic functions and summations over divisors

The source paragraph opens §2.9:

> We close this chapter with a brief treatment of summations over divisors. To this end, we
> introduce some terminology and notation.

The item introduces the arithmetic-function terminology for the purpose of summation over
divisors. The carrier it announces, an arithmetic function, is owned by
`Shoup.ArithmeticFunction R := {n : ℕ // 0 < n} → R` from Definition 2.11.1, with the reals as the
source's literal value type and the complex numbers as the parenthetical generalization. The
announced summations over divisors are the canonical mathlib divisor sums
`∑ d ∈ n.divisors, ...` and the Dirichlet product on `ArithmeticFunction R`. The later §2.9
notions (the unit `1` / identity `I`, the constant function `1` = `ζ`, and the Möbius function
`μ`) are owned by the subsequent items of §2.9.

This item is a pure canonical-reuse record, so the source-facing mapping is the labeled `#check`
block below rather than a new declaration.
-/

public section

/- Notation 2.11.1: summations over divisors. The §2.9 opening introduces terminology for
summations over divisors: an
arithmetic function is a function from the positive integers into `ℝ` (the source also allows
complex values). That carrier is already the repository owner `Shoup.ArithmeticFunction R`, with
`toZeroHom` as its bridge to mathlib's canonical `ArithmeticFunction R`. The divisor summations
announced here are recorded by `Nat.divisors`, `ArithmeticFunction.mul_apply`, and
`ArithmeticFunction.coe_zeta_mul_apply`. Nothing here is restated as a new declaration. -/

#check @Shoup.ArithmeticFunction ℝ
#check @Shoup.ArithmeticFunction ℂ
#check @Shoup.ArithmeticFunction.toZeroHom ℝ
#check @Shoup.ArithmeticFunction.toZeroHom_apply ℝ
#check @_root_.ArithmeticFunction
#check Nat.divisors
#check @ArithmeticFunction.mul_apply
#check @ArithmeticFunction.coe_zeta_mul_apply

end
