/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_1_Arithmetic
public import Mathlib.Data.Complex.Basic

/-!
# Definition 2.11.1: arithmetic functions

Source (Shoup, §2.9 "Summations over divisors", opening of the section):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 63.


So an arithmetic function is a map `{n : ℕ // 0 < n} → R` on the positive integers, with the reals
as the source's literal value type and an arbitrary value type `R` (in particular `ℂ`) as the
standard generalization that the source flags parenthetically.

The owner `Shoup.ArithmeticFunction R`, its constructor `ofNatFun`, and the bridge `toZeroHom` to
mathlib's canonical owner `ArithmeticFunction R := ZeroHom ℕ R` live in the directly importable
foundation module `Ch2.Definition_2_11_1_Arithmetic`. The mathlib owner is total on `ℕ` and forces
`f 0 = 0`, so it is an analogue, not the source notion; `toZeroHom` carries the source object into
the API for the Dirichlet product, multiplicativity, and Möbius inversion of §2.9.

Statements only; every proof body is `:= sorry`.
-/

public section

/-! Canonical mathlib owners cited by Definition 2.11.1, recorded for reuse. -/

#check @_root_.ArithmeticFunction
#check @ArithmeticFunction.mul_apply
#check @ArithmeticFunction.IsMultiplicative
#check @Shoup.ArithmeticFunction
#check @Shoup.ArithmeticFunction.ofNatFun
#check @Shoup.ArithmeticFunction.toZeroHom

/-! Definition 2.11.1 (1): the source's literal reading — an arithmetic function is a function from
the positive integers into the reals — is the source owner instantiated at `ℝ`. -/
#check @Shoup.ArithmeticFunction ℝ

/-! Definition 2.11.1 (2): the parenthetical generalization flagged by the source — one usually
considers complex-valued arithmetic functions as well — is the same owner instantiated at `ℂ`. -/
#check @Shoup.ArithmeticFunction ℂ

end
