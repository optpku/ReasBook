/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_3_SpecialFunctions

/-!
# Definition 2.11.3 (Shoup, §2.9 "Summations over divisors")

The source introduces three special arithmetic functions `I`, `1`, and `μ`. This item owns the
concrete data and value laws for `I` and `1`, at the source carrier `Shoup.ArithmeticFunction R`:

* `identity` is `I`: `I(n) = 1` if `n = 1` and `I(n) = 0` otherwise;
* `constOne` is `1`: `1(n) = 1` for every positive `n`.

The Möbius function `μ` is introduced in prose here and its prime-factorization formula is owned by
the separate `μ` item, so it is not declared in this file.

`I` is mathlib's canonical `1 : ArithmeticFunction R` after zero extension
(`toZeroHom_identity`), so the canonical normal forms `ArithmeticFunction.one_apply`,
`ArithmeticFunction.one_one` and `ArithmeticFunction.one_apply_ne` apply to it.

Statements only; every proof body is `:= sorry`.
-/

public section

open Shoup.ArithmeticFunction

/- Definition 2.11.3 (1): `I` is the arithmetic function with `I(1) = 1` and `I(n) = 0` for
`n > 1`; see `Shoup.ArithmeticFunction.identity` and its value lemmas `identity_apply_one`,
`identity_apply_ne` and `identity_apply`. -/
#check (Shoup.ArithmeticFunction.identity)

/- Definition 2.11.3 (2): `1` is the constant arithmetic function with `1(n) = 1` for all
positive `n`; see `Shoup.ArithmeticFunction.constOne` and `constOne_apply`. -/
#check (Shoup.ArithmeticFunction.constOne)

/- Canonical normal forms for mathlib's identity arithmetic function, the target of the bridge
`Shoup.ArithmeticFunction.toZeroHom_identity`. -/
#check @_root_.ArithmeticFunction.one_apply
#check @_root_.ArithmeticFunction.one_one
#check @_root_.ArithmeticFunction.one_apply_ne

end
