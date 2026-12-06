/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_6_4_ComplexQuotient
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_6_4_NormalForm
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_6_4_ComplexEquiv

/-!
# Definition 7.6.4: `ℝ[X] / (X ^ 2 + 1)` as the algebraic model of `ℂ`

Shoup's definition: with `f := X ^ 2 + 1 ∈ ℝ[X]` and `i := [X]_f ∈ ℝ[X] / (f)`, every class is
uniquely `a + b * i`; moreover `i ^ 2 = -1` and, for all real `a, b, a', b'`,

`(a + bi) + (a' + b'i) = (a + a') + (b + b')i` and
`(a + bi) * (a' + b'i) = (a a' - b b') + (a b' + a' b)i`,

so `ℂ` and `ℝ[X] / (f)` are essentially the same as rings. The source adopts the quotient
`ℝ[X] / (X ^ 2 + 1)` as its algebraically correct model of `ℂ`.

The quotient carrier, the imaginary unit, and the real-coefficient embedding live in
`Ch7.Definition_7_6_4.ComplexQuotient`; the unique `a + b * i` presentation and the two arithmetic
rules live in `Ch7.Definition_7_6_4.NormalForm`; the ring comparison with mathlib's `ℂ` lives in
`Ch7.Definition_7_6_4.ComplexEquiv`. This item only identifies the corresponding canonical API.
-/

open Polynomial

namespace Ch7

namespace Definition_7_6_4

/-!
Definition 7.6.4: the quotient ring `ℝ[X] / (X ^ 2 + 1)` with its imaginary unit `i`, the
coordinate presentation `a + b * i`, the source's addition and multiplication rules, and the ring
comparison with `ℂ`.
-/

#check Ch7.Definition_7_6_4.complexPolynomial
#check Ch7.Definition_7_6_4.ComplexQuotient
#check Ch7.Definition_7_6_4.i
#check Ch7.Definition_7_6_4.i_sq
#check Ch7.Definition_7_6_4.realCoef
#check Ch7.Definition_7_6_4.mkAlgHom_X
#check Ch7.Definition_7_6_4.normalForm
#check Ch7.Definition_7_6_4.ofPair
#check Ch7.Definition_7_6_4.ofPair_apply
#check Ch7.Definition_7_6_4.normalForm_apply
#check Ch7.Definition_7_6_4.normalForm_ofPair
#check Ch7.Definition_7_6_4.ofPair_normalForm
#check Ch7.Definition_7_6_4.existsUnique_ofPair
#check Ch7.Definition_7_6_4.add
#check Ch7.Definition_7_6_4.mul
#check Ch7.Definition_7_6_4.toComplex
#check Ch7.Definition_7_6_4.toComplex_mk
#check Ch7.Definition_7_6_4.toComplex_ofPair
#check Ch7.Definition_7_6_4.toComplex_eq_ofReal_mul_i

end Definition_7_6_4

end Ch7
