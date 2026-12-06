/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_6_4_ComplexQuotient
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_6_4_NormalForm
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_6_4_ComplexEquiv
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_6_16

/-!
# Example 7.6.17: the special case `f := X ^ 2 + 1` over `ℝ`

Source Example 7.56, a special case of Example 7.55 with `f := X ^ 2 + 1 ∈ ℝ[X]` and
`E := ℝ[X]/(f)`, `i := [X]_f`. The carrier, the imaginary unit, the coordinates `a + b * i`, the
arithmetic rules and the comparison with `ℂ` are owned by `Ch7.Definition_7_6_4`; this file holds
only the labeled source-facing bridges, each of which instantiates those general results at
`f = X ^ 2 + 1`.

The uniqueness of the coordinates uses injectivity of the coefficient map `ℝ → E`
(`Example 7.6.16`) together with uniqueness of the degree-`< 2` representative
(`Proposition 7.6.2`).

All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

open Polynomial

namespace Ch7

namespace Example_7_6_17

open Ch7.Definition_7_6_4

/-- Example 7.6.17 (1). Every element of `ℝ[X] / (X ^ 2 + 1)` is uniquely of the form `a + b * i`
with `a b ∈ ℝ`, i.e. with `i := [X]_f` there is a unique real pair `(a, b)` with
`z = ofPair (a, b)`. -/
theorem unique_coordinates (z : ComplexQuotient) :
    ∃! p : ℝ × ℝ, z = ofPair p :=
  sorry

/-- Example 7.6.17 (2). With `i := [X]_f ∈ ℝ[X] / (X ^ 2 + 1)`, the imaginary unit satisfies
`i ^ 2 = -1`. -/
theorem i_sq : i ^ 2 = -1 :=
  sorry

/-- Example 7.6.17 (3). The addition rule: for all `a b a' b' ∈ ℝ`,
`(a + b i) + (a' + b' i) = (a + a') + (b + b') i` in `ℝ[X] / (X ^ 2 + 1)`. -/
theorem add_ofPair (a b a' b' : ℝ) :
    ofPair (a, b) + ofPair (a', b') = ofPair (a + a', b + b') :=
  sorry

/-- Example 7.6.17 (4). The multiplication rule: for all `a b a' b' ∈ ℝ`,
`(a + b i) * (a' + b' i) = (a a' - b b') + (a b' + a' b) i` in `ℝ[X] / (X ^ 2 + 1)`. -/
theorem mul_ofPair (a b a' b' : ℝ) :
    ofPair (a, b) * ofPair (a', b') =
      ofPair (a * a' - b * b', a * b' + a' * b) :=
  sorry

/-- Example 7.6.17 (5). The rings `ℝ[X] / (X ^ 2 + 1)` and `ℂ` are essentially the same: the
comparison `toComplex` is a ring equivalence sending `i` to `Complex.I` and the real class
`realCoef a` to the real number `(a : ℂ)`. -/
theorem toComplex_ringEquiv :
    (toComplex i = Complex.I) ∧ (∀ a : ℝ, toComplex (realCoef a) = (a : ℂ)) :=
  sorry

end Example_7_6_17

end Ch7

end
