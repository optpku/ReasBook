/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_17_30_ZeroSet

/-!
# Exercise 16.17.30: relatively prime plane curves meet in finitely many points

Source (Shoup, Exercise 16.53). Let `F` be a field and let `g, h ∈ F[X,Y]`. If `g` and `h` are
relatively prime, then `V(g,h) = {(x,y) ∈ F × F : g(x,y) = h(x,y) = 0}` is finite. The concrete
zero set is `Ch16.zeroSet` and relative primality is `Ch16.RelativelyPrime` (`IsRelPrime`).
The source hint is to pass to the rings `F(X)[Y]` and `F(Y)[X]`, whose concrete images are
`Ch16.fractionalize` and `Ch16.fractionalizeSwap`; the evaluation bridges
`Ch16.fractionalize_aeval` and `Ch16.fractionalizeSwap_aeval` recover the two-variable
evaluation at a point `(a,b)`.
-/

@[expose] public section

noncomputable section

open MvPolynomial Polynomial

namespace Ch16

/-- **Exercise 16.17.30**: let `F` be a field and let `g, h ∈ F[X,Y]` be relatively prime. Then
the common zero set `V(g,h) = {(x,y) ∈ F × F : g(x,y) = h(x,y) = 0}` is finite. -/
theorem exercise_16_17_30 {F : Type u} [Field F] {g h : MvPolynomial (Fin 2) F}
    (hgh : RelativelyPrime g h) : (zeroSet g h).Finite :=
  sorry

end Ch16
