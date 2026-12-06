/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.RingTheory.MvPolynomial.BivariateExample

/-!
# Proposition 7.4.2: the three degrees of a worked bivariate polynomial

Shoup, §7.2.4 "Multi-variate polynomials" (source Example 7.32, PDF p.184): in the ring
`ℤ[X, Y]` the bivariate polynomial

`g = (5X ^ 2 - 3X + 4) * Y + (2X ^ 2 + 1)`

is exhibited, and its three degree invariants are read off:

* `Deg(g) = 3` (the total degree),
* `deg_X(g) = 2` (the degree in `X`),
* `deg_Y(g) = 1` (the degree in `Y`).

The concrete carrier `g` and the three degree clauses are owned by the shared module
`ReasLib.RingTheory.MvPolynomial.BivariateExample`: `Ch7.bivariateExamplePoly` is `g` in `ℤ[X, Y]`,
and `bivariateExamplePoly_totalDegree`, `bivariateExamplePoly_degreeOf_zero`, and
`bivariateExamplePoly_degreeOf_one` record the three values against the canonical mathlib owners
`MvPolynomial.totalDegree` (`Deg`) and `MvPolynomial.degreeOf` (`deg_{Xᵢ}`), with the
indeterminates `X = X 0` and `Y = X 1` under `σ = Fin 2`.
-/

/- Proposition 7.4.2. For the worked bivariate polynomial
`g = (5X ^ 2 - 3X + 4)Y + (2X ^ 2 + 1)` in `ℤ[X, Y]`, with `X = X 0` and `Y = X 1`, the total
degree is `Deg(g) = 3`, the degree in `X` is `deg_X(g) = 2`, and the degree in `Y` is
`deg_Y(g) = 1`. -/
#check (Ch7.bivariateExamplePoly_totalDegree : Ch7.bivariateExamplePoly.totalDegree = 3)
#check (Ch7.bivariateExamplePoly_degreeOf_zero : Ch7.bivariateExamplePoly.degreeOf 0 = 2)
#check (Ch7.bivariateExamplePoly_degreeOf_one : Ch7.bivariateExamplePoly.degreeOf 1 = 1)
