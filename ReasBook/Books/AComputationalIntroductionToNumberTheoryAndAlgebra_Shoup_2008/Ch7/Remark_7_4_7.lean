/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Polynomial.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.RingTheory.MvPolynomial.BivariateExample

/-!
# Remark 7.4.7: the `(7.6)` bracketing of the worked bivariate polynomial

Shoup, §7.2.4 "Multi-variate polynomials", source Example 7.32 (PDF p.184): the bivariate
polynomial
`g = (5X ^ 2 - 3X + 4)Y + (2X ^ 2 + 1)` (form (7.4), expanded form (7.5)) is re-bracketed as a
polynomial in `X` whose coefficients are polynomials in `Y`, namely
`g = (5Y + 2)X ^ 2 + (-3Y)X + (4Y + 1)` (form (7.6)).

The concrete carrier `g` and its `(7.6)` presentation are owned by the shared module
`ReasLib.RingTheory.MvPolynomial.BivariateExample`: `Ch7.bivariateExamplePoly` is `g` in `ℤ[X, Y]`
and `bivariateExamplePolyFinSuccEquiv` is its image in `ℤ[Y][X]` under the canonical
re-bracketing `MvPolynomial.finSuccEquiv ℤ 1`. The displayed coefficient list is recorded by
`bivariateExamplePolyFinSuccEquiv_eq`, which this file checks as its labeled entry.
-/

/- Remark 7.4.7. The worked bivariate polynomial `g = (5X ^ 2 - 3X + 4)Y + (2X ^ 2 + 1)`,
re-bracketed as a polynomial in `X` over `ℤ[Y]` by `MvPolynomial.finSuccEquiv ℤ 1`, equals
`(5Y + 2)X ^ 2 + (-3Y)X + (4Y + 1)`, with `X = Polynomial.X` and
`Y = Polynomial.C (MvPolynomial.X 0)`. -/
#check (Ch7.bivariateExamplePolyFinSuccEquiv_eq :
  MvPolynomial.finSuccEquiv ℤ 1
      Ch7.bivariateExamplePoly =
    (5 * Polynomial.C (MvPolynomial.X 0) + 2) * Polynomial.X ^ 2
      + Polynomial.C (-3 * MvPolynomial.X 0) * Polynomial.X
      + (4 * Polynomial.C (MvPolynomial.X 0) + 1))
