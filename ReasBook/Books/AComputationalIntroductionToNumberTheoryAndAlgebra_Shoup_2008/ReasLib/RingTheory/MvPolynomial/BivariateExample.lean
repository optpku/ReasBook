/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# The worked bivariate polynomial of `ℤ[X, Y]` and its degree invariants

In the bivariate polynomial ring `ℤ[X, Y]`, with the indeterminates read as `X = X 0` and
`Y = X 1`, the polynomial

`g = (5 * X 0 ^ 2 - 3 * X 0 + 4) * X 1 + (2 * X 0 ^ 2 + 1)`

is the concrete worked example of the multi-variable polynomial passage: its coefficients
`5, 3, 4, 2, 1` make it a polynomial of degree `2` in `X` whose `Y`-degree is `1`, so that the
total degree of the three-term product `(5 * X 0 ^ 2 - 3 * X 0 + 4) * X 1` exceeds the degree of
the remaining constant-in-`Y` part `2 * X 0 ^ 2 + 1`.

The three degree invariants of `g` are recorded here against the canonical mathlib owners
`MvPolynomial.totalDegree` (the total degree `Deg`) and `MvPolynomial.degreeOf` (the degree
`deg_{Xᵢ}` in a single indeterminate).

Reading `ℤ[X, Y]` as the polynomial ring `ℤ[Y][X]` by the canonical re-bracketing
`MvPolynomial.finSuccEquiv ℤ 1`, the indeterminate `Y = X 1` becomes the constant
`Polynomial.C (MvPolynomial.X 0)` of `ℤ[Y]` and `X = X 0` becomes `Polynomial.X`, so `g` is
equivalently the coefficient-in-`Y` polynomial

`(5 * Y + 2) * X ^ 2 + (-3 * Y) * X + (4 * Y + 1)`.
-/

public section

namespace Ch7

open MvPolynomial

/-- The bivariate polynomial
`g = (5 * X 0 ^ 2 - 3 * X 0 + 4) * X 1 + (2 * X 0 ^ 2 + 1)` over `ℤ[X, Y]`, with the
indeterminates `X = X 0` and `Y = X 1`. -/
noncomputable def bivariateExamplePoly : MvPolynomial (Fin 2) ℤ :=
  (5 * X 0 ^ 2 - 3 * X 0 + 4) * X 1 + (2 * X 0 ^ 2 + 1)

/-- The total degree `Deg` of the worked bivariate polynomial
`g = (5 * X 0 ^ 2 - 3 * X 0 + 4) * X 1 + (2 * X 0 ^ 2 + 1)` is `3`. -/
theorem bivariateExamplePoly_totalDegree : bivariateExamplePoly.totalDegree = 3 :=
  sorry

/-- The degree `deg_{X 0}` of the worked bivariate polynomial
`g = (5 * X 0 ^ 2 - 3 * X 0 + 4) * X 1 + (2 * X 0 ^ 2 + 1)` in the indeterminate `X = X 0` is
`2`. -/
theorem bivariateExamplePoly_degreeOf_zero : bivariateExamplePoly.degreeOf 0 = 2 :=
  sorry

/-- The degree `deg_{X 1}` of the worked bivariate polynomial
`g = (5 * X 0 ^ 2 - 3 * X 0 + 4) * X 1 + (2 * X 0 ^ 2 + 1)` in the indeterminate `Y = X 1` is
`1`. -/
theorem bivariateExamplePoly_degreeOf_one : bivariateExamplePoly.degreeOf 1 = 1 :=
  sorry

/-- The coefficient-in-`Y` presentation of
`g = (5 * X 0 ^ 2 - 3 * X 0 + 4) * X 1 + (2 * X 0 ^ 2 + 1)` as a polynomial in `X` over
`ℤ[Y]`, namely `MvPolynomial.finSuccEquiv ℤ 1 g`, with `X = Polynomial.X` and
`Y = Polynomial.C (MvPolynomial.X 0)`. -/
noncomputable def bivariateExamplePolyFinSuccEquiv : Polynomial (MvPolynomial (Fin 1) ℤ) :=
  MvPolynomial.finSuccEquiv ℤ 1 bivariateExamplePoly

/-- Re-bracketed in `X` over `ℤ[Y]`, the polynomial
`g = (5 * X 0 ^ 2 - 3 * X 0 + 4) * X 1 + (2 * X 0 ^ 2 + 1)` has the coefficients
`5 * Y + 2`, `-3 * Y`, and `4 * Y + 1` in degrees `2`, `1`, and `0` respectively, where
`X = Polynomial.X` and `Y = Polynomial.C (MvPolynomial.X 0)`. -/
theorem bivariateExamplePolyFinSuccEquiv_eq :
    MvPolynomial.finSuccEquiv ℤ 1 bivariateExamplePoly =
      (5 * Polynomial.C (MvPolynomial.X 0) + 2) * Polynomial.X ^ 2
        + Polynomial.C (-3 * MvPolynomial.X 0) * Polynomial.X
        + (4 * Polynomial.C (MvPolynomial.X 0) + 1) :=
  sorry

end Ch7

end
