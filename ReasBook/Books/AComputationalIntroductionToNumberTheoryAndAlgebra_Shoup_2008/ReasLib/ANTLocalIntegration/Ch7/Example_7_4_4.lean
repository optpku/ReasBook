/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Notation_7_4_3_DegreeInVariable

/-!
# Example 7.4.4: three presentations of a bivariate polynomial

Shoup, §7.2.4 "Multi-variate polynomials" (printed as Example 7.32): in the ring `ℤ[X, Y]`,

`g = (5X² − 3X + 4)Y + (2X² + 1) = 5X²Y + 2X² − 3XY + 4Y + 1`
`  = (5Y + 2)X² + (−3Y)X + (4Y + 1)`,

with `Deg(g) = 3`, `deg_X(g) = 2` and `deg_Y(g) = 1`.

The canonical owner is `MvPolynomial σ ℤ`. Here `σ = Fin 2`, with the source's `X = X 0` and
`Y = X 1`. Total degree is `MvPolynomial.totalDegree`, and per-indeterminate degrees are spelled
`Ch7.degX`/`Ch7.degY` (i.e. `MvPolynomial.degreeOf`).

The three forms are:

* (7.4): the `R[X][Y]` presentation, read through the canonical algebra equivalence
  `MvPolynomial.optionEquivLeft ℤ (Fin 1) : MvPolynomial (Option (Fin 1)) ℤ ≃ₐ[ℤ]
  Polynomial (MvPolynomial (Fin 1) ℤ)`, with `X = X (some 0)` and `Y = X none`.
  The `(1)` companion states that `g` is the `Y`-linear polynomial
  `(5X² − 3X + 4)Y + (2X² + 1)` over `ℤ[X]` under this reading.
* (7.5): the expanded monomial normal form `5X²Y + 2X² − 3XY + 4Y + 1`.
* (7.6): the coefficient display `g = (5Y + 2)X² + (−3Y)X + (4Y + 1)`.

This is the statement stage: all theorem bodies are `:= sorry`.
-/

public section

namespace Ch7

/-- Example 7.4.4 (source prints this as Example 7.32). The bivariate polynomial over `ℤ`
`g = (5X² − 3X + 4)Y + (2X² + 1)`, given by its explicit monomial normal form
`5X²Y + 2X² − 3XY + 4Y + 1` in `MvPolynomial (Fin 2) ℤ`, where `X = X 0` and `Y = X 1`. -/
noncomputable def example_7_4_4_g : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 5 +
    MvPolynomial.monomial (Finsupp.single 0 2) 2 +
    MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (-3) +
    MvPolynomial.monomial (Finsupp.single 1 1) 4 +
    MvPolynomial.monomial 0 1

/-- Example 7.4.4 (1). The `R[X][Y]` reading of `g`: its image under the canonical equivalence
`MvPolynomial.optionEquivLeft ℤ (Fin 1) : MvPolynomial (Option (Fin 1)) ℤ ≃ₐ[ℤ]
Polynomial (MvPolynomial (Fin 1) ℤ)` is the `Y`-linear polynomial
`(5X² − 3X + 4)Y + (2X² + 1)`, whose coefficient in `Y = X none` is the polynomial
`5X² − 3X + 4` in `X = X (some 0)`. The index change `example_7_4_4Index : Fin 2 → Option (Fin 1)`
sends the
source's `X` index `0` to `some 0` and its `Y` index `1` to `none`. -/
def example_7_4_4Index : Fin 2 → Option (Fin 1) :=
  fun i ↦ if i = 0 then Option.some 0 else none

theorem example_7_4_4_g_polynomial :
    MvPolynomial.optionEquivLeft ℤ (Fin 1)
        (MvPolynomial.rename example_7_4_4Index example_7_4_4_g) =
      Polynomial.C
          (MvPolynomial.C (5 : ℤ) * MvPolynomial.X (0 : Fin 1) ^ 2 -
              MvPolynomial.C 3 * MvPolynomial.X (0 : Fin 1) + MvPolynomial.C 4) *
        Polynomial.X +
      Polynomial.C (MvPolynomial.C 2 * MvPolynomial.X (0 : Fin 1) ^ 2 + MvPolynomial.C 1) :=
  sorry

/-- Example 7.4.4 (2). The first expanded form `g = 5X²Y + 2X² − 3XY + 4Y + 1`. -/
theorem example_7_4_4_expanded :
    example_7_4_4_g =
      5 * MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X (1 : Fin 2) +
        2 * MvPolynomial.X (0 : Fin 2) ^ 2 -
        3 * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
        4 * MvPolynomial.X (1 : Fin 2) + 1 :=
  sorry

/-- Example 7.4.4 (3). The `(7.6)`-style coefficient display
`g = (5Y + 2)X² + (−3Y)X + (4Y + 1)`. -/
theorem example_7_4_4_coeffX :
    example_7_4_4_g =
      (5 * MvPolynomial.X (1 : Fin 2) + 2) * MvPolynomial.X (0 : Fin 2) ^ 2 +
        (-3 * MvPolynomial.X (1 : Fin 2)) * MvPolynomial.X (0 : Fin 2) +
        (4 * MvPolynomial.X (1 : Fin 2) + 1) :=
  sorry

/-- Example 7.4.4 (4). The total degree is `3`: `Deg(g) = 3`. -/
theorem example_7_4_4_totalDegree :
    example_7_4_4_g.totalDegree = 3 :=
  sorry

/-- Example 7.4.4 (5). The degree in `X = X 0` is `2`: `deg_X(g) = 2`. -/
theorem example_7_4_4_degX :
    degX (0 : Fin 2) example_7_4_4_g = 2 :=
  sorry

/-- Example 7.4.4 (6). The degree in `Y = X 1` is `1`: `deg_Y(g) = 1`. -/
theorem example_7_4_4_degY :
    degY (1 : Fin 2) example_7_4_4_g = 1 :=
  sorry

end Ch7

end
