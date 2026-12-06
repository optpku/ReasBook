/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Notation 7.4.2: polynomials in two indeterminates

Shoup, §7.2.4 "Multi-variate polynomials": for a ring `R` and a further indeterminate `Y`, one
writes `R[X, Y]` instead of `R[X][Y]`, the ring of polynomials in `Y` whose coefficients are
polynomials in `X` over `R`.

In Lean, `R[X][Y]` is the iterated ring of polynomials in `Y` whose coefficients are polynomials in
`X`, i.e. `Polynomial (MvPolynomial (Fin 1) R)`, and the two-variable model with `X` first is
`MvPolynomial (Fin 2) R`, where the variable indexed by `0` is `X` and the one indexed by `1` is
`Y`. The bracketing `R[X][Y] = R[X, Y]` is the mathlib iteration equivalence
`MvPolynomial.finSuccEquiv` (equivalently `MvPolynomial.sumAlgEquiv`). The labeled entry
`iteratedPolynomialEquiv` records the source notation as the resulting `R`-algebra equivalence from
the iterated ring to the two-variable model, and the module-level notations `R[X][Y]` and `R[X,Y]`
expose the source's two ways of writing this ring.
-/

namespace Ch7

public section

noncomputable section

/-- The iterated polynomial ring `R[X][Y]` of polynomials in `Y` whose coefficients are
polynomials in `X` over `R`. This is the source's carrier before the abbreviation `R[X, Y]` is
introduced. -/
abbrev iteratedPolynomial (R : Type u) [CommSemiring R] := Polynomial (MvPolynomial (Fin 1) R)

/-- The source notation `R[X]`-then-`[Y]` for the iterated ring of polynomials in `Y` whose
coefficients are polynomials in `X`. -/
notation3:max R "[X][Y]" => Polynomial (MvPolynomial (Fin 1) R)

/-- The source notation `R[X,Y]` for the two-variable polynomial ring, with `X` the variable
`X 0` and `Y` the variable `X 1`. -/
notation3:max R "[X,Y]" => MvPolynomial (Fin 2) R

/-- Notation 7.4.2 (1): one may write `R[X, Y]` instead of `R[X][Y]`. The iterated ring
`R[X][Y]` of polynomials in `Y` whose coefficients are polynomials in `X` is `R`-algebra
equivalent to `MvPolynomial (Fin 2) R`, where the first variable corresponds to `X` and the second
to `Y`. -/
noncomputable def iteratedPolynomialEquiv (R : Type u) [CommSemiring R] :
    iteratedPolynomial R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  (MvPolynomial.finSuccEquiv R 1).symm.trans
    (MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1))

/-- Notation 7.4.2 (2): the bracketing equivalence sends the inner indeterminate `X` of `R[X]` to
the first variable of `MvPolynomial (Fin 2) R`. -/
theorem iteratedPolynomialEquiv_X (R : Type u) [CommSemiring R] :
    iteratedPolynomialEquiv R (Polynomial.C (MvPolynomial.X (0 : Fin 1)) : iteratedPolynomial R)
      = MvPolynomial.X (0 : Fin 2) := sorry

/-- Notation 7.4.2 (3): the bracketing equivalence sends the outer indeterminate `Y` to the second
variable of `MvPolynomial (Fin 2) R`. -/
theorem iteratedPolynomialEquiv_Y (R : Type u) [CommSemiring R] :
    iteratedPolynomialEquiv R (Polynomial.X : iteratedPolynomial R) =
      MvPolynomial.X (1 : Fin 2) := sorry

/-- Notation 7.4.2 (4): the bracketing equivalence fixes constants, sending the `Y`-constant
polynomial with value `r : R` to the constant `r` of `MvPolynomial (Fin 2) R`. -/
theorem iteratedPolynomialEquiv_C (R : Type u) [CommSemiring R] (r : R) :
    iteratedPolynomialEquiv R (Polynomial.C (MvPolynomial.C r) : iteratedPolynomial R) =
      MvPolynomial.C r := sorry

/-- Companion normal form for `iteratedPolynomialEquiv` exposing its definition through
`MvPolynomial.finSuccEquiv`. -/
theorem iteratedPolynomialEquiv_apply (R : Type u) [CommSemiring R]
    (p : iteratedPolynomial R) :
    iteratedPolynomialEquiv R p =
      MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)
        ((MvPolynomial.finSuccEquiv R 1).symm p) := sorry

end

end

end Ch7
