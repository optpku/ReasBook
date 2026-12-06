/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Notation_7_4_2

/-!
# Definition 7.4.3: bivariate polynomials

Shoup, §7.2.4 "Multi-variate polynomials": an element of `R[X, Y]` is called a bivariate
polynomial.

This item only names the elements of the two-variable polynomial ring; it introduces no new
structure, operation, or theorem. The carrier `R[X, Y]` is already owned by
`MvPolynomial (Fin 2) R` (with `X = X 0` and `Y = X 1`, as fixed by `Ch7.Notation_7_4_2`), its ring
structure comes from instance search for `MvPolynomial.instCommRingMvPolynomial`, and the source's
presentation `R[X][Y]` is bracketed with it by the existing `Ch7.iteratedPolynomialEquiv`. A new
alias, predicate, or instance spelling this would be a redundant duplicate, so the labeled entry
below is a pure canonical-reuse `#check` block.
-/

/- Definition 7.4.3 main labeled entry. The carrier `R[X, Y]`, i.e.
`MvPolynomial (Fin 2) R`, whose elements are the bivariate polynomials, together with its
noncomputable `CommRing` structure and the `R[X][Y] ≃ₐ[R] R[X, Y]` bracketing expressing the
source notation `R[X, Y]` in place of `R[X][Y]`: -/
universe u

section

variable (R : Type u) [CommRing R]

/- Definition 7.4.3: an element of `R[X, Y]` is called a bivariate polynomial. The carrier is the
two-variable polynomial ring `MvPolynomial (Fin 2) R` over a ring `R`, with `X = X 0` and
`Y = X 1`, and its commutative ring structure comes from instance search; the source's
`R[X][Y]` presentation is bracketed with it by `Ch7.iteratedPolynomialEquiv`, which transports
`X`, `Y`, and constants. Every element is a finite sum `Σᵢⱼ aᵢⱼ Xⁱ Yʲ` with coefficients
`aᵢⱼ : R`, of which the checks below record the carrier with its ring structure, the monomial
form, the `R[X][Y] ≃ₐ[R] R[X, Y]` bracketing, and its action on `X`, `Y`, and constants. -/
#check (inferInstance : CommRing (MvPolynomial (Fin 2) R))

#check ((fun (a : ℕ → ℕ → R) =>
    (Finset.range 2).sum fun i => (Finset.range 2).sum fun j =>
      MvPolynomial.C (a i j) * MvPolynomial.X (0 : Fin 2) ^ i * MvPolynomial.X (1 : Fin 2) ^ j) :
  (ℕ → ℕ → R) → MvPolynomial (Fin 2) R)

#check (Ch7.iteratedPolynomialEquiv R :
  Ch7.iteratedPolynomial R ≃ₐ[R] MvPolynomial (Fin 2) R)

#check (Ch7.iteratedPolynomialEquiv_X (R := R))
#check (Ch7.iteratedPolynomialEquiv_Y (R := R))
#check (Ch7.iteratedPolynomialEquiv_C (R := R))

end
