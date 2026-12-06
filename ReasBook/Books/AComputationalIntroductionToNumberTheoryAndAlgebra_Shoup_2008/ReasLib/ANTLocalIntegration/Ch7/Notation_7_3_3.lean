/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Notation 7.3.3: the symbol `X` is arbitrary

The indeterminate of `R[X]` carries no distinguished name: another symbol such as `Y` may be
used as an alternative for the same indeterminate. The mathematics behind this convention is
mathlib's classification of `R`-algebra homomorphisms out of `R[X]` by the image of the named
indeterminate: `Polynomial.aeval X` is the identity on polynomials
(`Polynomial.aeval_X_left_apply`), so evaluating a polynomial in any alternative symbol is the
same formal expression with the letter replaced.

The source statement is recorded by `Ch7.aeval_eq_of_aeval_X` (an algebra homomorphism
`R[X] →ₐ[R] R[X]` is determined by the image of the named indeterminate) together with the
`#check` block below for `Polynomial.X`, `Polynomial.aeval`, `Polynomial.aeval_X`,
`Polynomial.algHom_ext`, and the multivariate analogue `MvPolynomial.renameEquiv`.
-/

public section

universe u

namespace Ch7

variable {R : Type u} [CommSemiring R]

/-- Notation 7.3.3: the choice of the symbol `X` is arbitrary; `Y` may be used as an alternative
name for the same indeterminate. Formally, an `R`-algebra homomorphism `R[X] →ₐ[R] R[X]` is
determined by the image of the named indeterminate, so a polynomial identification is fixed by
where it sends the letter of its generator. -/
theorem aeval_eq_of_aeval_X {f g : Polynomial R →ₐ[R] Polynomial R}
    (hX : f Polynomial.X = g Polynomial.X) : f = g :=
  sorry

-- Reused mathlib anchors: the indeterminate naming convention, its evaluation maps, and the
-- multivariate rename.
#check @Polynomial.X
#check @Polynomial.aeval
#check @Polynomial.aeval_X
#check @Polynomial.algHom_ext
#check @MvPolynomial.renameEquiv

end Ch7
