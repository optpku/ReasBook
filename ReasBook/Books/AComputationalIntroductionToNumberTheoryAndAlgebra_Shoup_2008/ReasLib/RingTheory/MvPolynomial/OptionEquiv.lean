/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Basic

/-!
# Polynomials in one distinguished variable

The algebra equivalence `MvPolynomial.optionEquivLeft R S₁` presents
`MvPolynomial (Option S₁) R` as a polynomial ring `Polynomial (MvPolynomial S₁ R)` in a single
distinguished variable, namely the one indexed by `none`, with coefficients in the polynomials
in the remaining variables indexed by `some`.

This file records the inverse statement: every polynomial in the larger variable set is
recovered by re-reading the expansion of its polynomial-in-the-distinguished-variable image as a
finite sum of coefficient blocks multiplied by powers of that variable.
-/

public section

universe u v

namespace MvPolynomial

/-- For a commutative semiring `R` and a variable set `S₁`, a polynomial
`g : MvPolynomial (Option S₁) R` equals the image under the inverse of the algebra equivalence
`MvPolynomial.optionEquivLeft R S₁` of the finite sum over the support of its image
`p = MvPolynomial.optionEquivLeft R S₁ g`, whose summand at the degree `j` is the polynomial
`Polynomial.C b * Polynomial.X ^ j` with the coefficient block `b = p.coeff j`; that is, `g` is
written as `Σ_{j} (Σ_{i} aᵢⱼ Xⁱ) Yʲ` with `Y` the variable `none`, `X` the variables `some ·`,
and finite sums indexed by the corresponding supports. -/
theorem eq_optionEquivLeft_symm_sum (R : Type u) (S₁ : Type v) [CommSemiring R]
    (g : MvPolynomial (Option S₁) R) :
    g = (optionEquivLeft R S₁).symm
        ((optionEquivLeft R S₁ g).sum fun j c => Polynomial.C c * Polynomial.X ^ j) :=
  sorry

end MvPolynomial

end
