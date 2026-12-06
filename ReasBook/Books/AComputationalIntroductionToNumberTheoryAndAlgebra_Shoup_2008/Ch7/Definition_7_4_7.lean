/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Coeff
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_4_4

/-!
# Definition 7.4.7: monomial expansion and total degree

Shoup, §7.2.4 "Multi-variate polynomials": every non-zero multivariate polynomial `g` over `R` can
be written uniquely (up to a re-ordering of terms) as `a₁ μ₁ + ⋯ + a_k μ_k`, where each `aᵢ` is a
non-zero element of `R` and each `μᵢ` is a monomial. The total degree `Deg(g)` is the maximum of the
total degrees of the `μᵢ`, and the zero polynomial has total degree `-∞`.

The mathematics is owned by existing API. The expansion is the support-indexed normal form
`g = ∑ s ∈ g.support, monomial s (g.coeff s)` (`MvPolynomial.as_sum`); its coefficients `g.coeff s`
are non-zero exactly on `g.support` (`MvPolynomial.mem_support_iff`). Uniqueness up to reordering is
the uniqueness of this finite support expansion, not a separate object. Mathlib's
`MvPolynomial.totalDegree` is the maximum exponent sum over `g.support`
(`MvPolynomial.totalDegree_eq`, with the bound `MvPolynomial.le_totalDegree`), and the `-∞`
convention is the existing `Ch7.totalDegreeWithZero` bridge.
-/

public section

/- Definition 7.4.7. Source-facing canonical reuse block: the monomial expansion, the non-zero
support coefficients, the maximum total degree over the expansion's monomials, and the `-∞` value
on the zero polynomial. -/
#check @MvPolynomial.as_sum
#check @MvPolynomial.support_sum_monomial_coeff
#check @MvPolynomial.monomial
#check @MvPolynomial.coeff
#check @MvPolynomial.mem_support_iff
#check @MvPolynomial.totalDegree
#check @MvPolynomial.totalDegree_eq
#check @MvPolynomial.le_totalDegree
#check @MvPolynomial.totalDegree_monomial
#check @MvPolynomial.totalDegree_zero
#check @Ch7.totalDegreeWithZero
#check @Ch7.totalDegreeWithZero_eq_coe
#check @Ch7.totalDegreeWithZero_zero

end
