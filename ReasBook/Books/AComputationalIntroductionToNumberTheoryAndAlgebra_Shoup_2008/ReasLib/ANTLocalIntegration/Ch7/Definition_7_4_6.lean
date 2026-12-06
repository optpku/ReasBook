/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Definition 7.4.6: monomials and their total degree in the multi-variate polynomial ring

Shoup, §7.2.4 "Multi-variate polynomials" (source line ~11117): "A monomial is a term of the form
`X₁^{e₁}···Xₙ^{eₙ}`, and the total degree of such a monomial is `e₁ + ··· + eₙ`."

The ring `R[X₁, …, Xₙ]` is mathlib's canonical `MvPolynomial σ R` (variables `σ = {X₁, …, Xₙ}`, here
an arbitrary index type `σ` with finitely supported exponent vectors). Following the decision
ladder, this definition merely *identifies* canonical owners:

* the monomial `X₁^{e₁}···Xₙ^{eₙ}` is `MvPolynomial.monomial s a` (with `monomial s` the `R`-linear map in the coefficient `a`), where
  the exponent vector `s : σ →₀ ℕ` records the exponents `eᵢ = s Xᵢ` and `a : R` is the coefficient;
  the product
  spelling `X₁^{e₁}···Xₙ^{eₙ}` is `MvPolynomial.prod_X_pow_eq_monomial`;
* the total degree `e₁ + ··· + eₙ` is the exponent-vector sum `s.sum fun _ e ↦ e`, computed and
  owned by mathlib's `MvPolynomial.totalDegree_monomial`.

Nothing new is declared here; the canonical mathlib API is checked directly below.
-/

public section

/- Definition 7.4.6. "A monomial is a term of the form `X₁^{e₁}···Xₙ^{eₙ}`, and the total degree
of such a monomial is `e₁ + ··· + eₙ`" (Shoup, §7.2.4). The monomial with exponent vector
`s : σ →₀ ℕ` (`s Xᵢ = eᵢ`) and coefficient `a : R` is `MvPolynomial.monomial s a`; its product
spelling `X₁^{e₁}···Xₙ^{eₙ}` is `MvPolynomial.prod_X_pow_eq_monomial`, and its total degree
`e₁ + ··· + eₙ = s.sum fun _ e ↦ e` (for non-zero coefficient) is
`MvPolynomial.totalDegree_monomial` on `MvPolynomial.totalDegree`. -/
variable (R : Type*) [CommSemiring R] (σ : Type*)

#check ((MvPolynomial.monomial :
  (σ →₀ ℕ) → R →ₗ[R] MvPolynomial σ R) : (σ →₀ ℕ) → R →ₗ[R] MvPolynomial σ R)
#check (∀ (s : σ →₀ ℕ) (a : R), MvPolynomial.monomial s a =
  MvPolynomial.C a * (s.prod fun n e => MvPolynomial.X n ^ e : MvPolynomial σ R))
#check (∀ (s : σ →₀ ℕ),
  (∏ x ∈ s.support, MvPolynomial.X x ^ s x : MvPolynomial σ R) = MvPolynomial.monomial s 1)
#check (MvPolynomial.totalDegree : MvPolynomial σ R → ℕ)
#check (MvPolynomial.totalDegree_monomial : ∀ (s : σ →₀ ℕ) {c : R}, c ≠ 0 →
  (MvPolynomial.monomial s c).totalDegree = s.sum fun _ e => e)

theorem Ch7.monomial_one_eq_product (s : σ →₀ ℕ) :
    (MvPolynomial.monomial s (1 : R)) =
      ∏ x ∈ s.support, MvPolynomial.X x ^ s x := by
  sorry

end
