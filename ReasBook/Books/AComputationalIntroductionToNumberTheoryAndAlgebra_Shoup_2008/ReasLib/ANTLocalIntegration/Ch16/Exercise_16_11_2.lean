/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Exercise 16.11.2

"A computational introduction to number theory and algebra", §16.7 (*Formal derivatives*):

The formal derivative satisfies the chain rule: for `g, h ∈ R[X]` we have
`D(g(h)) = D(g)(h) · D(h)`; more generally, for `g ∈ R[X₁, …, Xₙ]` and
`h₁, …, hₙ ∈ R[X]`, the substitution `f = g(h₁, …, hₙ)` satisfies
`D_X(f) = ∑ᵢ D_{Xᵢ}(g)(h₁, …, hₙ) · D_X(hᵢ)`.

Here `D` is `Polynomial.derivative`, substitution is `Polynomial.aeval` and
`MvPolynomial.aeval`, and the partial derivatives `D_{Xᵢ}` are `MvPolynomial.pderiv i`.
The multivariate statement uses an arbitrary finite index type `ι`; with `ι = Fin n`
the sum is the source's sum over `i = 1, …, n`.
-/

@[expose] public section

open Polynomial

namespace Polynomial

/-- Exercise 16.11.2 (1): the univariate chain rule for formal derivatives,
`D(g(h)) = D(g)(h) · D(h)` for `g, h ∈ R[X]`. -/
theorem derivative_comp_eq_aeval_mul {R : Type u} [CommSemiring R] (g h : R[X]) :
    derivative (aeval h g) = aeval h (derivative g) * derivative h := sorry

end Polynomial

namespace MvPolynomial

/-- Exercise 16.11.2 (2): the multivariate chain rule for formal derivatives,
`D(g(h₁, …, hₙ)) = ∑ᵢ D_{Xᵢ}(g)(h₁, …, hₙ) · D(hᵢ)`, for `g ∈ MvPolynomial ι R`
and `h : ι → R[X]`. -/
theorem aeval_pderiv_chain_rule {R : Type u} {ι : Type v} [CommSemiring R] [Fintype ι]
    (g : MvPolynomial ι R) (h : ι → R[X]) :
    derivative (aeval h g) = ∑ i, aeval h (pderiv i g) * derivative (h i) := sorry

end MvPolynomial
