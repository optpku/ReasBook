/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Remark 7.4.3

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 201.


The canonical owner of this notion is mathlib's bundled multivariate polynomial ring
`MvPolynomial σ R`: polynomials in a family of indeterminates indexed by `σ`, with coefficients
in a commutative semiring `R`. The one-variable case is the specialization to a singleton index
type, and the variable set `σ` is arbitrary, so this covers "several" variables in the sense of
any family (in particular any finite `Fin n`) as well as the recursive presentation
`R[X₁, …, Xₙ] = R[X₁, …, Xₙ₋₁][Xₙ]` via `MvPolynomial.finSuccEquiv`. No new carrier or
reusable declaration is introduced.
-/

/- Remark 7.4.3: the multivariate polynomial ring `MvPolynomial σ R` is the generalization of
the univariate ring `Polynomial R` to polynomials in a family of variables indexed by `σ`, with
coefficients in a commutative semiring `R`. -/
universe u v

#check (MvPolynomial : Type u → (R : Type v) → [CommSemiring R] → Type (max u v))

/- Remark 7.4.3: iterating the univariate construction recovers the multivariate polynomial
ring, since `MvPolynomial (Fin (n + 1)) R` is isomorphic as an `R`-algebra to the univariate
polynomial ring `Polynomial (MvPolynomial (Fin n) R)` in a new variable over the coefficients
`MvPolynomial (Fin n) R`. -/
#check (MvPolynomial.finSuccEquiv : (R : Type v) → [CommSemiring R] → (n : ℕ) →
  MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R))
