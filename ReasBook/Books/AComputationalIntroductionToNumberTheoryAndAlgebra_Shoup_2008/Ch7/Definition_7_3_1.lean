/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# Definition 7.3.1: the ring `R[X]` of polynomials

If `R` is a ring, then we can form the ring of polynomials `R[X]`, consisting of all polynomials
`g = a₀ + a₁ X + ⋯ + a_k X^k` in the indeterminate, or "formal" variable, `X`, with coefficients
`a_i` in `R`, and with addition and multiplication defined in the usual way.

The canonical mathlib owner is `Polynomial R`: its underlying data is the finitely supported
coefficient sequence (`Polynomial.ofFinsupp` / `Polynomial.toFinsupp`, between `Polynomial R` and
`AddMonoidAlgebra R ℕ`), constants
are `Polynomial.C a`, the indeterminate is `Polynomial.X`, and the ring structure is
`Polynomial.ring`, whose named commutative form `Polynomial.commRing` is available over a
commutative ring `R` (Chapter 7's ring convention, `[CommRing R]`). The defining normal form
`g = ∑ i ∈ p.support, C (p.coeff i) * X ^ i` is mathlib's
`Polynomial.as_sum_support_C_mul_X_pow`, with explicit finite-range form
`Polynomial.as_sum_range_C_mul_X_pow`. The block below records the direct reuse; no new owner,
alias, or local instance is introduced.
-/

public section

universe u

-- Definition 7.3.1: the coefficient normal form `g = a₀ + a₁ X + ⋯ + a_k X^k`.
#check @Polynomial.as_sum_support_C_mul_X_pow
#check @Polynomial.as_sum_range_C_mul_X_pow
-- Definition 7.3.1: "addition and multiplication defined in the usual way" (commutative ring, unity).
#check @Polynomial.commRing

#check @Polynomial
#check @Polynomial.C
#check @Polynomial.X
#check @Polynomial.ring
#check @Polynomial.coeff
#check @Polynomial.ofFinsupp
#check @Polynomial.toFinsupp
