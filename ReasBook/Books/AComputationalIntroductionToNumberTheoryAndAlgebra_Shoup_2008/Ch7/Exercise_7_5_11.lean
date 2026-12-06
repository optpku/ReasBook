/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Polynomial.NonPrincipalIdeal

/-!
# Exercise 7.5.11: `(X, p)` is not a principal ideal in `ℤ[X]`

Shoup, Exercise 7.35 (carried under this item's label `Exercise 7.5.11`). Let `p` be a prime.
In the ring `ℤ[X]`, realized as mathlib's `Polynomial ℤ`, the ideal
`(X, p) = Ideal.span {Polynomial.X, (p : Polynomial ℤ)}` is not a principal ideal.

"Principal ideal" is mathlib's `Ideal.IsPrincipal` (`∃ a, I = span {a}`) on
`Ideal (Polynomial ℤ)`; the constant polynomial `(p : Polynomial ℤ)` is `Polynomial.C p`. The prime
hypothesis is kept as an explicit argument `hp : p.Prime`. The mathematical owner is
`Polynomial.not_isPrincipal_span_X_C_of_prime`.
-/

/-
Exercise 7.5.11. Let `p` be a prime. In the polynomial ring `ℤ[X]`, the ideal
`(X, p) = Ideal.span {Polynomial.X, Polynomial.C (p : ℤ)}` is not a principal ideal: it is not
`Ideal.span {a}` for any single polynomial `a`.
-/
#check (Polynomial.not_isPrincipal_span_X_C_of_prime :
  ∀ (p : ℕ) (_hp : p.Prime),
    ¬ (Ideal.span ({Polynomial.X, Polynomial.C (p : ℤ)} : Set (Polynomial ℤ))).IsPrincipal)
