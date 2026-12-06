/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Theorem 16.17.19: cyclotomic polynomials of prime index are irreducible over `ℚ`

Source (Shoup, Theorem 16.17.19, numbered Theorem 16.51 in the text): for every prime `q`,
the `q`-th cyclotomic polynomial
`Φ_q = (X^q - 1) / (X - 1) = X^(q - 1) + X^(q - 2) + ⋯ + 1`
is irreducible over `ℚ`.

Translation. The definition of `Φ_q` is mathlib's `Polynomial.cyclotomic q ℚ`, and the
source's two presentations of it are mathlib's `Polynomial.cyclotomic_prime` and
`Polynomial.cyclotomic_prime_mul_X_sub_one`. The irreducibility claim specializes the
stronger mathlib theorem `Polynomial.cyclotomic.irreducible_rat`, which holds for every
positive `n`; primality enters only to supply `0 < q`. No competing cyclotomic owner is
introduced.
-/

public section

open Polynomial

namespace Polynomial

/-- Theorem 16.17.19: for every prime `q`, the `q`-th cyclotomic polynomial
`Φ_q = X^(q - 1) + X^(q - 2) + ⋯ + 1 = (X^q - 1) / (X - 1)` is irreducible over `ℚ`. -/
theorem cyclotomic_irreducible_over_rat_of_prime (q : ℕ) [Fact q.Prime] :
    Irreducible (cyclotomic q ℚ) :=
  cyclotomic.irreducible_rat (Fact.out : q.Prime).pos

/-- Companion (geometric-sum presentation): for every prime `q`, the `q`-th cyclotomic
polynomial equals `X^(q - 1) + X^(q - 2) + ⋯ + 1` in `ℚ[X]`. -/
theorem cyclotomic_prime_geom_sum (q : ℕ) [Fact q.Prime] :
    cyclotomic q ℚ = ∑ i ∈ Finset.range q, X ^ i :=
  cyclotomic_prime ℚ q


/-- The geometric sum is the polynomial quotient displayed in Theorem 16.51. -/
theorem cyclotomic_prime_eq_quotient (q : ℕ) [Fact q.Prime] :
    cyclotomic q ℚ = (X ^ q - 1) / (X - 1) := by
      rw [← cyclotomic_prime_mul_X_sub_one ℚ q]
      exact (mul_div_cancel_right₀ (cyclotomic q ℚ) (by simpa only [map_one] using (X_sub_C_ne_zero (1 : ℚ)))).symm

end Polynomial

end
