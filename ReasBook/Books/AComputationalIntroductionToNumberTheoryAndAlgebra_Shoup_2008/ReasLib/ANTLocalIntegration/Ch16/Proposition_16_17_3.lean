/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Proposition 16.17.3: prime cyclotomic polynomials are irreducible over `ℚ`

Source (Shoup, Proposition 16.17.3, numbered Theorem 16.51 in the text): applying
Eisenstein's criterion, for every prime `q` the polynomial
`(X ^ q - 1) / (X - 1) = X ^ (q - 1) + ⋯ + 1`
is irreducible over `ℚ`.

Translation. The canonical owner is `Polynomial.cyclotomic q ℚ`; mathlib's general
`Polynomial.cyclotomic.irreducible_rat` covers all positive `n`, and the source's
displayed polynomial is recovered by `prime_eq_geom_sum` together with
`Polynomial.cyclotomic_prime_mul_X_sub_one`. No competing cyclotomic owner is introduced.
-/

open Polynomial

public section

namespace Polynomial.cyclotomic

/-- Proposition 16.17.3 (1): for every prime `q`, the `q`-th cyclotomic polynomial
`cyclotomic q ℚ = (X ^ q - 1) / (X - 1)` is irreducible over `ℚ`. This is the main
labeled entry; clause (2) records the explicit geometric-sum presentation. -/
theorem irreducible_prime_of_rat {q : ℕ} [Fact q.Prime] :
    Irreducible (cyclotomic q ℚ) := irreducible_rat (Fact.out : q.Prime).pos

/-- Proposition 16.17.3 (2): for every prime `q`, the `q`-th cyclotomic polynomial is the
finite geometric sum `∑ i ∈ Finset.range q, X ^ i = X ^ (q - 1) + ⋯ + 1` over `ℚ`. -/
theorem prime_eq_geom_sum {q : ℕ} [Fact q.Prime] :
    cyclotomic q ℚ = ∑ i ∈ Finset.range q, (X : ℚ[X]) ^ i := Polynomial.cyclotomic_prime ℚ q

end Polynomial.cyclotomic

end
