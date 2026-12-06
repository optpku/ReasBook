/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Exercise 2.6.3 (source Exercise 2.25): the prime-pair totient `φ₂`

The source defines `φ₂(n)` to be the number of integers `a ∈ {0, …, n - 1}` such that
`gcd(a, n) = gcd(a + 1, n) = 1`, and proves that if `n = p₁ ^ e₁ ⋯ pᵣ ^ eᵣ` is the prime
factorization of `n`, then `φ₂(n) = n ∏ i, (1 - 2 / pᵢ)`.

This module owns the reusable primitive datum `Nat.primePairTotient`, the counting function
itself, together with its unfolding to the `Finset`-filter count over `Finset.range n` that
recovers the source's literal range `{0, …, n - 1}`. As with `Nat.totient`, the counting
function is total on `ℕ`; the product formula is stated separately under the source's
factorization hypotheses in the source-facing item.
-/

public section

namespace Nat

/-- Exercise 2.6.3 (1): the *prime-pair totient* `φ₂(n)`, the number of integers `a ∈ {0, …, n - 1}`
such that `gcd(a, n) = gcd(a + 1, n) = 1`, i.e. the number of `a < n` coprime to both `n` and
`n + 1`. -/
noncomputable def primePairTotient (n : ℕ) : ℕ :=
  Nat.card {a : ℕ | a < n ∧ n.Coprime a ∧ n.Coprime (a + 1)}

/-- Exercise 2.6.3 (2): unfolding of `Nat.primePairTotient` to the `Finset`-filter count over
`Finset.range n`, exposing the source's literal range `a ∈ {0, …, n - 1}` of integers `a` with
`gcd(a, n) = gcd(a + 1, n) = 1`. -/
theorem primePairTotient_eq_card_filter (n : ℕ) :
    n.primePairTotient =
      ((Finset.range n).filter fun a ↦ n.Coprime a ∧ n.Coprime (a + 1)).card :=
  sorry

end Nat

end
