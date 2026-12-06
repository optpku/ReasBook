/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# Theorem 2.10.5: infinitely many primes `≡ 1 (mod 4)`

The source (§2.8.4, "Square roots of `-1` modulo `p`", numbered Theorem 2.35 there) asserts that
there are infinitely many primes `p ≡ 1 (mod 4)`. The source proves it by contradiction: if
`p₁, …, p_k` were all such primes, then `N = 4·(∏ pᵢ) + 1` has a prime divisor `p` outside the list,
and `(2M)² ≡ -1 (mod p)` forces `p ≡ 1 (mod 4)`. Only the infinitude conclusion is asserted here;
the proof is out of scope for the statement stage.

The congruence is written with mathlib's `a ≡ b [MOD n]` notation (`Nat.ModEq`), matching the
sibling items `Ch2/Remark_2_10_4.lean` and `Ch2/Theorem_2_10_6.lean`. The general owner is mathlib's
`Nat.infinite_setOf_prime_modEq_one`; the labeled theorem below is the literal mod-`4`
specialization of it.
-/

public section

open Nat

open scoped Nat

/-- Theorem 2.10.5 (source Theorem 2.35): there are infinitely many primes `p ≡ 1 (mod 4)`. This is
the `k = 4` specialization of the canonical owner `Nat.infinite_setOf_prime_modEq_one`. -/
theorem infinite_setOf_prime_modEq_one_mod_four :
    Set.Infinite {p : ℕ | Nat.Prime p ∧ p ≡ 1 [MOD 4]} :=
  by
    exact Nat.infinite_setOf_prime_modEq_one (k := 4) (by decide)

/-! Canonical owner recorded for reuse (the general modulus form of the labeled theorem):

* `Nat.infinite_setOf_prime_modEq_one` — infinitely many primes `≡ 1 [MOD k]`, for `k ≠ 0`.
* `Nat.frequently_atTop_modEq_one` — the `∃ᶠ p in atTop` surface of the same fact.
* `Nat.exists_prime_gt_modEq_one` — arbitrarily large primes `≡ 1 [MOD k]`. -/

#check Nat.infinite_setOf_prime_modEq_one
#check Nat.frequently_atTop_modEq_one
#check Nat.exists_prime_gt_modEq_one
