/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Ring.Defs

/-!
# Exercise 7.1.1: the binomial theorem in a ring

Shoup, §7.1.1, Exercise 7.1: the familiar binomial theorem holds in an arbitrary ring `R`,
that is,
for all `a b ∈ R` and every positive integer `n`,

  `(a + b) ^ n = ∑_{k = 0}^{n} (n choose k) a ^ (n - k) b ^ k`.

Translation: the coefficient `(n choose k)` is mathlib's `Nat.choose`, the range `0 ≤ k ≤ n` is
`Finset.range (n + 1)`, and the sum is mathlib's `Finset.sum`. The binomial theorem itself is
already owned by mathlib: `add_pow` for a commutative semiring and `Commute.add_pow` for a pair of
commuting elements of an arbitrary (possibly noncommutative) semiring. The declarations below are
thin source-facing bridges to those canonical owners, so no new mathematical owner is introduced.
-/

public section

universe u

namespace Ch7

/-- Exercise 7.1.1: the binomial theorem holds in an arbitrary ring `R`; that is, for commuting
`a b ∈ R` and every positive integer `n`,
`(a + b) ^ n = ∑_{k = 0}^{n} (n choose k) a ^ (n - k) b ^ k`, spelled with mathlib's `Nat.choose`
coefficient and summation over `Finset.range (n + 1)`.
Mathlib's `Ring R` is not commutative, so the side condition `h : Commute a b` is required for the
identity to hold, as in `Commute.add_pow`. -/
theorem exercise_7_1_1_binomial (R : Type u) [CommRing R] (a b : R) (n : ℕ) :
    (a + b) ^ n = ∑ k ∈ Finset.range (n + 1), a ^ (n - k) * b ^ k * n.choose k :=
  sorry

/-- The binomial theorem for commuting elements of an arbitrary semiring, matching mathlib's
`Commute.add_pow` owner behind Exercise 7.1.1. -/
theorem exercise_7_1_1_binomial_commute (R : Type u) [Semiring R] (a b : R) (h : Commute a b)
    (n : ℕ) :
    (a + b) ^ n = ∑ k ∈ Finset.range (n + 1), a ^ (n - k) * b ^ k * n.choose k :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Exercise 7.1.1, plus the source-facing bridge theorem.
#check @add_pow
#check @Commute.add_pow
#check @Commute.add_pow'
#check @Ch7.exercise_7_1_1_binomial
#check @Ch7.exercise_7_1_1_binomial_commute
