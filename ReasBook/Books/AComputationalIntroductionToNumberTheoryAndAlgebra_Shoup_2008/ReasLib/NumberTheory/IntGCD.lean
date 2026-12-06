/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Int.Basic

/-!
# Invariance of the greatest common divisor under congruence

If two integers are congruent modulo a positive modulus `n`, then their greatest common divisors
with `n` coincide.
-/

@[expose] public section

namespace Int

/-- If `a` is congruent to `b` modulo a positive `n`, then `a` and `b` have the same greatest
common divisor with `n`. -/
theorem gcd_eq_gcd_of_modEq (a b n : ℤ) (hn : 0 < n) (h : a ≡ b [ZMOD n]) :
    a.gcd n = b.gcd n :=
  sorry

/-- Two integers are relatively prime if and only if no prime integer divides both of them. -/
theorem isCoprime_iff_no_prime_dvd_both {m n : ℤ} :
    IsCoprime m n ↔ ∀ p : ℤ, Prime p → ¬(p ∣ m ∧ p ∣ n) :=
  sorry

/-- Two integers fail to be relatively prime if and only if some prime integer divides both of
them. -/
theorem not_isCoprime_iff_exists_prime_dvd_both {m n : ℤ} :
    ¬IsCoprime m n ↔ ∃ p : ℤ, Prime p ∧ p ∣ m ∧ p ∣ n :=
  sorry

/-- If no prime integer divides both `m` and `n`, then `m` and `n` are relatively prime. -/
theorem isCoprime_of_no_prime_dvd_both {m n : ℤ}
    (h : ∀ p : ℤ, Prime p → ¬(p ∣ m ∧ p ∣ n)) : IsCoprime m n :=
  sorry

/-- If two integers are relatively prime, then no prime integer divides both of them. -/
theorem isCoprime_implies_no_prime_dvd_both {m n : ℤ} (h : IsCoprime m n) :
    ∀ p : ℤ, Prime p → ¬(p ∣ m ∧ p ∣ n) :=
  sorry

end Int
