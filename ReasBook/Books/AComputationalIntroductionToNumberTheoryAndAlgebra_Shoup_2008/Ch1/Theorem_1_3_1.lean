/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Theorem 1.3.1: there are infinitely many primes

Section 1.3 of the source, "Some consequences of unique factorization", states as Theorem 1.11:
"There are infinitely many primes." The statement is a bare infinitude claim about the set of
primes and coincides with mathlib's `Nat.infinite_setOf_prime`.

Section 1.3 of the source forms part of the uniqueness-of-factorization development, whose
consequence recorded here is that the set of prime natural numbers is infinite: the canonical
mathlib owner of that fact is `Nat.infinite_setOf_prime`. The labeled check below pins the exact
type of that owner, and the companion checks record the equivalent formulations (the "arbitrarily
large primes" form, the unbounded form, and the bundled carrier `Nat.Primes`).
-/

/- Theorem 1.3.1: Theorem 1.11. There are infinitely many primes. -/
#check (Nat.infinite_setOf_prime : Set.Infinite {p : ℕ | Nat.Prime p})

-- Equivalent formulations of the infinitude of the primes.
#check (Nat.exists_infinite_primes : ∀ n : ℕ, ∃ p, n ≤ p ∧ Nat.Prime p)
#check (Nat.not_bddAbove_setOf_prime : ¬ BddAbove {p : ℕ | Nat.Prime p})
#check @Nat.Primes.infinite
