/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Prime.Defs

/-!
# Definition 1.1.2

If `n > 1` and no positive integers besides `1` and `n` divide `n`, then we say that `n` is prime.

This is the canonical mathlib predicate `Nat.Prime` on `ℕ`, the source's positive integers. The
source characterization is stated exactly by `Nat.prime_def`:
`Prime p ↔ 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p`.
The positivity condition `n > 1` is automatic for `Nat.Prime p` (`Nat.Prime.two_le`), and the
"no other divisor" wording is recorded by `Nat.dvd_prime` and `Nat.prime_def_lt`. No separate owner
or alias is introduced.
-/

/-
Definition 1.1.2 (canonical reuse): the prime predicate on `ℕ` and its divisor characterization.
-/
#check (fun n : ℕ ↦ (Nat.prime_def (p := n) : Nat.Prime n ↔ 2 ≤ n ∧ ∀ m, m ∣ n → m = 1 ∨ m = n))
#check (Nat.Prime : ℕ → Prop)
#check (Nat.decidablePrime : (p : ℕ) → Decidable (Nat.Prime p))
#check (Nat.dvd_prime : ∀ {p m : ℕ}, Nat.Prime p → (m ∣ p ↔ m = 1 ∨ m = p))
