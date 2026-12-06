/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Prime.Defs

/-!
# Sophie Germain primes

A Sophie Germain prime is a prime `p` for which `2 * p + 1` is also prime. The predicate
`Nat.SophieGermainPrime` records exactly the two primality conditions on `p` and on the associated
safe prime `2 * p + 1`, and is accompanied here by its unfolding characterization, its two
projections, a constructor, and the standard small examples `2` and `3` together with the boundary
non-example `7`.
-/

@[expose] public section

namespace Nat

/-- A Sophie Germain prime is a prime `p` such that `2 * p + 1` is also prime. The safe prime
`2 * p + 1` is prime whenever `p` is. -/
def SophieGermainPrime (p : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime (2 * p + 1)

/-- Unfolding characterization of `Nat.SophieGermainPrime`: `p` is a Sophie Germain prime exactly
when both `p` and `2 * p + 1` are prime. -/
theorem SophieGermainPrime_def (p : ℕ) :
    SophieGermainPrime p ↔ Nat.Prime p ∧ Nat.Prime (2 * p + 1) :=
  sorry

/-- A Sophie Germain prime is prime. -/
theorem SophieGermainPrime.prime {p : ℕ} (h : SophieGermainPrime p) : Nat.Prime p :=
  sorry

/-- The safe prime `2 * p + 1` associated with a Sophie Germain prime `p` is prime. -/
theorem SophieGermainPrime.safe_prime {p : ℕ} (h : SophieGermainPrime p) : Nat.Prime (2 * p + 1) :=
  sorry

/-- Constructor for `Nat.SophieGermainPrime` from primality of `p` and of `2 * p + 1`. -/
theorem SophieGermainPrime.mk {p : ℕ} (hp : Nat.Prime p) (hs : Nat.Prime (2 * p + 1)) :
    SophieGermainPrime p :=
  sorry

/-- Example: `2` is a Sophie Germain prime, since `2` and `2 * 2 + 1 = 5` are both prime. -/
theorem sophieGermainPrime_two : SophieGermainPrime 2 :=
  sorry

/-- Example: `3` is a Sophie Germain prime, since `3` and `2 * 3 + 1 = 7` are both prime. -/
theorem sophieGermainPrime_three : SophieGermainPrime 3 :=
  sorry

/-- Boundary non-example: `7` is prime but is not a Sophie Germain prime, since `2 * 7 + 1 = 15` is
not prime. -/
theorem not_sophieGermainPrime_seven : ¬ SophieGermainPrime 7 :=
  sorry

end Nat
