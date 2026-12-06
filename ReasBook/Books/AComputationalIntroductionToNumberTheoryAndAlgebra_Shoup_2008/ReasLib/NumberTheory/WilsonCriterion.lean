/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Wilson

/-!
# The factorial congruence criterion for primality

For an integer `n > 1`, `n` is prime if and only if `(n - 1)! ≡ -1 (mod n)`.
The forward direction is Wilson's congruence for a prime, and the converse
shows that any larger composite `n` has a factor among `1, …, n - 1`, so the
factorial vanishes modulo `n` and cannot be `-1`.

Both directions are recorded separately, together with the combined
biconditional. Congruences are expressed as equalities in the residue ring
`ZMod n`, and the integer range `n > 1` is the hypothesis `1 < n`.
-/

public section

namespace Nat

/-- Wilson's congruence for a prime: if `n > 1` is prime, then
`(n - 1)! ≡ -1 (mod n)`, i.e. `((n - 1).factorial : ZMod n) = -1`. -/
theorem factorial_equiv_neg_one_of_prime {n : ℕ} (hn : 1 < n) (hp : Nat.Prime n) :
    ((n - 1).factorial : ZMod n) = -1 :=
  sorry

/-- Sufficiency in the factorial primality criterion: if `n > 1` and
`(n - 1)! ≡ -1 (mod n)`, then `n` is prime. -/
theorem prime_of_factorial_equiv_neg_one {n : ℕ} (hn : 1 < n)
    (h : ((n - 1).factorial : ZMod n) = -1) : Nat.Prime n :=
  sorry

/-- The factorial congruence criterion: for `n > 1`, `n` is prime if and only if
`(n - 1)! ≡ -1 (mod n)`, i.e. `((n - 1).factorial : ZMod n) = -1`. -/
theorem prime_iff_factorial_equiv_neg_one {n : ℕ} (hn : 1 < n) :
    Nat.Prime n ↔ ((n - 1).factorial : ZMod n) = -1 :=
  sorry

end Nat

end
