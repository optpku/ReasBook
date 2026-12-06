/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Composite natural numbers

A natural number is composite when it is at least `2` and is not prime; under this convention
`1` is neither prime nor composite. Compositeness is equivalent to admitting a nontrivial
factorization `n = a * b` with both factors strictly between `1` and `n`, stated here both with
integer and with natural-number factors.

The module also records that the primes at most `17` are exactly `2, 3, 5, 7, 11, 13, 17`.
-/

public section

namespace Nat

/-- A positive integer `n` is composite when `n ≥ 2` and `n` is not prime; in particular `1` is
not composite. -/
def Composite (n : ℕ) : Prop := 2 ≤ n ∧ ¬ n.Prime

/-- A natural number is composite exactly when it is at least `2` and not prime. -/
theorem composite_iff (n : ℕ) : n.Composite ↔ 2 ≤ n ∧ ¬ n.Prime :=
  sorry

/-- A natural number `n` is composite if and only if `n = a * b` for integers `a, b` with
`1 < a < n` and `1 < b < n`. -/
theorem composite_iff_exists_int_mul (n : ℕ) :
    n.Composite ↔ ∃ a b : ℤ, 1 < a ∧ a < n ∧ 1 < b ∧ b < n ∧ (n : ℤ) = a * b :=
  sorry

/-- A natural number `n` is composite if and only if `n = a * b` for natural numbers `a, b` with
`1 < a < n` and `1 < b < n`. -/
theorem composite_iff_exists_mul (n : ℕ) :
    n.Composite ↔ ∃ a b : ℕ, 1 < a ∧ a < n ∧ 1 < b ∧ b < n ∧ a * b = n :=
  sorry

/-- `1` is not composite. -/
theorem not_composite_one : ¬ Composite 1 :=
  sorry

/-- The primes at most `17` are exactly `2, 3, 5, 7, 11, 13, 17`. -/
theorem primes_list_eq_first_primes :
    (Finset.filter Nat.Prime (Finset.Icc 2 17) : Finset ℕ) = {2, 3, 5, 7, 11, 13, 17} :=
  sorry

end Nat

end
