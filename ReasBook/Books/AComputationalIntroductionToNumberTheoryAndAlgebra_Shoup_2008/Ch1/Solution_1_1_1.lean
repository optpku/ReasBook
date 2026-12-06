/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.Group.Nat.Defs

/-!
# Solution 1.1.1

Let `n` be a positive integer. Trivially, `1` and `n` divide `n`. The source discussion of primes
and composites takes place among positive integers, so the formal statement uses `n : ℕ`. Both
claims are canonical divisibility facts: `one_dvd` and `dvd_refl` (the reflexivity of divisibility
in any monoid). No separate declaration is needed.
-/

-- Solution 1.1.1 (canonical reuse): for a positive integer `n`, the numbers `1` and `n` divide
-- `n`. The first fact is `one_dvd`, and the second is reflexivity of divisibility `dvd_refl`.
#check @dvd_refl
#check @dvd_rfl
#check @one_dvd

example (n : ℕ) (hn : 0 < n) : (1 : ℕ) ∣ n := one_dvd n
example (n : ℕ) (hn : 0 < n) : n ∣ n := dvd_refl n
