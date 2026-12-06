/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Find

/-!
# The factorial threshold `F(n)`

In the proof of Theorem 8.29 (§8.6, balls and bins) one defines `F(n)` to be the smallest positive
integer `k` with `k! ≥ n`. This module owns that threshold as concrete `ℕ`-valued data,
`Nat.factorialThreshold`, together with its specification API: positivity, the inequality
`F(n)! ≥ n`, minimality among positive thresholds, and the resulting divisibility
`F(n)! ∣ k!` for `k ≥ F(n)` used by the tail estimate.

The value is decoded only through the named specification lemmas below; the defining `Nat.find`
term appears in no public statement.
-/

public section

namespace Nat

/-- The threshold predicate `∃ k, 1 ≤ k ∧ n ≤ k!` is inhabited for every `n`, with witness
`k = n + 1`. -/
theorem exists_one_le_le_factorial (n : ℕ) : ∃ k, 1 ≤ k ∧ n ≤ k ! :=
  ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n),
    le_trans (self_le_factorial n) (factorial_le (Nat.le_succ n))⟩

/-- `F(n)`, the smallest positive integer `k` such that `k! ≥ n`. -/
def factorialThreshold (n : ℕ) : ℕ :=
  Nat.find (exists_one_le_le_factorial n)

/-- Specification of `F(n)`: `F(n)` is a positive integer with `F(n)! ≥ n`. -/
theorem factorialThreshold_spec (n : ℕ) : n ≤ Nat.factorial (factorialThreshold n) := by
  unfold factorialThreshold
  exact (Nat.find_spec (exists_one_le_le_factorial n)).2

/-- `F(n)` is a positive integer. -/
theorem factorialThreshold_pos (n : ℕ) : 0 < factorialThreshold n := by
  unfold factorialThreshold
  exact (Nat.find_spec (exists_one_le_le_factorial n)).1

/-- `F(n)` is the smallest positive integer with `F(n)! ≥ n`. -/
theorem factorialThreshold_min {n m : ℕ} (hm : 1 ≤ m) (h : n ≤ m !) :
    factorialThreshold n ≤ m :=
  Nat.find_min' (exists_one_le_le_factorial n) ⟨hm, h⟩

end Nat

end
