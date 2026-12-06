/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The highest power of two in an initial interval

For a positive integer `n`, the largest power of `2` in the set `{1, …, n} = Finset.Icc 1 n` is
`2 ^ Nat.log 2 n`. It belongs to that interval, and it divides no other element of it: an element
`m` of the interval is a multiple of `2 ^ Nat.log 2 n` only when `m` is itself that power of two.

For positive `n` the exponent `Nat.log 2 n` is characterized by
`2 ^ Nat.log 2 n ≤ n < 2 ^ (Nat.log 2 n + 1)`.
-/

@[expose] public section

namespace Nat

/-- For every positive integer `n`, the highest power of `2` not exceeding `n`,
`2 ^ Nat.log 2 n`, lies in the interval `{1, …, n} = Finset.Icc 1 n`. -/
theorem two_pow_log_two_mem_Icc {n : ℕ} (hn : 1 ≤ n) :
    2 ^ Nat.log 2 n ∈ Finset.Icc 1 n := sorry

/-- For a positive integer `n`, an element `m` of `{1, …, n}` is divisible by the highest power of
`2` in that interval, `2 ^ Nat.log 2 n`, if and only if `m` is that power of two. -/
theorem two_pow_log_two_dvd_iff {n m : ℕ} (hn : 1 ≤ n) (hm : m ∈ Finset.Icc 1 n) :
    2 ^ Nat.log 2 n ∣ m ↔ m = 2 ^ Nat.log 2 n := sorry

end Nat

end
