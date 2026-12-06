/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.Real.Sqrt

/-!
# A prime divisor bounded by the square root

A natural number `n ≥ 2` that is not prime has a prime divisor `p` with `p ≤ n.sqrt`, where
`n.sqrt` is the integer square root. The explicit witness is the smallest prime factor `n.minFac`:
it is prime, it divides `n`, and its square is at most `n`, which via `Nat.le_sqrt'` bounds it by
`n.sqrt`.

The same conclusion is recorded in real form, `(p : ℝ) ≤ √(n : ℝ)`, which is the literal reading of
the bound `p ≤ n^{1/2}`; it follows from the integer form using `Real.nat_sqrt_le_real_sqrt`.
-/

@[expose] public section

namespace Nat

/-- The smallest prime factor of a natural number `n ≥ 2` that is not prime is at most the integer
square root of `n`. -/
theorem minFac_le_sqrt {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) : n.minFac ≤ n.sqrt :=
  sorry

/-- Every natural number `n ≥ 2` that is not prime has a prime divisor `p` with `p ≤ n.sqrt`. The
witness is `n.minFac`. -/
theorem exists_prime_dvd_le_sqrt {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≤ n.sqrt :=
  sorry

/-- Every natural number `n ≥ 2` that is not prime has a prime divisor `p` with
`(p : ℝ) ≤ √(n : ℝ)`. -/
theorem exists_prime_dvd_le_sqrt_real {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ℝ) ≤ √(n : ℝ) :=
  sorry

end Nat
