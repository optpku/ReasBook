/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Fibonacci growth estimates for Exercise 4.1.6

Reusable growth statements for the Fibonacci witness in the tightness exercise for the
division bound of Theorem 4.1.1: strict growth `fib n < fib (n + 1)` and monotonicity of
`Real.logb Real.goldenRatio` on positive natural inputs.
-/

@[expose] public section

namespace EuclidSequence

/-- Fibonacci growth from index `1`: `fib n < fib (n + 1)` for `1 < n`. -/
theorem fib_lt_fib_succ_succ {n : ℕ} (hn : 1 < n) : Nat.fib n < Nat.fib (n + 1) :=
  sorry

/-- `Real.logb Real.goldenRatio` is monotone on positive natural inputs:
`logb φ m ≤ logb φ n` whenever `0 < m` and `m ≤ n`. -/
theorem fib_logb_le {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    Real.logb Real.goldenRatio (m : ℝ) ≤ Real.logb Real.goldenRatio (n : ℝ) :=
  sorry

/-- The size estimate `log b / log φ ≤ k` of `EXERCISE 4.5` at the Fibonacci witness
`b = fib (k + 1)`, written with `Real.logb`: `logb φ (fib (k + 1)) ≤ k`, anchored at the
division count `k`; the trace on the pair `(fib (k + 2), fib (k + 1))` performs `k` steps.
This is the closed form `fib n ≤ φ ^ n` combined with the monotonicity of `fib_logb_le`. -/
theorem fib_succ_logb_le (k : ℕ) (hk : 0 < k) :
    Real.logb Real.goldenRatio (Nat.fib (k + 1) : ℝ) ≤ (k : ℝ) :=
  sorry

end EuclidSequence
