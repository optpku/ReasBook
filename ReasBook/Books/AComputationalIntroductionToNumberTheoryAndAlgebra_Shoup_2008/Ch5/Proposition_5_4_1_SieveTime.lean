/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Proposition 5.4.1: the sieve running-time reciprocal sum `T(n)`

Source (Shoup, §5.4, the prose paragraph after the sieve of Eratosthenes analysis): the total
running time of the sieve of Eratosthenes is pessimistically bounded by `O(n · T(n))`, where

`T(n) := ∑_{k = 1}^{⌊√n⌋} 1 / k`.

Estimating the sum by an integral gives
`T(n) = ∑_{k = 1}^{⌊√n⌋} 1/k = ∫_1^{⌊√n⌋} dy/y + O(1) ∼ (1/2) log n`.

This module is the reusable foundation of that item: it owns the concrete datum `T(n)` as the
real-valued reciprocal sum `sumRecip`, so that later sieve cost statements can refer to `T(n)`
directly without importing the full proposition file. The asymptotic companions of
Proposition 5.4.1 are stated in `Ch5.Proposition_5_4_1`, which imports this module.

The value is owned through `Mathlib.NumberTheory.Harmonic.harmonic` (`∑_{i < n} 1/(i+1)`), which
computes `T(n)` as the rational harmonic number at the floor `⌊√n⌋` cast to `ℝ`; no proof
obligation is hidden in the datum.
-/

@[expose] public section

namespace PrimeSieveTime

/-- Proposition 5.4.1 (6): the sieve running-time reciprocal sum
`T(n) = ∑_{k = 1}^{⌊√n⌋} 1 / k`, the
main cost factor of the sieve of Eratosthenes. The value is the rational harmonic number
`harmonic ⌊√n⌋` cast to `ℝ`, and the rounding `⌊√n⌋` is `Nat.sqrt n`, matching the
source's upper
summation limit. This concrete datum is the left-hand side of the asymptotic
`T(n) = ∑_{k=1}^{⌊√n⌋} 1/k = ∫_1^{⌊√n⌋} dy/y + O(1) ∼ (1/2) log n`. -/
noncomputable def sumRecip (n : ℕ) : ℝ :=
  (harmonic (Nat.sqrt n) : ℝ)

/-- Proposition 5.4.1 (7), value bridge: the sieve running-time sum `T(n)` is mathlib's harmonic
number at `⌊√n⌋`, `sumRecip n = harmonic ⌊√n⌋` cast to `ℝ`. This unfolds the
definition
so that the
canonical harmonic bounds `log_add_one_le_harmonic` and `harmonic_le_one_add_log` apply to
`sumRecip`. -/
theorem sumRecip_eq_harmonic (n : ℕ) :
    sumRecip n = (harmonic (Nat.sqrt n) : ℝ) :=
  sorry

end PrimeSieveTime
