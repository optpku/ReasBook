/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Proposition_5_4_1_SieveTime
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Proposition 5.4.1: `T(n) = ∑_{k = 1}^{⌊√n⌋} 1/k ∼ (1/2) log n`

Source (Shoup, §5.4, the prose paragraph analysing the running time of the sieve
of Eratosthenes).
The pessimistic running time of the sieve is `O(n · T(n))`, where
`T(n) := ∑_{k = 1}^{⌊√n⌋} 1/k`.
Estimating the sum by an integral (see §A5),

`T(n) = ∑_{k = 1}^{⌊√n⌋} 1/k = ∫_1^{⌊√n⌋} dy/y + O(1) ∼ (1/2) log n`.

The concrete datum `T(n)` is owned by `PrimeSieveTime.sumRecip` in
`Ch5.Proposition_5_4_1_SieveTime`. This file recovers the source's displayed statements: the exact
sum in the book's range `k = 1, …, ⌊√n⌋` (`sumRecip_eq_sum_Icc`), the integral
estimate's `O(1)`
residual (`sumRecip_sub_log_isBigO_one`, where `∫_1^{⌊√n⌋} dy/y = log ⌊√n⌋`), and
the asymptotic
`T(n) ∼ (1/2) log n` (`sumRecip_isEquivalent_half_log`) together with its `O(log n)` and
ratio-limit readings.

The source does not number this paragraph; `Proposition 5.4.1` is the internal label and is kept
verbatim below.
-/

@[expose] public section

open Filter
open scoped BigOperators Asymptotics Topology

namespace PrimeSieveTime

-- The item's concrete data owner `PrimeSieveTime.sumRecip` is defined in the foundation module
-- `Ch5.Proposition_5_4_1_SieveTime` and re-exposed here.
#check PrimeSieveTime.sumRecip

/-- Proposition 5.4.1 (1), source range form: the sieve running-time sum `T(n)` is the
reciprocal sum
`∑_{k = 1}^{⌊√n⌋} 1/k` with the book's literal range `k = 1, …, ⌊√n⌋`, evaluated in
`ℚ`
and cast to `ℝ` (the source's conclusion `∼ (1/2) log n` is a real asymptotic). This is
the first
equality of `T(n) = ∑_{k=1}^{⌊√n⌋} 1/k = ∫_1^{⌊√n⌋} dy/y + O(1) ∼ (1/2) log n`. -/
theorem sumRecip_eq_sum_Icc (n : ℕ) :
    sumRecip n = ((∑ k ∈ Finset.Icc 1 (Nat.sqrt n), (k : ℚ)⁻¹ : ℚ) : ℝ) :=
  sorry

/-- Proposition 5.4.1 (2), integral estimate: the discrepancy between the sieve
running-time sum `T(n)`
and its integral value `∫_1^{⌊√n⌋} dy/y = log ⌊√n⌋` is `O(1)`, i.e.
`T(n) - log ⌊√n⌋ =O[atTop] 1`. This is the `∫_1^{⌊√n⌋} dy/y + O(1)` content of
`T(n) = ∑_{k=1}^{⌊√n⌋} 1/k = ∫_1^{⌊√n⌋} dy/y + O(1) ∼ (1/2) log n`. -/
theorem sumRecip_sub_log_isBigO_one :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ sumRecip n - Real.log (Nat.sqrt n : ℝ))
      (fun _ : ℕ ↦ (1 : ℝ)) :=
  sorry

/-- Proposition 5.4.1 (3), upper-order half: the sieve running-time sum `T(n)` is `O(log n)`, i.e.
`sumRecip =O[atTop] fun n ↦ log n`. This is the usable one-sided reading of the source's
`T(n) ∼ (1/2) log n`. -/
theorem sumRecip_isBigO_log :
    Asymptotics.IsBigO atTop sumRecip (fun n : ℕ ↦ Real.log n) :=
  sorry

/-- Proposition 5.4.1 (4): the sieve running-time sum
`T(n) = ∑_{k = 1}^{⌊√n⌋} 1/k` satisfies
`T(n) ∼ (1/2) log n`, i.e. `sumRecip ~[atTop] fun n ↦ (1/2) · log n`. This is the
source's final asymptotic
`T(n) = ∑_{k=1}^{⌊√n⌋} 1/k = ∫_1^{⌊√n⌋} dy/y + O(1) ∼ (1/2) log n`, stated for the
real-valued reciprocal sum. -/
theorem sumRecip_isEquivalent_half_log :
    sumRecip ~[atTop] (fun n : ℕ ↦ (1 / 2 : ℝ) * Real.log n) :=
  sorry

/-- Proposition 5.4.1 (5), ratio form: `T(n) / ((1/2) log n) → 1` as `n → ∞`, the prose
reading of the
source's asymptotic `T(n) ∼ (1/2) log n`. This is the `Filter.Tendsto`/`𝓝 1` phrasing of
`sumRecip_isEquivalent_half_log`. -/
theorem sumRecip_tendsto_ratio :
    Filter.Tendsto (fun n : ℕ ↦ sumRecip n / ((1 / 2 : ℝ) * Real.log n)) atTop (𝓝 1) :=
  sorry

end PrimeSieveTime
