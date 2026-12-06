/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.LogIntegralAsymptotics
public import Mathlib.NumberTheory.Chebyshev

/-!
# Exercise 5.3.3: `∫_2^x dt / (log t)^k = x / (log x)^k + O(x / (log x)^{k+1})`

Source (Shoup, §5.3, Exercise 5.6): show that for every positive integer constant `k`,

  `∫_2^x dt / (log t)^k = x / (log x)^k + O(x / (log x)^{k+1})`.

The reusable integral family `PrimeIntegral.logIntegralPow` and the general estimate are owned by
`ReasLib.NumberTheory.LogIntegralAsymptotics`. This file only records the source entry as typed
checks: the main estimate of the exercise, and the `k = 2` case, which is the existing mathlib
theorem `Chebyshev.integral_one_div_log_sq_isBigO`.
-/

@[expose] public section

open Filter
open scoped Asymptotics

/-
Exercise 5.3.3: for every positive integer constant `k`,
`∫_2^x dt / (log t)^k = x / (log x)^k + O(x / (log x)^{k+1})`, with the book's `O` read as
`Asymptotics.IsBigO` at `atTop` and the error factor written as `x / (log x)^k / log x`.
-/
#check (PrimeIntegral.logIntegralPow_asymptotic :
  ∀ {k : ℕ}, 1 ≤ k →
    (fun x : ℝ ↦ PrimeIntegral.logIntegralPow k x - x / Real.log x ^ k) =O[atTop]
      (fun x : ℝ ↦ x / (Real.log x) ^ k / Real.log x))

/-
Exercise 5.3.3, `k = 2` case: `∫_2^x dt / (log t)^2 = O(x / (log x)^2)`. This is the existing
mathlib owner `Chebyshev.integral_one_div_log_sq_isBigO`, checked directly without an alias.
-/
#check (Chebyshev.integral_one_div_log_sq_isBigO :
  (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2) =O[atTop]
    (fun x : ℝ ↦ x / Real.log x ^ 2))
