/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_4_3_DivisorTable
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exercise 8.5.4: the summatory divisor function and the average order of `τ`

Source (Shoup §8.5, the exercise labelled `Exercise 8.5.4`, numbered 8.33 in the source prose): for
each positive integer `n`, `τ(n)` is the number of positive divisors of `n`; if `N` is uniformly
distributed over `{1, …, m}`, then `E[τ(N)] = log m + O(1)` as `m → ∞`.

This module is the reusable arithmetic foundation of that item. The source's `τ` is the project's
`Nat.tau` (identified with mathlib's `ArithmeticFunction.sigma 0`, so `τ k = #k.divisors`). The
summatory divisor function `Nat.divisorSummatory m := ∑_{k=1}^{m} τ(k)` and the finite average
`Nat.meanTau m := m⁻¹ · ∑_{k=1}^{m} τ(k)` are explicit real-valued (non-Prop) data owning the
source's numerator and its mean. The core statement `Nat.meanTau_isBigO_log` is the source's
`E[τ(N)] = log m + O(1)` in the finite-average reading.

The Dirichlet divisor problem's sharper second-order constant (`Σ_{k≤m} τ(k) = m log m + (2γ-1) m
+ O(√m)`) is deliberately not formalized: the source only asserts `log m + O(1)`.
-/

@[expose] public section

open Asymptotics Filter Finset

namespace Nat

/-- The summatory divisor function `∑_{k=1}^{m} τ(k)`: the numerator of the mean of the divisor
count over `{1, …, m}`. This is explicit real-valued data (`Nat.tau` cast to `ℝ`), so the mean of
`τ(N)` for `N` uniform on `{1, …, m}` is the ratio of this sum to `m`. -/
noncomputable def divisorSummatory (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, (tau k : ℝ)

/-- Defining formula of `Nat.divisorSummatory`: it is the Finset sum `∑_{k ∈ {1, …, m}} τ(k)`. -/
theorem divisorSummatory_eq_sum (m : ℕ) :
    divisorSummatory m = ∑ k ∈ Finset.Icc 1 m, (tau k : ℝ) :=
  rfl

/-- The mean of the divisor count over `{1, …, m}`, i.e. the expectation `E[τ(N)]` of a variable
`N` uniformly distributed over `{1, …, m}`, realized concretely as the finite average
`meanTau m = m⁻¹ · ∑_{k=1}^{m} τ(k)`. This is explicit non-Prop data. -/
noncomputable def meanTau (m : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * divisorSummatory m

/-- Defining formula of `Nat.meanTau`: the finite average `m⁻¹ · ∑_{k ∈ {1, …, m}} τ(k)`. -/
theorem meanTau_eq_inv_card_mul_sum (m : ℕ) :
    meanTau m = (m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, (tau k : ℝ) :=
  rfl

/-- Exercise 8.5.4, main source assertion: if `N` is uniformly distributed over `{1, …, m}`, then
`E[τ(N)] = log m + O(1)`. In the finite-average reading this is `meanTau m - log m = O(1)`, i.e.
`(fun m ↦ meanTau m - Real.log m) =O[atTop] (fun _ ↦ (1 : ℝ))`. This is the average-order statement
that the mean of the divisor count is `log m` up to a bounded additive error. -/
theorem meanTau_isBigO_log :
    (fun m : ℕ ↦ meanTau m - Real.log m) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  sorry

end Nat
