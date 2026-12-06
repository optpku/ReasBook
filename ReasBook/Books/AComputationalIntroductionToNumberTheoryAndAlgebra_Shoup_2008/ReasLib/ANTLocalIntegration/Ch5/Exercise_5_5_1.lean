/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_5_1_LimitRigidity

/-!
# Exercise 5.5.1: the limit of `π(x) / (x / log x)` must be `1`

Shoup §5.5.1, source Exercise 5.5.1: if `π(x) / (x / log x)` tends to a limit as `x → ∞`, then
that limit must be `1`; hence proving the prime number theorem reduces to showing that the ratio
does tend to a limit. The source's `π(x)` is the chapter's `Nat.primeCountingReal` and its
`x / log x` is `Nat.expectedPrimeCount`.

The reusable rigidity is owned by `Ch5.Exercise_5_5_1_LimitRigidity`
(`Nat.tendsto_primeCountingReal_div_expectedPrimeCount_eq_one`); the labeled entry below is the thin
source-facing restatement with the quotient `π(x) / (x / log x)` written literally. The existence
of the limit is not assumed or proved here; the prime number theorem
(`Nat.primeCountingReal_isEquivalent`, Theorem 5.5.1) is the separate consistency side.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Nat

/-- Exercise 5.5.1: if `π(x) / (x / log x)` tends to a real limit `A` as `x → ∞`, then `A = 1`.
Thus the prime number theorem's hard part is only the existence of the limit. -/
theorem primeCountingReal_limit_of_tendsto_ratio_eq_one (A : ℝ)
    (h : Tendsto (fun x : ℝ ↦ (primeCountingReal x : ℝ) / (x / Real.log x)) atTop (𝓝 A)) :
    A = 1 :=
  sorry

end Nat
