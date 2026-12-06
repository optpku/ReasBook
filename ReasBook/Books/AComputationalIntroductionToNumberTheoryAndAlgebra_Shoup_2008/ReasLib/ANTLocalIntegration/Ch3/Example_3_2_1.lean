/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_5

/-!
# Example 3.2.1: `x ^ 2` is `O`, `Ω`, and `Θ` of `2 * x ^ 2 - 10 * x + 1`

With `f x = x ^ 2` and `g x = 2 * x ^ 2 - 10 * x + 1`, the source asserts `f = O(g)` and
`f = Ω(g)`, hence `f = Θ(g)`. Big-O is mathlib's `Asymptotics.IsBigO` (`f =O[atTop] g`), the
source's signed lower bound is the project relation `Asymptotics.IsBigOmega`, and the signed
two-sided bound is the project relation `Asymptotics.IsThetaWithin`. Mathlib's canonical
`f =Θ[atTop] g` is recorded as a companion, justified by the project bridge through eventual
positivity and the lower bound.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- The first source function of Example 3.2.1: `f x = x ^ 2`. -/
def example3_2_1F : ℝ → ℝ :=
  fun x ↦ x ^ 2

/-- The second source function of Example 3.2.1: `g x = 2 * x ^ 2 - 10 * x + 1`. -/
def example3_2_1G : ℝ → ℝ :=
  fun x ↦ 2 * x ^ 2 - 10 * x + 1

/-- Unfolding lemma for the first source function of Example 3.2.1. -/
theorem example3_2_1F_def : example3_2_1F = fun x : ℝ ↦ x ^ 2 :=
  sorry

/-- Unfolding lemma for the second source function of Example 3.2.1. -/
theorem example3_2_1G_def : example3_2_1G = fun x : ℝ ↦ 2 * x ^ 2 - 10 * x + 1 :=
  sorry

/-- Example 3.2.1 (1): for `f x = x ^ 2` and `g x = 2 * x ^ 2 - 10 * x + 1`, one has
`f =O[atTop] g`, the source's `f = O(g)`. -/
theorem example3_2_1_isBigO : example3_2_1F =O[atTop] example3_2_1G :=
  sorry

/-- Example 3.2.1 (2): for `f x = x ^ 2` and `g x = 2 * x ^ 2 - 10 * x + 1`, one has
`IsBigOmega atTop f g`, the source's signed lower bound `f = Ω(g)`. -/
theorem example3_2_1_isBigOmega : IsBigOmega atTop example3_2_1F example3_2_1G :=
  sorry

/-- Example 3.2.1 (3): for `f x = x ^ 2` and `g x = 2 * x ^ 2 - 10 * x + 1`, one has
`IsThetaWithin atTop f g`, the source's signed two-sided bound `f = Θ(g)`. -/
theorem example3_2_1_isThetaWithin : IsThetaWithin atTop example3_2_1F example3_2_1G :=
  sorry

/-- Example 3.2.1 (4): the canonical mathlib form of the source's conclusion, `f =Θ[atTop] g`,
for `f x = x ^ 2` and `g x = 2 * x ^ 2 - 10 * x + 1`. -/
theorem example3_2_1_isTheta : example3_2_1F =Θ[atTop] example3_2_1G :=
  sorry

/-- The first source function of Example 3.2.1 is eventually positive as `x → ∞`. -/
theorem example3_2_1_eventuallyPositiveF : EventuallyPositive atTop example3_2_1F :=
  sorry

/-- The second source function of Example 3.2.1 is eventually positive as `x → ∞`. -/
theorem example3_2_1_eventuallyPositiveG : EventuallyPositive atTop example3_2_1G :=
  sorry

/-- Ratio form of the source's asymptotic comparison in Example 3.2.1:
`f x / g x → 1/2` as `x → ∞`. -/
theorem example3_2_1_tendsto_div_half :
    Filter.Tendsto (fun x : ℝ ↦ example3_2_1F x / example3_2_1G x) atTop (nhds (1 / 2 : ℝ)) :=
  sorry

end

end Asymptotics
