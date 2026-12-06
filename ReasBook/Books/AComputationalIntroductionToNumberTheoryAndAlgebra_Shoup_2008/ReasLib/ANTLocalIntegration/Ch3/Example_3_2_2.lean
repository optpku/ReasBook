/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_7

/-!
# Example 3.2.2: two quadratic functions are asymptotically equal

With `f x = x ^ 2` and `g x = x ^ 2 - 10 * x + 1`, the source asserts `f ∼ g`, i.e. `f` is
asymptotically equal to `g` as `x → ∞`. The canonical owner of `∼` is mathlib's
`Asymptotics.IsEquivalent`, written `f ~[atTop] g`.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- The first source function of Example 3.2.2: `f x = x ^ 2`. -/
def exampleQuadraticF : ℝ → ℝ :=
  fun x ↦ x ^ 2

/-- The second source function of Example 3.2.2: `g x = x ^ 2 - 10 * x + 1`. -/
def exampleQuadraticG : ℝ → ℝ :=
  fun x ↦ x ^ 2 - 10 * x + 1

/-- Unfolding lemma for `exampleQuadraticF`. -/
theorem exampleQuadraticF_def : exampleQuadraticF = fun x : ℝ ↦ x ^ 2 :=
  sorry

/-- Unfolding lemma for `exampleQuadraticG`. -/
theorem exampleQuadraticG_def : exampleQuadraticG = fun x : ℝ ↦ x ^ 2 - 10 * x + 1 :=
  sorry

/-- Example 3.2.2: for `f x = x ^ 2` and `g x = x ^ 2 - 10 * x + 1`, one has
`f ~[atTop] g`, the canonical form of the source's `f ∼ g`. -/
theorem exampleQuadratic_isEquivalent : exampleQuadraticF ~[atTop] exampleQuadraticG :=
  sorry

/-- Example 3.2.2: the source's second function `g x = x ^ 2 - 10 * x + 1` is eventually
positive as `x → ∞`. -/
theorem exampleQuadratic_eventuallyPositive : EventuallyPositive atTop exampleQuadraticG :=
  sorry

/-- Example 3.2.2: the ratio form of the source's `f ∼ g`, namely
`f x / g x → 1` as `x → ∞`. -/
theorem exampleQuadratic_tendsto_div :
    Filter.Tendsto (fun x : ℝ ↦ exampleQuadraticF x / exampleQuadraticG x) atTop (nhds 1) :=
  sorry

end

end Asymptotics
