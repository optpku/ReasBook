/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_3
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Exercise 3.2.3: closure of big-O under sums, products, and constant multiples

The source (printed as EXERCISE 3.3) assumes `f₁ = O(g₁)` and `f₂ = O(g₂)` for the chapter's
asymptotic notation as `x → ∞` and asks to show

`f₁ + f₂ = O(max(g₁, g₂))`, `f₁ * f₂ = O(g₁ * g₂)`, and `c * f₁ = O(g₁)` for every real constant
`c`.

The canonical owner is mathlib's `Asymptotics.IsBigO` at the filter `atTop`, written `=O[atTop]`,
under the chapter's standing hypotheses of eventual definedness and (for the bound functions)
eventual positivity from `Ch3.Definition_3_2_1_Eventually`. The three labelled entries state the
three clauses literally; the additive clause keeps the pointwise maximum bound `max (g₁ x) (g₂ x)`
rather than mathlib's additive norm bound.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- Exercise 3.2.3 (1): if `f₁ =O[atTop] g₁` and `f₂ =O[atTop] g₂`, then
`f₁ + f₂ =O[atTop] max g₁ g₂`, i.e. `(fun x ↦ f₁ x + f₂ x) =O[atTop] fun x ↦ max (g₁ x) (g₂ x)`.
-/
theorem exercise_3_2_3_add [LinearOrder α] [Nonempty α] (f₁ f₂ g₁ g₂ : α → ℝ)
    (hf₁def : EventuallyDefined atTop f₁) (hg₁def : EventuallyDefined atTop g₁)
    (hf₂def : EventuallyDefined atTop f₂) (hg₂def : EventuallyDefined atTop g₂)
    (hg₁pos : EventuallyPositive atTop g₁) (hg₂pos : EventuallyPositive atTop g₂)
    (hf₁ : f₁ =O[atTop] g₁) (hf₂ : f₂ =O[atTop] g₂) :
    (fun x ↦ f₁ x + f₂ x) =O[atTop] fun x ↦ max (g₁ x) (g₂ x) :=
  sorry

/-- Exercise 3.2.3 (2): if `f₁ =O[atTop] g₁` and `f₂ =O[atTop] g₂`, then
`f₁ * f₂ =O[atTop] g₁ * g₂`, i.e.
`(fun x ↦ f₁ x * f₂ x) =O[atTop] fun x ↦ g₁ x * g₂ x`. -/
theorem exercise_3_2_3_mul [LinearOrder α] [Nonempty α] (f₁ f₂ g₁ g₂ : α → ℝ)
    (hf₁def : EventuallyDefined atTop f₁) (hg₁def : EventuallyDefined atTop g₁)
    (hf₂def : EventuallyDefined atTop f₂) (hg₂def : EventuallyDefined atTop g₂)
    (hg₁pos : EventuallyPositive atTop g₁) (hg₂pos : EventuallyPositive atTop g₂)
    (hf₁ : f₁ =O[atTop] g₁) (hf₂ : f₂ =O[atTop] g₂) :
    (fun x ↦ f₁ x * f₂ x) =O[atTop] fun x ↦ g₁ x * g₂ x :=
  sorry

/-- Exercise 3.2.3 (3): if `f₁ =O[atTop] g₁`, then for every real constant `c` one has
`c * f₁ =O[atTop] g₁`, i.e. `(fun x ↦ c * f₁ x) =O[atTop] g₁`. -/
theorem exercise_3_2_3_const_mul [LinearOrder α] [Nonempty α] (f₁ g₁ : α → ℝ)
    (hf₁def : EventuallyDefined atTop f₁) (hg₁def : EventuallyDefined atTop g₁)
    (hg₁pos : EventuallyPositive atTop g₁) (hf₁ : f₁ =O[atTop] g₁) (c : ℝ) :
    (fun x ↦ c * f₁ x) =O[atTop] g₁ :=
  sorry

end

end Asymptotics
