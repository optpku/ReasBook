/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_6
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exercise 3.2.7: comparing `x ^ α * (log x) ^ β` with `x ^ γ * (log x) ^ δ`

The source (printed as EXERCISE 3.7) takes nonnegative real constants `α`, `β`, `γ`, `δ` and
`f x = x ^ α * (log x) ^ β`, `g x = x ^ γ * (log x) ^ δ`, and asks to show that `f = o(g)`
when `α < γ`, and also when `α = γ` together with `β < δ`. Here `o` is mathlib's canonical
`Asymptotics.IsLittleO` evaluated at `atTop`, and `x ^ α` is `Real.rpow`.

The two alternatives are stated atomically as `Exercise 3.2.7 (1)` and `Exercise 3.2.7 (2)`,
and the combined source implication is `Exercise 3.2.7`.
-/

/- The source prints this item as EXERCISE 3.7; the pipeline label `Exercise 3.2.7` is
preserved verbatim. -/

open Filter Asymptotics

namespace Asymptotics

public section

/-- Exercise 3.2.7 (1): for nonnegative real constants `α`, `β`, `γ`, `δ` with `α < γ`, the
function `x ↦ x ^ α * (log x) ^ β` is little-o of `x ↦ x ^ γ * (log x) ^ δ` as `x → ∞`. -/
theorem rpow_mul_log_rpow_isLittleO_of_lt {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hαγ : α < γ) :
    (fun x : ℝ ↦ x ^ α * Real.log x ^ β) =o[atTop]
      (fun x : ℝ ↦ x ^ γ * Real.log x ^ δ) :=
  sorry

/-- Exercise 3.2.7 (2): for nonnegative real constants `α`, `β`, `γ`, `δ` with `α = γ` and
`β < δ`, the function `x ↦ x ^ α * (log x) ^ β` is little-o of
`x ↦ x ^ γ * (log x) ^ δ` as `x → ∞`. -/
theorem rpow_mul_log_rpow_isLittleO_of_eq_of_lt {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hαγ : α = γ) (hβδ : β < δ) :
    (fun x : ℝ ↦ x ^ α * Real.log x ^ β) =o[atTop]
      (fun x : ℝ ↦ x ^ γ * Real.log x ^ δ) :=
  sorry

/-- Exercise 3.2.7: for nonnegative real constants `α`, `β`, `γ`, `δ`, if `α < γ` or if
`α = γ` and `β < δ`, then `x ↦ x ^ α * (log x) ^ β` is little-o of
`x ↦ x ^ γ * (log x) ^ δ` as `x → ∞`. -/
theorem rpow_mul_log_rpow_isLittleO {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (h : α < γ ∨ (α = γ ∧ β < δ)) :
    (fun x : ℝ ↦ x ^ α * Real.log x ^ β) =o[atTop]
      (fun x : ℝ ↦ x ^ γ * Real.log x ^ δ) :=
  sorry

/-- Companion to Exercise 3.2.7 (1): the ratio reading, in the sense of Definition 3.2.6,
of the source's `f = o(g)`, namely `(x ^ α * (log x) ^ β) / (x ^ γ * (log x) ^ δ) → 0` as
`x → ∞`. -/
theorem rpow_mul_log_rpow_ratio {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hαγ : α < γ) :
    Filter.Tendsto
      (fun x : ℝ ↦ (x ^ α * Real.log x ^ β) / (x ^ γ * Real.log x ^ δ)) atTop (nhds 0) :=
  sorry

end

end Asymptotics

#check Asymptotics.IsLittleO
open Asymptotics in
#check @isLittleO_log_rpow_rpow_atTop
open Asymptotics in
#check @IsLittleO.rpow
