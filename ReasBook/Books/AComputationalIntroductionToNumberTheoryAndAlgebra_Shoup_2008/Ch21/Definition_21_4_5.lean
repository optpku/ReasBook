/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_4_5_ImproperIntegral

/-!
# Definition 21.4.5: improper integrals on `[a, ∞)`

Shoup, Appendix A4: a real-valued `f` is piecewise continuous on `[a, ∞)` when it is piecewise
continuous on `[a, b]` for every `b ≥ a`. In that case the improper integral `∫ₐ^∞ f(t) dt` is the
limit as `b → ∞` of `∫ₐᵇ f(t) dt`, provided that limit exists.

The reusable tail predicate, interval-integral map and value-carrying existence structure live in
`Ch21.Definition_21_4_5_ImproperIntegral`. This file records the two source clauses as labeled
source-facing expansions.
-/

public section

/-- Definition 21.4.5 (1): a real-valued function `f` is piecewise continuous on `[a, ∞)` exactly
when `f` is piecewise continuous on the closed interval `[a, b]` for every `b ≥ a`. -/
theorem piecewiseContinuousOnIci_iff (f : ℝ → ℝ) (a : ℝ) :
    PiecewiseContinuousOnIci f a ↔ ∀ b : ℝ, a ≤ b → PiecewiseContinuousOn f a b := sorry

/-- Definition 21.4.5 (2): the improper integral `∫ₐ^∞ f(t) dt` exists, with value `L`, exactly when
`f` is piecewise continuous on `[a, ∞)` and the interval integrals `∫ₐᵇ f(t) dt` tend to `L` as
`b → ∞`. -/
theorem hasImproperIntegralOnIci_iff_value (f : ℝ → ℝ) (a L : ℝ) :
    (∃ h : HasImproperIntegralOnIci f a, h.value = L) ↔
      PiecewiseContinuousOnIci f a ∧
        Filter.Tendsto (fun b ↦ ∫ t in a..b, f t) Filter.atTop (nhds L) := sorry

end
