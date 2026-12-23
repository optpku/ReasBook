/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_3
import ReasLib.Optimization.LineSearch.QuarticWolfe

-- The one-dimensional Wolfe-Powell rule used here is `WolfePowellCondition`.

/- The objective `f(x) = x₁^4 + x₁^2 + x₂^2` from Exercise 2.6, encoded on `ℝ²`. -/
#check (_root_.LineSearch.QuarticWolfe.objective : EuclideanSpace ℝ (Fin 2) → ℝ)

/- The current point `(1, 1)` used in Exercise 2.6. -/
#check (_root_.LineSearch.QuarticWolfe.start : EuclideanSpace ℝ (Fin 2))

/- The search direction `(-3, -1)` used in Exercise 2.6. -/
#check (_root_.LineSearch.QuarticWolfe.direction : EuclideanSpace ℝ (Fin 2))

/- The one-dimensional line-search profile `α ↦ f(xk + α • dk)` for Exercise 2.6. -/
#check (_root_.LineSearch.QuarticWolfe.profile : ℝ → ℝ)

/- The explicit derivative `φ'(α) = 324 α^3 - 324 α^2 + 128 α - 20`
of the Exercise 2.6 line-search profile. -/
#check (_root_.LineSearch.QuarticWolfe.slope : ℝ → ℝ)

/- The accepted Wolfe-rule update point `(-1 / 2, 1 / 2)` from Exercise 2.6. -/
#check (_root_.LineSearch.QuarticWolfe.nextPoint : EuclideanSpace ℝ (Fin 2))

/- The search ray from `(1, 1)` in direction `(-3, -1)`
has the explicit coordinate form `(1 - 3 α, 1 - α)`. -/
#check (_root_.LineSearch.QuarticWolfe.ray_eq : ∀ (α : ℝ),
    _root_.LineSearch.QuarticWolfe.start + α • _root_.LineSearch.QuarticWolfe.direction =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(1 - 3 * α : ℝ), 1 - α])

/- The line-search profile is the scalar quartic obtained by
substituting the explicit search ray into `f(x₁, x₂) = x₁^4 + x₁^2 + x₂^2`. -/
#check (_root_.LineSearch.QuarticWolfe.profile_apply : ∀ (α : ℝ),
    _root_.LineSearch.QuarticWolfe.profile α =
      (1 - 3 * α) ^ (4 : ℕ) + (1 - 3 * α) ^ (2 : ℕ) + (1 - α) ^ (2 : ℕ))

/- The accepted half-step update lands at `(-1 / 2, 1 / 2)`. -/
#check (_root_.LineSearch.QuarticWolfe.half_step_eq :
    _root_.LineSearch.QuarticWolfe.start +
        (1 / 2 : ℝ) • _root_.LineSearch.QuarticWolfe.direction =
      _root_.LineSearch.QuarticWolfe.nextPoint)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Exercise_2_6.lean
Chapter02 Exercise 2.6 (1): the half-step `α = 1 / 2` satisfies the Wolfe rule with
`ρ = 1 / 10` and `σ = 1 / 2`, and the resulting update point is `(-1 / 2, 1 / 2)`. -/
#check (_root_.LineSearch.QuarticWolfe.half_wolfe_and_update :
    _root_.WolfePowellCondition
      _root_.LineSearch.QuarticWolfe.profile _root_.LineSearch.QuarticWolfe.slope
      (1 / 10 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) ∧
      _root_.LineSearch.QuarticWolfe.start +
          (1 / 2 : ℝ) • _root_.LineSearch.QuarticWolfe.direction =
        _root_.LineSearch.QuarticWolfe.nextPoint)

/- Chapter02 Exercise 2.6 (2): the trial steplength `α = 1` does not satisfy the Wolfe rule
for the Exercise 2.6 line-search profile with `ρ = 1 / 10` and `σ = 1 / 2`. -/
#check (_root_.LineSearch.QuarticWolfe.one_not_wolfe :
    ¬ _root_.WolfePowellCondition
      _root_.LineSearch.QuarticWolfe.profile _root_.LineSearch.QuarticWolfe.slope
      (1 / 10 : ℝ) (1 / 2 : ℝ) (1 : ℝ))

/- Chapter02 Exercise 2.6 (3): the trial steplength `α = 1 / 2` satisfies the Wolfe rule
for the Exercise 2.6 line-search profile with `ρ = 1 / 10` and `σ = 1 / 2`. -/
#check (_root_.LineSearch.QuarticWolfe.half_wolfe :
    _root_.WolfePowellCondition
      _root_.LineSearch.QuarticWolfe.profile _root_.LineSearch.QuarticWolfe.slope
      (1 / 10 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ))

/- Chapter02 Exercise 2.6 (4): the trial steplength `α = 1 / 10` does not satisfy the Wolfe
rule for the Exercise 2.6 line-search profile with `ρ = 1 / 10` and `σ = 1 / 2`. -/
#check (_root_.LineSearch.QuarticWolfe.tenth_not_wolfe :
    ¬ _root_.WolfePowellCondition
      _root_.LineSearch.QuarticWolfe.profile _root_.LineSearch.QuarticWolfe.slope
      (1 / 10 : ℝ) (1 / 2 : ℝ) (1 / 10 : ℝ))
