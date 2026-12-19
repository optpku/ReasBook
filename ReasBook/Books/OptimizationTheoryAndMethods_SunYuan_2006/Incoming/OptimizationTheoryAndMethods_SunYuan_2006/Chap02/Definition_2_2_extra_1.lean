/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Order.Bounds.Basic
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_extra_1
import ReasLib.Optimization.LineSearch.Profile
import ReasLib.Optimization.LineSearch.Step
import ReasLib.Optimization.LineSearch.StationaryPoint
import ReasLib.Optimization.LineSearch.GradientAngle

universe u

section ExactLineSearch

variable {E : Type u}

section

variable [Add E] [SMul ℝ E]

/- Chapter02 Definition 2.2-extra-1 (1): the line-search function along `d` from `x`
is `LineSearch.profile f x d`, with value at `0` recovered by `LineSearch.profile_zero`. -/
#check (_root_.LineSearch.profile : (E → ℝ) → E → E → ℝ → ℝ)

#check (_root_.LineSearch.profile_apply :
  ∀ (f : E → ℝ) (x d : E) (α : ℝ),
    LineSearch.profile f x d α = f (x + α • d))

end

section

variable [AddZeroClass E] [SMulWithZero ℝ E]

#check (_root_.LineSearch.profile_zero :
  ∀ (f : E → ℝ) (x d : E), LineSearch.profile f x d 0 = f x)

end

variable [Add E] [SMul ℝ E]

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Definition_2_2_extra_1.lean
Chapter02 Definition 2.2-extra-1 (2): an exact line-search step along `d` from `x`
is a point `αk ∈ Set.Ici 0` where `LineSearch.profile f x d` attains its minimum on
the nonnegative ray. This uses the canonical minimizer owner `IsMinOn`, with the domain
condition recorded as membership in `Set.Ici 0`. -/
#check (_root_.IsExactLineSearchStepOnNonnegativeRay : (E → ℝ) → E → E → ℝ → Prop)

#check (_root_.isExactLineSearchStepOnNonnegativeRay_iff :
  ∀ (f : E → ℝ) (x d : E) (αk : ℝ),
    IsExactLineSearchStepOnNonnegativeRay f x d αk ↔
      0 ≤ αk ∧ ∀ ⦃α : ℝ⦄, 0 ≤ α → LineSearch.profile f x d αk ≤ LineSearch.profile f x d α)

end ExactLineSearch

section FirstStationary

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Chapter02 Definition 2.2-extra-1 (3): a first stationary exact line-search step along
`d` from `x` is the least nonnegative `α` at which `f` is differentiable and
`inner ℝ (gradient f (x + α • d)) d = 0`. -/
#check (_root_.LineSearch.IsFirstStationary : (E → ℝ) → E → E → ℝ → Prop)

#check (_root_.LineSearch.isFirstStationary_iff :
  ∀ (f : E → ℝ) (x d : E) (αk : ℝ),
    LineSearch.IsFirstStationary f x d αk ↔
      IsLeast
        {α : ℝ |
          0 ≤ α ∧
            DifferentiableAt ℝ f (x + α • d) ∧
              inner ℝ (gradient f (x + α • d)) d = 0}
        αk)

/- Chapter02 Definition 2.2-extra-1 (4): the cosine of the angle between `d` and
`-gradient f x` is the canonical `InnerProductGeometry.cos_angle` formula specialized to the
negative gradient. -/
#check (_root_.LineSearch.cos_angle_neg_gradient :
  ∀ (f : E → ℝ) (x d : E),
    Real.cos (InnerProductGeometry.angle d (-gradient f x)) =
      -(inner ℝ d (gradient f x)) / (‖d‖ * ‖gradient f x‖))

/- Multiplying the cosine by `‖gradient f x‖` gives the negative normalized directional
derivative. -/
#check (_root_.LineSearch.norm_gradient_mul_cos_angle :
  ∀ (f : E → ℝ) (x d : E),
    ‖gradient f x‖ * Real.cos (InnerProductGeometry.angle d (-gradient f x)) =
      -(inner ℝ (gradient f x) d / ‖d‖))

end FirstStationary
