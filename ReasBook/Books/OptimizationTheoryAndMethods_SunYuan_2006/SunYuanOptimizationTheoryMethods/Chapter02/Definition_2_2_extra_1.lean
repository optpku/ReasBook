/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Order.Bounds.Basic
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_extra_1
import ReasLib.Optimization.LineSearch.Step
import Mathlib.Tactic.Recall

universe u

section ExactLineSearch

variable {E : Type u} [Add E] [SMul ℝ E]

/- Chapter02 Definition 2.2-extra-1 (1): the line-search function along `d` from `x`
is `LineSearch.profile f x d`, with value at `0` recovered by
`LineSearch.profile_zero`. This file reuses those canonical owners directly below rather than
introducing a parallel local alias. -/

#check @_root_.IsExactLineSearchStepOnNonnegativeRay

#check @_root_.IsExactLineSearchStep.toIsExactLineSearchStepOnNonnegativeRay

#check @_root_.isExactLineSearchStepOnNonnegativeRayOfIsExactLineSearchStep

/-- Exact line-search step witnesses are proposition-valued, hence subsingleton. -/
instance isExactLineSearchStepOnNonnegativeRaySubsingleton
    (f : E → ℝ) (x d : E) (αk : ℝ) :
    Subsingleton (IsExactLineSearchStepOnNonnegativeRay f x d αk) := inferInstance

recall _root_.isExactLineSearchStepOnNonnegativeRay_iff (f : E → ℝ) (x d : E) (αk : ℝ) :
    IsExactLineSearchStepOnNonnegativeRay f x d αk ↔
      0 ≤ αk ∧
        ∀ ⦃α : ℝ⦄, 0 ≤ α →
          LineSearch.profile f x d αk ≤ LineSearch.profile f x d α

#check @_root_.IsExactLineSearchStepOnNonnegativeRay.nonneg

recall _root_.IsExactLineSearchStepOnNonnegativeRay.optimal {f : E → ℝ} {x d : E} {αk : ℝ}
    (h : IsExactLineSearchStepOnNonnegativeRay f x d αk) {α : ℝ} (hα : 0 ≤ α) :
    LineSearch.profile f x d αk ≤ LineSearch.profile f x d α

recall _root_.lineSearchObjective_le_zero_of_isExactLineSearchStepOnNonnegativeRay {f : E → ℝ} {x d : E} {αk : ℝ}
    (h : IsExactLineSearchStepOnNonnegativeRay f x d αk) :
    LineSearch.profile f x d αk ≤ LineSearch.profile f x d 0

end ExactLineSearch

section FirstStationary

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Chapter02 Definition 2.2-extra-1 (3): a first stationary exact line-search step along
`d` from `x` is the least nonnegative `α` at which `f` is differentiable and
`inner ℝ (gradient f (x + α • d)) d = 0`. -/
def IsFirstStationaryLineSearchStep (f : E → ℝ) (x d : E) (αk : ℝ) : Prop :=
  IsLeast
    {α : ℝ |
      0 ≤ α ∧
        DifferentiableAt ℝ f (x + α • d) ∧
          inner ℝ (gradient f (x + α • d)) d = 0}
    αk

/-- First stationary exact line-search step witnesses are proposition-valued, hence
subsingleton. -/
instance isFirstStationaryLineSearchStepSubsingleton
    (f : E → ℝ) (x d : E) (αk : ℝ) :
    Subsingleton (IsFirstStationaryLineSearchStep f x d αk) := inferInstance

/-- Unfolding specification for `IsFirstStationaryLineSearchStep`. -/
theorem isFirstStationaryLineSearchStep_iff
    (f : E → ℝ) (x d : E) (αk : ℝ) :
    IsFirstStationaryLineSearchStep f x d αk ↔
      IsLeast
        {α : ℝ |
          0 ≤ α ∧
            DifferentiableAt ℝ f (x + α • d) ∧
              inner ℝ (gradient f (x + α • d)) d = 0}
        αk :=
  Iff.rfl

/-- A first stationary line-search step is nonnegative. -/
theorem IsFirstStationaryLineSearchStep.nonneg
    {f : E → ℝ} {x d : E} {αk : ℝ}
    (h : IsFirstStationaryLineSearchStep f x d αk) :
    0 ≤ αk :=
  h.1.1

/-- A first stationary line-search step occurs where `f` is differentiable along the search
ray. -/
theorem IsFirstStationaryLineSearchStep.differentiableAt_step
    {f : E → ℝ} {x d : E} {αk : ℝ}
    (h : IsFirstStationaryLineSearchStep f x d αk) :
    DifferentiableAt ℝ f (x + αk • d) :=
  h.1.2.1

/-- A first stationary line-search step satisfies the stationarity equation. -/
theorem IsFirstStationaryLineSearchStep.stationary
    {f : E → ℝ} {x d : E} {αk : ℝ}
    (h : IsFirstStationaryLineSearchStep f x d αk) :
    inner ℝ (gradient f (x + αk • d)) d = 0 :=
  h.1.2.2

/-- A first stationary line-search step is the least nonnegative stationary point on the search
ray. -/
theorem IsFirstStationaryLineSearchStep.minimal
    {f : E → ℝ} {x d : E} {αk α : ℝ}
    (h : IsFirstStationaryLineSearchStep f x d αk)
    (hα : 0 ≤ α)
    (hDiff : DifferentiableAt ℝ f (x + α • d))
    (hStat : inner ℝ (gradient f (x + α • d)) d = 0) :
    αk ≤ α :=
  h.2 ⟨hα, hDiff, hStat⟩

/-- Chapter02 Definition 2.2-extra-1 (4): the cosine of the angle between `d` and
`-gradient f x` is the canonical `InnerProductGeometry.cos_angle` formula specialized to the
negative gradient. -/
theorem cos_angle_searchDirection_negGradient (f : E → ℝ) (x d : E) :
    Real.cos (InnerProductGeometry.angle d (-gradient f x)) =
      -(inner ℝ d (gradient f x)) / (‖d‖ * ‖gradient f x‖) := by
  simpa using InnerProductGeometry.cos_angle d (-gradient f x)

/-- Multiplying `cos_angle_searchDirection_negGradient` by `‖gradient f x‖` rewrites the
source-facing cosine factor as the negative normalized directional derivative. -/
theorem gradientNorm_mul_cos_angle_searchDirection_negGradient_eq_neg_gradientInner_div_norm
    (f : E → ℝ) (x d : E) :
    ‖gradient f x‖ * Real.cos (InnerProductGeometry.angle d (-gradient f x)) =
      -(inner ℝ (gradient f x) d / ‖d‖) := by
  rw [cos_angle_searchDirection_negGradient]
  calc
    ‖gradient f x‖ * (-(inner ℝ d (gradient f x)) / (‖d‖ * ‖gradient f x‖)) =
        -((‖gradient f x‖ * inner ℝ d (gradient f x)) / (‖d‖ * ‖gradient f x‖)) := by
          ring
    _ = -(inner ℝ d (gradient f x) / ‖d‖) := by
      by_cases hgrad : ‖gradient f x‖ = 0
      · have hgrad' : gradient f x = 0 := norm_eq_zero.mp hgrad
        simp [hgrad']
      · field_simp [hgrad]
    _ = -(inner ℝ (gradient f x) d / ‖d‖) := by rw [real_inner_comm]

end FirstStationary
