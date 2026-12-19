/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Real.Basic
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_3
import ReasLib.Optimization.LineSearch.ProfileDeriv
import ReasLib.Optimization.LineSearch.DescentDirection
import ReasLib.Optimization.LineSearch.Step
import Mathlib.Tactic.Recall

universe u

-- `IsMinOn` is the canonical mathlib minimizer owner for line-search subproblems.
-- For the search ray itself, the source-facing Chapter 2 owner stays at the weaker
-- `Add`/`SMul` level rather than specializing to an affine-map API that would
-- require stronger subtraction data.

variable {E : Type u}

recall LineSearch.profile [Add E] [SMul ℝ E] (f : E → ℝ) (x d : E) : ℝ → ℝ :=
  fun α ↦ f (x + α • d)

recall LineSearch.profile_apply [Add E] [SMul ℝ E] (f : E → ℝ) (x d : E) (α : ℝ) :
    LineSearch.profile f x d α = f (x + α • d)

recall _root_.HasGradientAt.deriv_lineSearchObjective_apply [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {g x d : E} {t : ℝ} (hGrad : HasGradientAt f g (x + t • d)) :
    deriv (LineSearch.profile f x d) t = inner ℝ g d

recall _root_.deriv_lineSearchObjective_apply [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x d : E) (t : ℝ) (hDiff : DifferentiableAt ℝ f (x + t • d)) :
    deriv (LineSearch.profile f x d) t =
      inner ℝ (gradient f (x + t • d)) d

recall _root_.IsDescentDirectionAt.exists_localDecrease_lineSearchObjective [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x d : E} (h : IsDescentDirectionAt f x d) :
    ∃ δ > 0, ∀ α : ℝ, 0 < α → α < δ →
      LineSearch.profile f x d α < LineSearch.profile f x d 0

#check @LineSearch.profile_zero

#check @_root_.IsLineSearchStep

/-- The predicate `IsLineSearchStep` is proposition-valued, hence subsingleton. -/
instance isLineSearchStepSubsingleton [Add E] [SMul ℝ E] (f : E → ℝ) (x d : E) (α : ℝ) :
    Subsingleton (IsLineSearchStep f x d α) := inferInstance

recall _root_.isLineSearchStep_iff [Add E] [SMul ℝ E] (f : E → ℝ) (x d : E) (α : ℝ) :
    IsLineSearchStep f x d α ↔
      0 < α ∧ LineSearch.profile f x d α < LineSearch.profile f x d 0

#check @_root_.IsExactLineSearchStep

#check @_root_.isLineSearchStepOfIsExactLineSearchStep

/-- An exact line-search witness is proposition-valued, hence subsingleton. -/
instance isExactLineSearchStepSubsingleton [Add E] [SMul ℝ E] (f : E → ℝ) (x d : E) (α : ℝ) :
    Subsingleton (IsExactLineSearchStep f x d α) := inferInstance

recall _root_.isExactLineSearchStep_iff [Add E] [SMul ℝ E] (f : E → ℝ) (x d : E) (α : ℝ) :
    IsExactLineSearchStep f x d α ↔
      IsLineSearchStep f x d α ∧ IsMinOn (LineSearch.profile f x d) (Set.Ioi (0 : ℝ)) α

#check @_root_.IsInexactLineSearchStep

#check @_root_.IsInexactLineSearchStep.isLineSearchStep

/-- The predicate `IsInexactLineSearchStep` is proposition-valued, hence subsingleton. -/
instance isInexactLineSearchStepSubsingleton [Add E] [SMul ℝ E]
    (acceptable : ℝ → Prop) (f : E → ℝ) (x d : E) (α : ℝ) :
    Subsingleton (IsInexactLineSearchStep acceptable f x d α) := inferInstance

recall _root_.isInexactLineSearchStep_iff [Add E] [SMul ℝ E]
    (acceptable : ℝ → Prop) (f : E → ℝ) (x d : E) (α : ℝ) :
    IsInexactLineSearchStep acceptable f x d α ↔
      IsLineSearchStep f x d α ∧
        acceptable (LineSearch.profile f x d 0 - LineSearch.profile f x d α)
