/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_10
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import ReasLib.Analysis.Convex.HessianLocalNormSlice

open scoped Gradient

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_0_12.lean
Definition 5.0.12: the associated univariate function is the reciprocal of the square root of
the Hessian quadratic form of `f` in the direction `h`, along the line `t ↦ x + t • h`, with
domain consisting of those `t` for which `x + t • h ∈ dom` and the quadratic form is positive.
It is the restriction by `Set.restrict` of the reciprocal Hessian local norm along that line.
-/
#check (@_root_.associatedUnivariateFunction :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (dom : Set E) (f : E → ℝ) (x h : E),
    associatedUnivariateFunctionDomain dom f x h → ℝ)

#check (@_root_.associatedUnivariateFunctionDomain :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    Set E → (E → ℝ) → E → E → Set ℝ)

#check (@_root_.mem_associatedUnivariateFunctionDomain_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (dom : Set E) (f : E → ℝ) (x h : E) (t : ℝ),
    t ∈ associatedUnivariateFunctionDomain dom f x h ↔
      x + t • h ∈ dom ∧ 0 < ConvexAnalysis.hessianLocalNorm f (x + t • h) h)

#check (@_root_.mem_associatedUnivariateFunctionDomain_iff_hessian :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (dom : Set E) (f : E → ℝ) (x h : E) (t : ℝ),
    t ∈ associatedUnivariateFunctionDomain dom f x h ↔
      x + t • h ∈ dom ∧ 0 < inner ℝ h ((fderiv ℝ (∇ f) (x + t • h)) h))

#check (@_root_.associatedUnivariateFunction_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (dom : Set E) (f : E → ℝ) (x h : E)
    (t : associatedUnivariateFunctionDomain dom f x h),
    associatedUnivariateFunction dom f x h t =
      1 / ConvexAnalysis.hessianLocalNorm f (x + (t : ℝ) • h) h)

#check (@_root_.associatedUnivariateFunction_apply_eq_inv_sqrt_hessian :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (dom : Set E) (f : E → ℝ) (x h : E)
    (t : associatedUnivariateFunctionDomain dom f x h),
    associatedUnivariateFunction dom f x h t =
      1 / Real.sqrt (inner ℝ h ((fderiv ℝ (∇ f) (x + (t : ℝ) • h)) h)))

#check (@_root_.zero_mem_associatedUnivariateFunctionDomain :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {f : E → ℝ} {x h : E},
    x ∈ dom → 0 < inner ℝ h ((fderiv ℝ (∇ f) x) h) →
      (0 : ℝ) ∈ associatedUnivariateFunctionDomain dom f x h)
