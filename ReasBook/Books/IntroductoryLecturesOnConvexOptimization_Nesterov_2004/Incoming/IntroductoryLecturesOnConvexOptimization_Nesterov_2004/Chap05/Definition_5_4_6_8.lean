/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_9
import ReasLib.Analysis.Convex.SelfConcordance

export ConvexAnalysis
  (sigmaThree sigmaThree_def sigmaThree_nonneg sqrt_sigmaThree sigmaThree_eq_inner_hessian)

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_6_8.lean
Definition 5.4.6.8 defines σ₃ at x in direction h as the square of the Hessian local norm. -/
#check (ConvexAnalysis.sigmaThree :
  ∀ {E₁ : Type u} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁],
    (E₁ → ℝ) → E₁ → E₁ → ℝ)

#check (ConvexAnalysis.sigmaThree_def :
  ∀ {E₁ : Type u} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁],
    ∀ (F : E₁ → ℝ) (x h : E₁), sigmaThree F x h = hessianLocalNorm F x h ^ (2 : ℕ))

#check (ConvexAnalysis.sigmaThree_nonneg :
  ∀ {E₁ : Type u} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁],
    ∀ (F : E₁ → ℝ) (x h : E₁), 0 ≤ sigmaThree F x h)

#check (ConvexAnalysis.sqrt_sigmaThree :
  ∀ {E₁ : Type u} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁],
    ∀ (F : E₁ → ℝ) (x h : E₁), Real.sqrt (sigmaThree F x h) = hessianLocalNorm F x h)

#check (ConvexAnalysis.sigmaThree_eq_inner_hessian :
  ∀ {E₁ : Type u} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁],
    ∀ (F : E₁ → ℝ) (x h : E₁), 0 ≤ inner ℝ h (hessian F x h) →
      sigmaThree F x h = inner ℝ h (hessian F x h))
