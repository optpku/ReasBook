/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_6
import ReasLib.Analysis.Convex.SeminormSmooth.Hessian

open InnerProductSpace
open scoped SmoothConvex

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Definition_2_7.lean
Definition 2.7 defines the class `𝓕[L, p]²¹` on a finite-dimensional real inner-product
space by membership in `𝓕[L, p]¹¹` and twice continuous differentiability. The class
inherits whole-space convexity and the gradient Lipschitz bound measured by `p` and its
dual norm. Theorem 2.6 characterizes membership by global `C²` regularity and the
two-sided Hessian quadratic-form bounds. The textbook class `𝓕_L^{2,1}(ℝⁿ)` is the
Euclidean specialization `p = normSeminorm ℝ E`. -/
#check (@_root_.ConvexC2SeminormSmooth :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (p : Seminorm ℝ E) [Seminorm.IsNorm p] (L : NNReal) (f : E → ℝ),
    Prop)

#check (@_root_.mem_F21_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {p : Seminorm ℝ E} [Seminorm.IsNorm p] {L : NNReal} {f : E → ℝ},
    f ∈ 𝓕[L, p]²¹ ↔ ConvexC2SeminormSmooth p L f)

#check (@_root_.ConvexC2SeminormSmooth.objective_mem :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {p : Seminorm ℝ E} [Seminorm.IsNorm p] {L : NNReal} {f : E → ℝ},
    ConvexC2SeminormSmooth p L f → f ∈ 𝓕[L, p]¹¹)

#check (@_root_.ConvexC2SeminormSmooth.contDiff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {p : Seminorm ℝ E} [Seminorm.IsNorm p] {L : NNReal} {f : E → ℝ},
    ConvexC2SeminormSmooth p L f → ContDiff ℝ 2 f)

#check (@_root_.ConvexC2SeminormSmooth.iff_contDiff_and_hessian_quadratic_form_bounded :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {p : Seminorm ℝ E} [Seminorm.IsNorm p] {L : NNReal} {f : E → ℝ},
    ConvexC2SeminormSmooth p L f ↔ ContDiff ℝ 2 f ∧
      ∀ x h : E, 0 ≤ inner ℝ (hessian f x h) h ∧
        inner ℝ (hessian f x h) h ≤ (L : ℝ) * (p h) ^ 2)

#check (@_root_.ConvexC2SeminormSmooth.hessian_quadratic_form_bounded :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {p : Seminorm ℝ E} [Seminorm.IsNorm p] {L : NNReal} {f : E → ℝ},
    ConvexC2SeminormSmooth p L f → ∀ x h : E,
      0 ≤ inner ℝ (hessian f x h) h ∧
        inner ℝ (hessian f x h) h ≤ (L : ℝ) * (p h) ^ 2)

#check (@_root_.ConvexC2SeminormSmooth.iff_contDiff_and_hessian_quadratic_form_bounded :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {p : Seminorm ℝ E} [Seminorm.IsNorm p] {L : NNReal} {f : E → ℝ},
    f ∈ 𝓕[L, p]²¹ ↔ ContDiff ℝ 2 f ∧
      ∀ x h : E, 0 ≤ inner ℝ (hessian f x h) h ∧
        inner ℝ (hessian f x h) h ≤ (L : ℝ) * (p h) ^ 2)
