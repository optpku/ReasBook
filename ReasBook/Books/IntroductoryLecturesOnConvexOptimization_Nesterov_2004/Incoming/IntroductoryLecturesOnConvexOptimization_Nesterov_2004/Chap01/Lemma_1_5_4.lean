/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_5_2
import ReasLib.Analysis.Calculus.Gradient.Lipschitz

open scoped Gradient

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {L : NNReal} {f : E → ℝ}

/-- A differentiable gradient is globally `L`-Lipschitz when the Hessian has operator norm
at most `L` everywhere. -/
theorem lipschitzGradient_of_norm_hessian_le
    (hgrad : Differentiable ℝ (∇ f))
    (hbound : ∀ x : E, ‖hessian f x‖ ≤ (L : ℝ)) :
    LipschitzWith L (∇ f) :=
  lipschitzWith_gradient_of_norm_hessian_le hgrad hbound

/-- A twice continuously differentiable real-valued function has a differentiable gradient. -/
theorem differentiable_gradient_of_contDiff_two
    (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (∇ f) :=
  hf.differentiable_gradient_of_two

#check (_root_.lipschitzWith_gradient_of_norm_hessian_le :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : NNReal} {f : E → ℝ}, Differentiable ℝ (∇ f) →
      (∀ x : E, ‖hessian f x‖ ≤ (L : ℝ)) → LipschitzWith L (∇ f))

#check (_root_.lipschitzWith_gradient_iff_norm_hessian_le :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : NNReal} {f : E → ℝ}, Differentiable ℝ (∇ f) →
      (LipschitzWith L (∇ f) ↔ ∀ x : E, ‖hessian f x‖ ≤ (L : ℝ)))

#check (_root_.ContDiff.differentiable_gradient_of_two :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ}, ContDiff ℝ 2 f → Differentiable ℝ (∇ f))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Lemma_1_5_4.lean
Lemma 1.5.4 characterizes a globally `L`-Lipschitz gradient by the pointwise operator-norm bound
`‖∇² f(x)‖ ≤ L` for a twice continuously differentiable function. Here `hessian f x` is the
intrinsic Hessian from Definition 1.4.16, and `LipschitzWith L (∇ f)` is the gradient condition
from Definition 1.5.2. Specializing the real Hilbert space `E` to `EuclideanSpace ℝ (Fin n)`
recovers the textbook `ℝⁿ` formulation. -/
#check (_root_.ContDiff.lipschitzWith_gradient_iff_norm_hessian_le :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : NNReal} {f : E → ℝ}, ContDiff ℝ 2 f →
      (LipschitzWith L (∇ f) ↔ ∀ x : E, ‖hessian f x‖ ≤ (L : ℝ)))
