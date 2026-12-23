/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_29
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import ReasLib.Analysis.Convex.CompositeOptimality

open scoped Gradient WithTopConvexAnalysis

universe u

/- The constrained subdifferential criterion uses an explicit gradient witness at the
feasible base point. The variational inequality expresses the same lower-support condition
directly in real values. Both apply in complete real inner-product spaces, with convexity
of Q supplied by convexity of the summands on Q. -/

#check (_root_.ConvexOn.isMinOn_add_iff_neg_gradient_mem_constrainedSubdifferential :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {f Ψ : E → ℝ} {xStar g : E},
    ConvexOn ℝ Q f → ConvexOn ℝ Q Ψ → (xStar ∈ Q) → HasGradientAt f g xStar →
      (IsMinOn (f + Ψ) Q xStar ↔
        -g ∈ ∂[Q] (fun x ↦ (Ψ x : WithTop ℝ))(xStar)))

#check (_root_.ConvexOn.isMinOn_add_iff_variational_inequality_of_hasGradientAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {f Ψ : E → ℝ} {xStar g : E},
    ConvexOn ℝ Q f → ConvexOn ℝ Q Ψ → (xStar ∈ Q) → HasGradientAt f g xStar →
      (IsMinOn (f + Ψ) Q xStar ↔
        ∀ x ∈ Q, inner ℝ g (x - xStar) + Ψ x ≥ Ψ xStar))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_23.lean
Theorem 3.1.23. A feasible point `xStar` minimizes the sum of two real-valued convex functions `f` and
`Ψ` on `Q`, with `f` differentiable at `xStar`, exactly when
`⟪∇ f xStar, x - xStar⟫ + Ψ x ≥ Ψ xStar` for every `x ∈ Q`.
The canonical-gradient form uses the gradient witness from pointwise differentiability. -/
#check (_root_.ConvexOn.isMinOn_add_iff_gradient_variational_inequality :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {f Ψ : E → ℝ},
    ConvexOn ℝ Q f → ConvexOn ℝ Q Ψ → ∀ {xStar : E},
      xStar ∈ Q → DifferentiableAt ℝ f xStar →
      (IsMinOn (f + Ψ) Q xStar ↔
        ∀ x ∈ Q, inner ℝ (∇ f xStar) (x - xStar) + Ψ x ≥ Ψ xStar))
