/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_9_7
import ReasLib.Analysis.Calculus.Gradient.Hessian.ProdSlice

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_9_8.lean
Definition 5.4.9.8. For twice differentiable `f(y, t)`, the textbook blocks are
`h₁₁(y, t) = ∇²_{yy} f(y, t)`, `h₁₂(y, t) = ∇²_{yt} f(y, t)`, and
`h₂₂(y, t) = ∂²_{tt} f(y, t)`. The first block is the operator Hessian of the
fixed-`t` slice. The mixed block differentiates the first auxiliary derivative
in `t` at fixed `y`. The scalar block takes two ordinary derivatives at fixed
`y`. The formal operators are total and the scalar block is available for
arbitrary `E`. The `SecondOrderDerivativeBlocks` scope provides
`h₁₁[f](y, t)`, `h₁₂[f](y, t)`, and `h₂₂[f](y, t)`. -/
#check (@_root_.ReasLib.prodHessian11 :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E × ℝ → ℝ) → E → ℝ → (E →L[ℝ] E))

#check (@_root_.ReasLib.prodHessian12 :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E × ℝ → ℝ) → E → ℝ → E)

#check (@_root_.ReasLib.prodHessian22 :
  ∀ {E : Type u}, (E × ℝ → ℝ) → E → ℝ → ℝ)

#check (@_root_.secondOrderDerivativeBlock11_def :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E × ℝ → ℝ) (y : E) (t : ℝ),
    ReasLib.prodHessian11 f y t = fderiv ℝ (fun y' ↦ _root_.auxiliaryGradient f y' t) y)

#check (@_root_.secondOrderDerivativeBlock12_def :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E × ℝ → ℝ) (y : E) (t : ℝ),
    ReasLib.prodHessian12 f y t = deriv (fun t' ↦ _root_.auxiliaryGradient f y t') t)

#check (@_root_.secondOrderDerivativeBlock22_def :
  ∀ {E : Type u} (f : E × ℝ → ℝ) (y : E) (t : ℝ),
    ReasLib.prodHessian22 f y t = deriv (fun t' ↦ _root_.auxiliaryTimeDerivative f y t') t)
