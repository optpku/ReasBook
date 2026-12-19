/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_7

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_5_3.lean
Definition 1.5.3. The textbook class `C_M^{2,2}(ℝⁿ)` is the specialization to
`E = EuclideanSpace ℝ (Fin n)` of `HasLipschitzContinuousHessian M f`, written
`f ∈ C22[M]` and defined in `ReasLib.Analysis.Calculus.Gradient.Hessian.Lipschitz`.
Its defining conditions are global `C²` regularity and global `M`-Lipschitz continuity
of the second Fréchet derivative. On a real Hilbert space the operator Hessian satisfies
`‖∇² f(x) - ∇² f(y)‖ ≤ M ‖x - y‖`. -/
#check (@_root_.HasLipschitzContinuousHessian :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E], NNReal → (E → ℝ) → Prop)

#check (@_root_.HasLipschitzContinuousHessian.contDiff :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : NNReal} {f : E → ℝ} [HasLipschitzContinuousHessian M f], ContDiff ℝ 2 f)

#check (@_root_.HasLipschitzContinuousHessian.norm_sub_le :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {M : NNReal} {f : E → ℝ} (_ : f ∈ C22[M]) (x y : E),
    ‖hessian f x - hessian f y‖ ≤ (M : ℝ) * ‖x - y‖)

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {M : NNReal} {f : E → ℝ}

set_option linter.hashCommand false in
#check (f ∈ C22[M])

end
