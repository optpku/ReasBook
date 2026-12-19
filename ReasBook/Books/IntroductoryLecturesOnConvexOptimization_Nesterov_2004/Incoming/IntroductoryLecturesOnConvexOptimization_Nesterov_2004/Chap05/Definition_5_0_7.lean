/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_7

open scoped Gradient

universe u

/-
Domain design notes:

Primary domain:
* functions with Lipschitz-continuous Hessian on a real Hilbert space

Sampled owner-style declarations:
* `HasLipschitzContinuousHessian` in `ReasLib.Analysis.Calculus.Gradient.Hessian.Lipschitz`
* `HasLipschitzContinuousHessian.contDiff`
* `HasLipschitzContinuousHessian.norm_sub_le`
* the theorem-surface notation `f ∈ C22[M]`

Source/core/bridge triage:
* source-facing: the textbook class `C_M^{2,2}(ℝⁿ)`
* core/canonical: `HasLipschitzContinuousHessian M f`
* bridge/view: the theorem-surface notation `f ∈ C22[M]`, the `C²` projection
  `HasLipschitzContinuousHessian.contDiff`, and the Hessian-difference estimate
  `HasLipschitzContinuousHessian.norm_sub_le`

Primitive data:
* none; the class is a predicate on real-valued functions with a supplied Lipschitz bound

Derived API:
* the owner predicate `HasLipschitzContinuousHessian M f`
* the textbook notation `f ∈ C22[M]`
* the `C²` regularity projection
* the Hessian-difference estimate

The Chapter 4 bridge imports the shared ReasLib Hessian API. The textbook `ℝⁿ` statement is the specialization
`E = EuclideanSpace ℝ (Fin n)`. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_0_7.lean
Definition 5.0.7: the textbook class `C_M^{2,2}(ℝⁿ)` is represented in this project by the
canonical owner `HasLipschitzContinuousHessian M f`, written on theorem surfaces as
`f ∈ C22[M]`. Its defining consequences are the inherited `C²` regularity and the displayed
Hessian Lipschitz estimate `‖∇² f(x) - ∇² f(y)‖ ≤ M ‖x - y‖`. -/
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

#check (f ∈ C22[M] : Prop)

end
