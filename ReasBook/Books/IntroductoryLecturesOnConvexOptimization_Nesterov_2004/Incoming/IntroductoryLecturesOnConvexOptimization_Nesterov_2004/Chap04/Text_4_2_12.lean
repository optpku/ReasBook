/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Algorithm_1_7_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Lemma_1_5_11
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_15
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_7
import ReasLib.Optimization.Algorithms.Newton.GradientDecrease

open scoped Gradient

universe u

#check (@_root_.Newton.quadraticGradientRegion :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → ℝ → NNReal → Set E)

#check (@_root_.Newton.mem_quadraticGradientRegion_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {σ2 : ℝ} {L3 : NNReal} {x : E},
    x ∈ Newton.quadraticGradientRegion f σ2 L3 ↔ 4 * (L3 : ℝ) * ‖∇ f x‖ ≤ σ2 ^ (2 : ℕ))

#check (@_root_.StrongConvexOn.newtonPoint :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {σ2 : ℝ} {f : E → ℝ},
    StrongConvexOn Set.univ σ2 f → 0 < σ2 → ContDiff ℝ 2 f →
      E → NewtonSystem.AdmissiblePoint (∇ f))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_12.lean
Text 4.2.12. For a function in `C22[L₃]` with positive whole-space strong-convexity modulus
`σ₂`, the gradient norm after a Newton step from `𝒬_g = {x : 4 L₃ ‖∇ f(x)‖ ≤ σ₂²}`
is at most `(4 L₃ / σ₂²) ‖∇ f(x)‖²`. The multiplication form gives the whole space
when `L₃ = 0`. The textbook dual norm is identified with the ambient Hilbert norm.

The Hessian quadratic-form criterion expresses the lower bound from Definition 2.15
as strong convexity. Strong convexity and twice continuous differentiability alone
ensure admissibility for the system `∇ f = 0`. The proof uses the integral Hessian
remainder and the `L₃`-Lipschitz bound to control the gradient after the step, and
strong convexity gives the inverse Hessian norm bound `σ₂⁻¹`. -/
#check (@_root_.StrongConvexOn.norm_gradient_newtonStep_le_of_mem_region :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {σ2 : ℝ} {L3 : NNReal} {f : E → ℝ}
    (hf : StrongConvexOn Set.univ σ2 f) (hσ2 : 0 < σ2) (hf_hessian : f ∈ C22[L3])
    (x : E) (_ : x ∈ Newton.quadraticGradientRegion f σ2 L3),
    ‖∇ f (NewtonSystem.step (∇ f) (hf.newtonPoint hσ2 hf_hessian.contDiff x))‖ ≤
      (4 * (L3 : ℝ) / σ2 ^ (2 : ℕ)) * ‖∇ f x‖ ^ (2 : ℕ))
