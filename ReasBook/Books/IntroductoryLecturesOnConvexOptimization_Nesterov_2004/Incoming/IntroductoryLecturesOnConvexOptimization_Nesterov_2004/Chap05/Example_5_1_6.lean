/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_15
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Corollary_5_1_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_2_8
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_7
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import ReasLib.Analysis.Convex.SelfConcordance.Loewner

open scoped Gradient HessianLocalNorm

noncomputable section

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Example_5_1_6.lean
Example 5.1.6. At a point where the objective is `C³`, `fderiv ℝ (hessian f) x u`
is the directional third derivative operator `D³f(x)[u]`. Membership in `C22[L₃]`
bounds its operator norm by `L₃ ‖u‖`. Strong convexity gives
`σ₂ • 1 ≤ hessian f x`, so `‖v‖ ≤ ‖v‖[f; x] / √σ₂` in each direction `v`.
Applying the norm comparison to the direction and the two test slots gives the
Loewner bound with coefficient `L₃ / (σ₂ √σ₂)` times the Hessian local norm of `u`. -/
#check (@_root_.StrongConvexOn.fderiv_hessian_le_of_mem_C22 :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {σ2 : ℝ} {L3 : NNReal},
    StrongConvexOn Set.univ σ2 f → 0 < σ2 → f ∈ C22[L3] →
      ∀ {x u : E}, ContDiffAt ℝ 3 f x →
        fderiv ℝ (hessian f) x u ≤
          (((L3 : ℝ) / (σ2 * Real.sqrt σ2)) * ‖u‖[f; x]) • hessian f x)

namespace StrongConvexOn

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {σ2 : ℝ} {L3 : NNReal}

/-- Under global `C³` regularity, the Hessian bound gives the line-derivative
self-concordance condition on the whole space with modulus `L₃ / (2 σ₂ √σ₂)`. -/
theorem isSelfConcordantOnWith_of_mem_C22_contDiff
    (hf_strong : StrongConvexOn Set.univ σ2 f) (hσ2 : 0 < σ2) (hf_hessian : f ∈ C22[L3])
    (h_contDiff : ContDiff ℝ 3 f) :
    _root_.IsSelfConcordantOnWith Set.univ
      (strongConvexSelfConcordanceConstant σ2 L3) f :=
  _root_.IsSelfConcordantOnWith.iff_canonical.mpr
    (hf_strong.isSelfConcordantOnWith_of_mem_C22 hσ2 hf_hessian h_contDiff)

end StrongConvexOn
