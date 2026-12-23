/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Algorithm_4_2_extra_1

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ}

namespace ConjugateGradientRun

/-- The normalized directional derivative `⟪g_k, d_k⟫ / ‖g_k‖²`
appearing in the Fletcher-Reeves descent estimate. -/
def directionRatio (method : ConjugateGradientRun E f) (k : ℕ) : ℝ :=
  inner ℝ (method.g k) (method.d k) / ‖method.g k‖ ^ (2 : ℕ)

end ConjugateGradientRun

end
