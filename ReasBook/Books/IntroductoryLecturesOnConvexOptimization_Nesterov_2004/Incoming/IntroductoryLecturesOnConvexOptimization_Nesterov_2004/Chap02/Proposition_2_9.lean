/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Algorithm_2_2

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Proposition_2_9.lean
Proposition 2.9 gives the scalar coefficient law `L * α_k^2 = (1 - α_k) γ_k + α_k μ`.
The textbook's step-size notation is obtained by substituting `L = 1 / ω`.

The law is a field of `ReasLib.Optimization.AcceleratedGradientRecurrence`, which bundles
the sequences `(x_k, y_k, v_k, α_k, γ_k)` on a real Hilbert space with parameters
`L`, `μ`, `x0`, and `gamma0`. The chapter's `OptimalMethodRecurrence.alpha_equation`
expresses the same law. Algorithm 2.3 proves it for its recursive sequences in
`constantStepSchemeIAlpha_equation` and packages those sequences into the recurrence in
`constantStepSchemeIToOptimalMethodRecurrence`. -/
#check (@_root_.ReasLib.Optimization.AcceleratedGradientRecurrence.alpha_equation :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L mu : ℝ} {x0 : E} {gamma0 : ℝ}
    (method : _root_.ReasLib.Optimization.AcceleratedGradientRecurrence f L mu x0 gamma0)
    (k : ℕ),
    L * method.alpha k ^ (2 : ℕ) = (1 - method.alpha k) * method.gamma k + method.alpha k * mu)
