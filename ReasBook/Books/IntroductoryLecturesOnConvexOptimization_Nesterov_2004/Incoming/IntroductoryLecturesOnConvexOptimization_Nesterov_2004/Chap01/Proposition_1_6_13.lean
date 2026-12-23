/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_2_6
import ReasLib.Analysis.Convergence.LinearIteration

section

universe u v

variable {𝕜 : Type u} {E : Type v} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Proposition_1_6_13.lean
Proposition 1.6.13 specializes this linear recurrence to ℝⁿ. The step estimate
‖A k (a k)‖ ≤ ‖A k‖ * ‖a k‖ from ContinuousLinearMap.le_opNorm and the uniform
bound ‖A k‖ ≤ 1 - q give ‖a (k + 1)‖ ≤ (1 - q) * ‖a k‖. Iterating gives
the geometric bound with initial coefficient ‖a 0‖. With the additional textbook
hypothesis 0 < q < 1, HasGeometricRateOfConvergence.tendsto_zero gives convergence to zero.
-/
#check (_root_.HasGeometricRateOfConvergence.of_linear_iteration :
  ∀ (q : ℝ) (A : ℕ → E →L[𝕜] E) (a : ℕ → E),
    (∀ k : ℕ, a (k + 1) = A k (a k)) →
    (∀ k : ℕ, ‖A k‖ ≤ 1 - q) →
    HasGeometricRateOfConvergence (fun k : ℕ ↦ ‖a k‖) q ‖a 0‖)

end
