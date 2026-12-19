/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_1
import ReasLib.Analysis.Normed.LinearMap

open scoped Matrix.Norms.L2Operator RealSymmetricMatrixSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ}

/- The operator norm induced by the chosen norm on `E` and the spectral norm on the real symmetric
matrices `𝕊^n` is the canonical norm on `E →L[ℝ] 𝕊^n`. Equality symmetry gives the source formula
with `‖A‖` on the left and the supremum of `‖A h‖` over the unit sphere on the right. -/
#check (_root_.ContinuousLinearMap.sSup_sphere_eq_norm :
  ∀ A : E →L[ℝ] 𝕊^n,
    sSup ((fun h : E ↦ ‖A h‖) '' Metric.sphere (0 : E) 1) = ‖A‖)

section

variable [FiniteDimensional ℝ E] [Nontrivial E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_49.lean
Definition 6.49 expresses the operator norm as the maximum of the ambient matrix spectral norm
of `A h` over unit vectors `h`. In finite dimensions the unit sphere is compact, and nontriviality
makes it nonempty. The spectral norm of `A h` is continuous in `h`, so its supremum is attained.
The norm on `𝕊^n` is inherited from the ambient matrix space with its L2 operator norm. -/
#check (_root_.ContinuousLinearMap.exists_norm_eq_on_unitSphere :
  ∀ A : E →L[ℝ] 𝕊^n,
    ∃ h ∈ Metric.sphere (0 : E) 1, ‖A‖ = ‖((A h : 𝕊^n) : Matrix (Fin n) (Fin n) ℝ)‖)

end
