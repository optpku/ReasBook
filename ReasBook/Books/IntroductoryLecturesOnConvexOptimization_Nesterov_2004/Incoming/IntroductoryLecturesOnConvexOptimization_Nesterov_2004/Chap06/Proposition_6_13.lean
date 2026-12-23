/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_1_6
import ReasLib.Analysis.Matrix.OperatorNorm.Gram

open Matrix
open scoped Matrix.Norms.L2Operator

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_13.lean
Proposition 6.13. The Euclidean operator norm of a real matrix is the square root of the
largest spectral value of its Gram matrix. For nonzero column dimension, the square of
the norm is the maximum of the Rayleigh quotient `xᵀ (Aᵀ * A) x` over the unit sphere.
For zero columns the norm and the spectral supremum are both zero. -/
#check (_root_.l2OperatorNorm_eq_sqrt_sSup_spectrum_transpose_mul_self :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
    ‖A‖ = Real.sqrt (λ_max((Aᵀ * A : Matrix (Fin n) (Fin n) ℝ))))

/- Unfolding `λ_max` gives the real spectrum-supremum form. -/
#check (_root_.l2OperatorNorm_eq_sqrt_sSup_spectrum_transpose_mul_self :
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
    ‖A‖ = Real.sqrt (sSup (spectrum ℝ (Aᵀ * A))))
