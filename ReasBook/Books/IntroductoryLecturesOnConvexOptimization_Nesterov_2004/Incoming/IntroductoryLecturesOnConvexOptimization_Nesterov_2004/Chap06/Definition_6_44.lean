/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_41
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_42
import ReasLib.Analysis.Matrix.Schatten

open scoped RealSymmetricMatrixSpace

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_44.lean
Definition 6.44 defines the smoothing functional on real symmetric matrices by
`F_p(X) = (1 / 2) ‖λ(X)‖_(2p)^2 = (1 / 2) (π_{2p}(X))^(1 / p)` for a positive
integer `p`. Diagonalization identifies the sum of the `2p`-th powers of the
absolute eigenvalues with `π_{2p}(X) = Trace(X^(2p))`. -/
#check (_root_.squaredLpMatrixNormSmoothing :
  ∀ {n : ℕ}, ℕ+ → 𝕊^n → ℝ)

#check (_root_.squaredLpMatrixNormSmoothing_eq_half_rpow_powerTrace :
  ∀ {n : ℕ} (p : ℕ+) (X : 𝕊^n),
    squaredLpMatrixNormSmoothing p X =
      (1 / 2 : ℝ) * Real.rpow (π[2 * (p : ℕ)] X) (1 / (p : ℝ)))
