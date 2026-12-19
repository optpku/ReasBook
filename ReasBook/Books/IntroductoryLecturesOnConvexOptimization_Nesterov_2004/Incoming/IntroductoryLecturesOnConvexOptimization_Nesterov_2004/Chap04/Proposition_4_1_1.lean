/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Theorem_1_4_20
import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix

open scoped Gradient

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Proposition_4_1_1.lean
Proposition 4.1.1. If `f` is `C²` at a local minimizer `xStar : ℝⁿ`, then the gradient
vanishes and the Hessian matrix is positive semidefinite at `xStar`. The matrix conclusion
follows by transporting positivity of the intrinsic Hessian operator to the standard
orthonormal basis via `Matrix.isPositive_toEuclideanLin_iff`. -/
#check (_root_.ConvexAnalysis.gradient_eq_zero_and_hessian_posSemidef_of_isLocalMin :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)),
    ContDiffAt ℝ 2 f xStar → IsLocalMin f xStar →
      ∇ f xStar = 0 ∧ (∇² f xStar).PosSemidef)
