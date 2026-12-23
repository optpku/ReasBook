/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_3
import ReasLib.Analysis.Matrix.PosSemidefCone

open scoped RealSymmetricMatrixSpace

/- In the real symmetric matrix space `𝕊^n` of Definition 5.4.4.1, the cone
`𝕊^n₊` of Definition 5.4.4.3 consists of matrices satisfying `Matrix.PosSemidef`.
Cone membership can also be expressed by nonnegativity of the quadratic form,
as in `Matrix.isPositive_toEuclideanLin_iff`. The two companion checks give
closedness and convexity separately. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_4_4_1.lean
Theorem 5.4.4.1 states that the cone `𝕊^n₊` of positive semidefinite real symmetric
`n × n` matrices is a closed convex set. -/
#check (_root_.positiveSemidefiniteCone_isClosed_convex :
  ∀ n : ℕ, IsClosed (𝕊^n₊) ∧ Convex ℝ (𝕊^n₊))

#check (_root_.positiveSemidefiniteCone_isClosed : ∀ n : ℕ, IsClosed (𝕊^n₊))
#check (_root_.positiveSemidefiniteCone_convex : ∀ n : ℕ, Convex ℝ (𝕊^n₊))
