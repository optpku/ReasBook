/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convergence.SuperlinearErrorBound

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_2_7.lean
Definition 1.2.7. A real error sequence has a quadratic rate if a single positive coefficient
`c` bounds every next error by `c * (r k)^2`. This is the lagged superlinear error bound
with lag and starting index both zero.
-/
#check (_root_.HasEventuallySuperlinearErrorBound.exists_pos_quadratic_iff :
  ∀ r : ℕ → ℝ,
    (∃ c : ℝ, 0 < c ∧ HasEventuallySuperlinearErrorBound r 0 c 0) ↔
      (∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, r (k + 1) ≤ c * (r k)^2))
