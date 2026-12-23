/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat

universe u

section

variable {E : Type u} [SeminormedAddGroup E]
variable (r : ℝ) (a : E)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_2.lean
Definition 7.2: the textbook norm ball `B_{‖·‖}(r)` centered at the origin is exactly the
canonical metric closed ball `Metric.closedBall (0 : E) r`. -/
#check (Metric.closedBall (0 : E) r : Set E)

/- Membership in the origin-centered norm ball is exactly the standard norm-bound characterization.
-/
#check (_root_.mem_closedBall_zero_iff : a ∈ Metric.closedBall (0 : E) r ↔ ‖a‖ ≤ r)

end
