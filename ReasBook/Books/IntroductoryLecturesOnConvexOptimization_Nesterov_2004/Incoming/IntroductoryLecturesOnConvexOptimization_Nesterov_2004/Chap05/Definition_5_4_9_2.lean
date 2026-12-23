/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Algorithms.EllipsoidComplexity

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_9_2.lean
Definition 5.4.9.2 specifies uniform bounds for the ellipsoid method's accuracy-indexed
iteration count, oracle arithmetic cost per iteration, and additional per-iteration overhead.
-/
#check (_root_.EllipsoidMethod.HasComplexityBounds :
  (ℝ → ℕ → ℕ) → (ℕ → ℕ → ℕ) → (ℕ → ℕ) → Prop)
