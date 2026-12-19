/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Proposition_3_1_1_3
import ReasLib.Analysis.Seminorm.Convex

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_6.lean
The textbook statement on `ℝⁿ` is the specialization to `E = EuclideanSpace ℝ (Fin n)`.
The ambient norm determines the topology on `E`, and `p` is an arbitrary seminorm.
Closedness and convexity of the epigraph require no separation hypothesis on `p`.
-/
#check (_root_.Seminorm.closedConvexFunction :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : Seminorm ℝ E), ClosedConvexFunction (fun x : E ↦ (p x : WithTop ℝ)))
