/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_18
import ReasLib.Analysis.Convex.PolarSet

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_2_1.lean
Definition 5.4.2.1 takes `P(xBar)` to be the one-sided polar of the displacement set
`Q -ᵥ {xBar}`. Specializing to `E = EuclideanSpace ℝ (Fin n)` recovers the textbook
definition. -/
#check (@_root_.polarSetAt :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E], Set E → E → Set E)

#check (@_root_.mem_polarSetAt_iff :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} {xBar s : E},
    s ∈ _root_.polarSetAt Q xBar ↔ ∀ x ∈ Q, inner ℝ s (x - xBar) ≤ 1)
