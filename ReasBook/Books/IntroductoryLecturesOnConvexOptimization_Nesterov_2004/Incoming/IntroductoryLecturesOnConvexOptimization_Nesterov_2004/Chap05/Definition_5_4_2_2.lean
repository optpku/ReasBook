/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_2_1
import ReasLib.Analysis.Convex.PolarSet.Volume

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_2_2.lean
Definition 5.4.2.2 assigns to an interior point `x` of `Q` the real-valued volume of the
based polar body `P(x) = {s | ∀ y ∈ Q, ⟪s, y - x⟫ ≤ 1}`. Specializing to
`E = EuclideanSpace ℝ (Fin n)` recovers the textbook Lebesgue-volume definition on `ℝⁿ`.
In the textbook application, `Q` is later assumed proper and convex. -/
#check (@_root_.universalBarrierVolume :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    (Q : Set E) → interior Q → ℝ)
