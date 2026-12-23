/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_44
import ReasLib.Analysis.Convex.Subdifferential.Positivity

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_81.lean
Strict positivity on Q requires the pairwise nonnegativity inequality for every
pair of points in Q and every whole-space subgradient at the first point. -/
#check (@_root_.StrictlyPositiveOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    Set E → (E → ℝ) → Prop)

#check (@_root_.StrictlyPositiveOn.inequality :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} {f : E → ℝ}, StrictlyPositiveOn Q f →
    ∀ {x y g : E}, x ∈ Q → y ∈ Q → g ∈ subdifferentialWithin Set.univ f x →
      0 ≤ f y + f x + inner ℝ g (y - x))
