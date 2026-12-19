/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_8
import ReasLib.Analysis.Optimization.CubicObjective
import ReasLib.Analysis.Optimization.SublevelRadius

universe u

variable {E : Type u} [NormedAddCommGroup E]
variable (f : E → ℝ) (x0 : E) (D : ℝ)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_2_16.lean
Definition 4.2.16: the textbook radius `D` is the attained maximum of the distances
from `x₀` on the initial sublevel set `𝓛[f]((f x₀)) = {x | f x ≤ f x₀}`.
The distance image records which radii are realized on that set, and
`IsGreatest (initialSublevelDistanceSet f x₀) D` states both attainment and the upper bound. -/
#check (_root_.IsGreatest (_root_.initialSublevelDistanceSet f x0) D : Prop)

#check (@_root_.cubicallyRegularizedObjective : ∀ {E : Type u} [NormedAddCommGroup E],
    (E → ℝ) → ℝ → E → E → ℝ)
#check (@_root_.initialSublevelDistanceSet : ∀ {E : Type u} [NormedAddCommGroup E],
    (E → ℝ) → E → Set ℝ)
#check (@_root_.cubicallyRegularizedObjective_apply : ∀ {E : Type u} [NormedAddCommGroup E]
    (f : E → ℝ) (δ : ℝ) (x0 x : E),
    _root_.cubicallyRegularizedObjective f δ x0 x =
      f x + (δ / 3) * ‖x - x0‖ ^ (3 : ℕ))
