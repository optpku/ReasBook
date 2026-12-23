/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.ObjectiveShift

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_94.lean
Definition 7.94 uses the restriction of the ambient shifted objective to a feasible set `Q`
along `Subtype.val : Q → E`. The radius bound `‖x - x₀‖ ≤ R` for `x ∈ Q` motivates
the constant shift `2 * L * R`. The ambient formula requires only `φ`, `x₀`, `L`, and `R`.
-/
#check (_root_.Optimization.shiftedObjective :
  ∀ {E : Type u}, (E → ℝ) → E → ℝ → ℝ → E → ℝ)

#check (_root_.Optimization.shiftedObjective_def :
  ∀ {E : Type u} (φ : E → ℝ) (x₀ : E) (L R : ℝ),
    _root_.Optimization.shiftedObjective φ x₀ L R = fun x ↦ φ x - φ x₀ + 2 * L * R)

#check (_root_.Optimization.shiftedObjective_apply :
  ∀ {E : Type u} (φ : E → ℝ) (x₀ x : E) (L R : ℝ),
    _root_.Optimization.shiftedObjective φ x₀ L R x = φ x - φ x₀ + 2 * L * R)

#check (_root_.Optimization.shiftedObjective_basePoint :
  ∀ {E : Type u} (φ : E → ℝ) (x₀ : E) (L R : ℝ),
    _root_.Optimization.shiftedObjective φ x₀ L R x₀ = 2 * L * R)
