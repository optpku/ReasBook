/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Normed.QuadraticBounds

universe u

/- The two comparisons in Nesterov's Lemma 2.4 use weights `α` and `1 - α`
on a seminormed additive group. The affine bound follows from square nonnegativity
for arbitrary real `α`. The distance bound uses the triangle inequality and the
nonnegative factor `α * (1 - α)` on the closed unit interval. -/
#check (_root_.weighted_norm_sum_sq_le :
  ∀ {E : Type u} [SeminormedAddGroup E] (x y : E) (α : ℝ),
    α * (1 - α) * (‖x‖ + ‖y‖) ^ 2 ≤ α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2)

#check (_root_.weighted_norm_sub_sq_le :
  ∀ {E : Type u} [SeminormedAddGroup E] (x y : E) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
    α * (1 - α) * ‖x - y‖ ^ 2 ≤ α * (1 - α) * (‖x‖ + ‖y‖) ^ 2)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Lemma_2_4.lean
Lemma 2.4 gives both comparisons in order, with the weighted square of the sum
of the norms as the intermediate term. -/
#check (_root_.weighted_norm_sq_bounds :
  ∀ {E : Type u} [SeminormedAddGroup E] (x y : E) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
    α * (1 - α) * ‖x - y‖ ^ 2 ≤ α * (1 - α) * (‖x‖ + ‖y‖) ^ 2 ∧
      α * (1 - α) * (‖x‖ + ‖y‖) ^ 2 ≤ α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2)
