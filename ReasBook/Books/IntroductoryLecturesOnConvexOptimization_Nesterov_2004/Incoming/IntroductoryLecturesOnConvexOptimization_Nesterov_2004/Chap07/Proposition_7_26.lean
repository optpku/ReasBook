/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_1
import ReasLib.Optimization.Optimality.QuadraticGapAccuracy

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Proposition_7_26.lean
Proposition 7.26 bounds the objective value at an iterate meeting the square-root threshold.
The threshold makes the stagewise relative gap coefficient at most `δ`, so a nonnegative
reference value suffices for the one-sided estimate.
-/
#check (_root_.ReasLib.Optimization.Optimality.upper_value_le_of_log_quadratic_iteration_gap :
  ∀ {Q : Type u}
    (f_p : Q → ℝ) (δ r fStar : ℝ) (x : ℕ → Q) {k : ℕ}
    (_hδ : 0 < δ) (_hr : 1 < r) (_hfStar_nonneg : 0 ≤ fStar)
    (_hgap :
      ∀ n : ℕ,
        1 ≤ n →
          f_p (x n) - fStar ≤
            ((16 : ℝ) * (1 + δ) * r * Real.log r) / (δ * (n : ℝ) * (n + 1)) * fStar)
    (_hk : (4 / δ) * Real.sqrt ((1 + δ) * r * Real.log r) ≤ (k : ℝ)),
    f_p (x k) ≤ (1 + δ) * fStar)

/- A positive reference value and the lower bound on the attained objective value give
the two-sided `IsRelativeAccuracy` form of the same iteration bound. -/
#check (_root_.ReasLib.Optimization.Optimality.isRelativeAccuracy_of_log_quadratic_iteration_gap :
  ∀ {Q : Type u}
    (f_p : Q → ℝ) (δ r fStar : ℝ) (x : ℕ → Q) {k : ℕ}
    (_hδ : 0 < δ) (_hr : 1 < r) (_hfStar_pos : 0 < fStar)
    (_hgap :
      ∀ n : ℕ,
        1 ≤ n →
          f_p (x n) - fStar ≤
            ((16 : ℝ) * (1 + δ) * r * Real.log r) / (δ * (n : ℝ) * (n + 1)) * fStar)
    (_hk : (4 / δ) * Real.sqrt ((1 + δ) * r * Real.log r) ≤ (k : ℝ))
    (_hfStar_le : fStar ≤ f_p (x k)),
    _root_.IsRelativeAccuracy fStar δ (f_p (x k)))
