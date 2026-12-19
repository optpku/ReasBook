/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Proposition_3_34
import ReasLib.Optimization.BestValue.PointwiseGrowth

open scoped PointwiseGrowthFunction

universe u

section

variable {X : Type u} [MetricSpace X] {Q : Set X}

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_26.lean
Lemma 3.26 bounds the best sampled objective-value gap above `f xStar` over the
feasible samples `x₀, …, x_k` by the pointwise growth function of the restricted
objective, evaluated at the best sampled distance to `xStar`. The growth function
takes values in `WithTop ℝ` so that unbounded growth on the closed ball is represented
by `⊤`. This holds for any reference point in `Q` and recovers the textbook minimizer
formulation when `xStar` is optimal on `Q`. The shared estimate combines the monotone
modulus bound for the two prefix minima with the pointwise growth bound at each
sample's distance. -/
#check (_root_.best_value_gap_le_pointwiseGrowthFunction_at_best_dist :
    ∀ (f : ↥Q → ℝ) (xSeq : ℕ → ↥Q) (xStar : ↥Q) (k : ℕ),
      ((bestFunctionValueUpTo (fun i ↦ f (xSeq i)) k - f xStar : ℝ) : WithTop ℝ) ≤
        ω[f; xStar] (bestRadiusUpTo (fun i ↦ dist (xSeq i) xStar) k))

end
