/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Optimization.Algorithms.GradientDescent.GradientNormRate
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Algorithm_2_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_23
import ReasLib.Optimization.Algorithms.GradientDescent.Descent
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_15
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_5

open scoped Gradient SmoothConvex

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_24.lean
The textbook statement specializes to `EuclideanSpace ℝ (Fin n)`. The proof splits off
`L = 0`, where every gradient vanishes. For `L > 0`, it starts the tail window at
`k = (T - 3) / 2`. The attained value at the global minimizer is the infimum of the range.
Sufficient decrease and the objective-gap bound `2 L ‖x0 - xStar‖² / (k + 4)` control the
tail minimum `g_{k,T}`. The midpoint product estimate gives the stated constant, and
attainment of the minimum supplies the index.
-/
#check (_root_.ConvexC1SeminormSmooth.exists_iterate_gradient_norm_sq_le :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {L : NNReal} {f : E → ℝ}
    (xStar : E) (x0 : E) {T : ℕ}
    (hf : f ∈ 𝓕[L, normSeminorm ℝ E]¹¹)
    (hxStar : IsMinOn f Set.univ xStar)
    (hT : 3 ≤ T),
    ∃ i ≤ T,
      ‖∇ f (gradient_method f (fun _ ↦ 1 / (L : ℝ)) x0 i)‖ ^ (2 : ℕ) ≤
        (16 * (L : ℝ) ^ (2 : ℕ) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
          ((T + 4 : ℝ) * (T + 6 : ℝ)))
