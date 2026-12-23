/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_17
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Proposition_2_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_30
import ReasLib.Analysis.Convex.QuadraticRegularization.Optimality

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Proposition_2_14.lean
Proposition 2.14 bounds the sum of the squared distances from the minimizer of the
quadratically regularized objective to the center and to the original minimizer.
The textbook ℝⁿ statement is the specialization to `EuclideanSpace ℝ (Fin n)`.
-/
#check (_root_.ReasLib.Analysis.Convex.regularized_minimizer_sqdist_add_sqdist_le :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (hf_conv : ConvexOn ℝ Set.univ f)
    (xStar : E) (hxStar : IsMinOn f Set.univ xStar)
    (x0 xDeltaStar : E) {δ : ℝ} (hδ : 0 < δ)
    (hxDeltaStar : IsMinOn (quadraticallyRegularizedObjective f δ x0) Set.univ xDeltaStar),
    ‖xDeltaStar - x0‖ ^ 2 + ‖xDeltaStar - xStar‖ ^ 2 ≤ ‖x0 - xStar‖ ^ 2)

/-- If the reference radius `R₀` dominates the distance from `x₀` to a minimizer `xStar`, then
the minimizer of the quadratically regularized objective lies in the closed ball of radius `R₀`
centered at `x₀`. -/
theorem regularized_minimizer_norm_le_of_norm_le
    (f : E → ℝ) (hf_conv : ConvexOn ℝ Set.univ f)
    (xStar : E) (hxStar : IsMinOn f Set.univ xStar)
    (x0 xDeltaStar : E) {δ : ℝ} (hδ : 0 < δ)
    (hxDeltaStar : IsMinOn (quadraticallyRegularizedObjective f δ x0) Set.univ xDeltaStar)
    {R0 : ℝ} (hR0 : ‖x0 - xStar‖ ≤ R0) :
    ‖xDeltaStar - x0‖ ≤ R0 :=
  ReasLib.Analysis.Convex.regularized_minimizer_norm_le
    f hf_conv xStar hxStar x0 xDeltaStar hδ hxDeltaStar hR0
