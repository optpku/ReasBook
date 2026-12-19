/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Algorithm_2_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Lemma_1_5_10
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Lemma_1_6_6
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Theorem_1_4_13
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_5
import ReasLib.Optimization.Algorithms.GradientDescent.Rate

open scoped Gradient SmoothConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : NNReal} {f : E → ℝ}

section

variable [CompleteSpace E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_15.lean
The textbook range is 0 < h < 2 / L. At either endpoint of the closed interval,
the correction factor h * (2 - L * h) vanishes. -/
#check (_root_.gradientMethod_objective_gap_le_explicit_rate :
    ∀ (hconv : ConvexOn ℝ Set.univ f)
    (hf_C1 : ContDiff ℝ 1 f)
    (hgrad : LipschitzWith L (∇ f))
    (xStar : E) (hxStar : IsMinOn f Set.univ xStar)
    (h : ℝ) (hh_nonneg : 0 ≤ h) (hh_le : h ≤ 2 / (L : ℝ))
    (x0 : E) (k : ℕ),
    f (gradientMethod (fun _ ↦ h) f x0 k) - f xStar ≤
      (2 * (f x0 - f xStar) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
        (2 * ‖x0 - xStar‖ ^ (2 : ℕ) +
          h * (2 - (L : ℝ) * h) * (k : ℝ) * (f x0 - f xStar)))

end

section

variable [FiniteDimensional ℝ E]

/- In finite dimensions, smooth-convex membership supplies the intrinsic hypotheses. -/
#check (ConvexC1SeminormSmooth.gradientMethod_objective_gap_le_explicit_rate_of_mem_F11 :
    ∀ (hf : f ∈ 𝓕[L, normSeminorm ℝ E]¹¹)
    (xStar : E) (hxStar : IsMinOn f Set.univ xStar)
    (h : ℝ) (hh_nonneg : 0 ≤ h) (hh_le : h ≤ 2 / (L : ℝ))
    (x0 : E) (k : ℕ),
    f (gradientMethod (fun _ ↦ h) f x0 k) - f xStar ≤
      (2 * (f x0 - f xStar) * ‖x0 - xStar‖ ^ (2 : ℕ)) /
        (2 * ‖x0 - xStar‖ ^ (2 : ℕ) +
          h * (2 - (L : ℝ) * h) * (k : ℝ) * (f x0 - f xStar)))

end
