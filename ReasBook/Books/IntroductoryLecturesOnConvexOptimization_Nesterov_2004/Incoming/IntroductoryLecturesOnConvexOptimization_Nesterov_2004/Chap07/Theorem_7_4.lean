/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_9
import ReasLib.Optimization.Algorithms.Subgradient.DirectStructure

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Theorem_7_4.lean
Theorem 7.4 [Chapter7_1.json:27] converts the stagewise estimate for the Euclidean
direct-structure scheme at the a priori radius into a one-sided relative-value
bound. At the natural floor of `2 / (α² * δ)`, the stagewise coefficient is at
most `δ`. The greatest lower bound of the objective's range and the stagewise
estimate together imply the nonnegativity needed to scale this comparison.
-/
#check (_root_.ReasLib.Optimization.DirectStructure.value_le_one_add_mul_optimal_value :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (S : ℕ → ℝ → EuclideanSpace ℝ (Fin n))
    (x0 : EuclideanSpace ℝ (Fin n)) (α γ0 δ fStar : ℝ)
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hα : 0 < α) (hγ0 : 0 < γ0) (hδ : 0 < δ) (hδ_lt_one : δ < 1)
    (hOptimalValue : IsGLB (Set.range f) fStar)
    (hEstimate :
      ∀ k : ℕ,
        f (S k (aPrioriRadiusEstimate f γ0 x0)) ≤
          fStar + (2 / (α ^ (2 : ℕ) * (k + 1 : ℝ))) * fStar),
    f (S (Nat.floor (2 / (α ^ (2 : ℕ) * δ))) (aPrioriRadiusEstimate f γ0 x0)) ≤
      (1 + δ) * fStar)
