/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Algorithms.StronglyConvexRestart

/- Source-facing Lean notation for the textbook threshold index `k_p`. -/
scoped[StronglyConvexHalfGapIndex] notation:max
  "k[" c ", " Mf "; " p "](" initialGap ")" =>
    stronglyConvexHalfGapIndex c Mf p initialGap

open scoped StronglyConvexHalfGapIndex

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_2_10.lean
Definition 5.2.10 gives the threshold index `k_p` for strongly convex multistage acceleration.
When the admissible set is nonempty, this is the first positive integer `k` for which
`2^(5/2) * c * M_f * (f(x₀) - f*)^(3/2) / k^p ≤ (f(x₀) - f*) / 2`. -/
#check (_root_.stronglyConvexHalfGapIndex : ℝ → NNReal → ℝ → ℝ → ℕ)

#check (_root_.stronglyConvexHalfGapAdmissibleIndices : ℝ → NNReal → ℝ → ℝ → Set ℕ)

#check (_root_.mem_stronglyConvexHalfGapAdmissibleIndices_iff :
  ∀ (c : ℝ) (Mf : NNReal) (p initialGap : ℝ) (k : ℕ),
    k ∈ stronglyConvexHalfGapAdmissibleIndices c Mf p initialGap ↔
      1 ≤ k ∧
        (Real.rpow (2 : ℝ) (5 / 2 : ℝ) * c * (Mf : ℝ) * Real.rpow initialGap (3 / 2 : ℝ)) /
            Real.rpow (k : ℝ) p ≤
          initialGap / 2)

#check (_root_.stronglyConvexHalfGapAdmissibleIndices_nonempty :
  ∀ {c p initialGap : ℝ} {Mf : NNReal}, 0 < p → 0 < initialGap →
    (stronglyConvexHalfGapAdmissibleIndices c Mf p initialGap).Nonempty)

#check (_root_.isLeast_stronglyConvexHalfGapIndex :
  ∀ (c : ℝ) (Mf : NNReal) (p initialGap : ℝ),
    (stronglyConvexHalfGapAdmissibleIndices c Mf p initialGap).Nonempty →
      IsLeast (stronglyConvexHalfGapAdmissibleIndices c Mf p initialGap)
        (k[c, Mf; p](initialGap)))

#check (_root_.one_le_stronglyConvexHalfGapIndex :
  ∀ (c : ℝ) (Mf : NNReal) (p initialGap : ℝ),
    (stronglyConvexHalfGapAdmissibleIndices c Mf p initialGap).Nonempty →
      1 ≤ k[c, Mf; p](initialGap))

#check (_root_.stronglyConvexHalfGapIndex_le_of_mem :
  ∀ (c : ℝ) (Mf : NNReal) (p initialGap : ℝ) {k : ℕ},
    k ∈ stronglyConvexHalfGapAdmissibleIndices c Mf p initialGap →
      k[c, Mf; p](initialGap) ≤ k)
