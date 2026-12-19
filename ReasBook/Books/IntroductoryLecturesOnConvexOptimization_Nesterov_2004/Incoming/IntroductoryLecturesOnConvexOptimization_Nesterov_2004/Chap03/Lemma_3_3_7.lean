/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_2_6
import ReasLib.Optimization.Algorithms.LevelMethod.GeometricRate

universe u v

/-
For the complete-data level method, the selector sequence `j` and threshold sequence `t`
determine the selected exact values `f_{j(k)}^*(X; t_k)` and their estimates. The comparisons
also use the estimate at the next selector and the current threshold. They imply the one-step
upper bound with multiplier `1 / (2 * (1 - ε))`, and the initial estimate bound yields the
initial coefficient `(t 0 - tStar) / (1 - ε)`. These observations suffice for
`HasGeometricRateOfConvergence.of_step_bound` without bundling a level-method history.
-/
#check (_root_.LevelMethod.hasGeometricRateOfConvergence_selected_exact_value :
  ∀ {χ : Type u} {ι : Type v} {ε tStar : ℝ} {X : χ} {t : ℕ → ℝ} {j : ℕ → ι}
    {exactValue estimatedValue : ι → χ → ℝ → ℝ}
    (hε : ε < 1)
    (hestimated_ge :
      ∀ k : ℕ,
        estimatedValue (j k) X (t k) ≥ (1 - ε) * exactValue (j k) X (t k))
    (hestimated_prev_ge_two_curr :
      ∀ k : ℕ,
        estimatedValue (j (k + 1)) X (t k) ≥
          2 * estimatedValue (j (k + 1)) X (t (k + 1)))
    (hexact_prev_ge_estimated_prev :
      ∀ k : ℕ,
        exactValue (j k) X (t k) ≥ estimatedValue (j (k + 1)) X (t k))
    (hestimated0_le_gap :
      estimatedValue (j 0) X (t 0) ≤ t 0 - tStar),
    HasGeometricRateOfConvergence
      (fun k ↦ exactValue (j k) X (t k))
      (1 - (2 * (1 - ε))⁻¹)
      ((t 0 - tStar) / (1 - ε)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_3_7.lean
Lemma 3.3.7. The selected exact values satisfy the pointwise geometric upper bound. The
threshold recursion and step-size bounds are redundant for this scalar consequence. A stronger
contractivity condition is needed to use the estimate for an iteration threshold.
-/
#check (_root_.LevelMethod.selected_exact_value_le_geometric_bound :
  ∀ {χ : Type u} {ι : Type v} {ε tStar : ℝ} {X : χ} {t : ℕ → ℝ} {j : ℕ → ι}
    {exactValue estimatedValue : ι → χ → ℝ → ℝ}
    (hε : ε < 1)
    (hestimated_ge :
      ∀ k : ℕ,
        estimatedValue (j k) X (t k) ≥ (1 - ε) * exactValue (j k) X (t k))
    (hestimated_prev_ge_two_curr :
      ∀ k : ℕ,
        estimatedValue (j (k + 1)) X (t k) ≥
          2 * estimatedValue (j (k + 1)) X (t (k + 1)))
    (hexact_prev_ge_estimated_prev :
      ∀ k : ℕ,
        exactValue (j k) X (t k) ≥ estimatedValue (j (k + 1)) X (t k))
    (hestimated0_le_gap :
      estimatedValue (j 0) X (t 0) ≤ t 0 - tStar)
    (k : ℕ),
    exactValue (j k) X (t k) ≤
      ((t 0 - tStar) / (1 - ε)) * ((1 / (2 * (1 - ε))) ^ k))
