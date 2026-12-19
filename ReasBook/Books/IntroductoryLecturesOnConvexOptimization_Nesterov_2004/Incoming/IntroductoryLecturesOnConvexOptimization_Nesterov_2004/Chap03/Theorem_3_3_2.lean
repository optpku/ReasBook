/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_2_6
import ReasLib.Optimization.Algorithms.LevelMethod.GeometricRate

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_3_2.lean
Theorem 3.3.2. The geometric estimate from Lemma 3.3.7 for the complete-data selected
exact values gives the global-stop threshold and hence estimate (3.3.9) after at most
the natural ceiling of `log ((t₀ - t^*) / ((1 - ε) ε)) / log (2 (1 - ε))` full iterations.

The pointwise estimate gives `HasGeometricRateOfConvergence` for
`k ↦ exactValue (j k) X (t k)`. The scalar natural-ceiling threshold theorem then gives
the tolerance bound with the direct contraction hypothesis `1 < 2 * (1 - ε)`.
-/
#check (_root_.LevelMethod.selected_exact_value_le_at_natCeil_log_threshold :
  ∀ {χ : Type u} {ι : Type v}
    {ε tStar : ℝ} {X : χ} {t : ℕ → ℝ} {j : ℕ → ι}
    {exactValue : ι → χ → ℝ → ℝ}
    (hε : 0 < ε)
    (hε_contract : 1 < 2 * (1 - ε))
    (hgeom :
      ∀ k : ℕ,
        exactValue (j k) X (t k) ≤
          ((t 0 - tStar) / (1 - ε)) * ((1 / (2 * (1 - ε))) ^ k)),
    exactValue
        (j ⌈Real.log ((t 0 - tStar) / ((1 - ε) * ε)) / Real.log (2 * (1 - ε))⌉₊)
        X
        (t ⌈Real.log ((t 0 - tStar) / ((1 - ε) * ε)) / Real.log (2 * (1 - ε))⌉₊) ≤
      ε)
