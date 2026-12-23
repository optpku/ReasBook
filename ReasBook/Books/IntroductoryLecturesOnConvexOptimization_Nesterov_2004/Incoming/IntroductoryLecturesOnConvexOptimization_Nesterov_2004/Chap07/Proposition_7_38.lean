/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.QuasiNewton.IterationBounds

/- The textbook mixed-accuracy iteration budget `N_n(ε, δ)` in (7.4.20) uses a positive
natural dimension `n`, subgradient bound `L`, distance bound `R`, and accuracy parameters
`ε` and `δ`. The companion budget `N_∞(ε, δ)` is independent of the dimension. -/
#check (_root_.QuasiNewton.mixedAccuracyIterationBound : ℕ+ → ℝ → ℝ → ℝ → ℝ → ℝ)

#check (_root_.QuasiNewton.mixedAccuracyIterationBound_def :
  ∀ (n : ℕ+) (L R ε δ : ℝ),
    _root_.QuasiNewton.mixedAccuracyIterationBound n L R ε δ =
      (n : ℝ) / δ * Real.log (1 + (L ^ (2 : ℕ) * R ^ (2 : ℕ)) / (2 * (n : ℝ) * ε)))

#check (_root_.QuasiNewton.mixedAccuracyUniformBound : ℝ → ℝ → ℝ → ℝ → ℝ)

#check (_root_.QuasiNewton.mixedAccuracyUniformBound_def :
  ∀ (L R ε δ : ℝ),
    _root_.QuasiNewton.mixedAccuracyUniformBound L R ε δ =
      (L ^ (2 : ℕ) * R ^ (2 : ℕ)) / (2 * ε * δ))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Proposition_7_38.lean
Proposition 7.38 compares the mixed-accuracy budget in (7.4.20) with its dimension-free
bound. Strictness uses positivity of the accuracy parameters and `L * R ≠ 0`, which
makes the positive logarithmic increment `L² R² / (2 n ε)` nonzero. -/
#check (_root_.QuasiNewton.mixedAccuracyIterationBound_lt_uniformBound :
  ∀ (n : ℕ+) (L R ε δ : ℝ), 0 < ε → 0 < δ → L * R ≠ 0 →
    _root_.QuasiNewton.mixedAccuracyIterationBound n L R ε δ <
      _root_.QuasiNewton.mixedAccuracyUniformBound L R ε δ)
