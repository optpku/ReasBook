/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.QuasiNewton.AbsoluteAccuracy

/- The finite-dimensional absolute-accuracy threshold `T_n(ε)` uses positive dimension
`n : ℕ+` and constants `L`, `R`, and `ε`. Its dimension-free comparison bound is
`T_∞(ε) = (1 / 2) (1 + 2 L R / ε)^2`. -/
#check (_root_.QuasiNewton.absoluteAccuracyUniformBound : ℝ → ℝ → ℝ → ℝ)

#check (_root_.QuasiNewton.absoluteAccuracyUniformBound_def :
  ∀ (L R ε : ℝ), QuasiNewton.absoluteAccuracyUniformBound L R ε =
    (1 / 2 : ℝ) * (1 + 2 * L * R / ε) ^ 2)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Proposition_7_42.lean
Proposition 7.42. If `ε > 0` and `ε + 2 L R > 0`, then `T_n(ε) < T_∞(ε)`.
When `L * R = 0`, the finite threshold is zero and the uniform bound is one half.
For nonzero `L * R`, the closed form of `T_n(ε)` reduces the comparison to
`log (1 + x) < x` at a positive increment. -/
#check (_root_.QuasiNewton.absoluteAccuracyIterationBound_lt_uniformBound :
  ∀ (n : ℕ+) (L R ε : ℝ), 0 < ε → 0 < ε + 2 * L * R →
    QuasiNewton.absoluteAccuracyIterationBound n ε L R <
      QuasiNewton.absoluteAccuracyUniformBound L R ε)
