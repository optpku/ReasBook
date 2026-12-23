/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Real.Sqrt

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Text_6_1_1_Complexity_Insight.lean
Text 6.1.1-Complexity Insight. For a smoothed surrogate with gradient Lipschitz constant
`Lμ ≤ CL / μ` and a smoothing scale `cμ * ε ≤ μ`, a fast-gradient estimate of
`CF * Real.sqrt (Lμ / ε)` oracle calls gives the explicit inverse-accuracy bound
`(CF * Real.sqrt (CL / cμ)) / ε`. The scalar comparison separates the oracle-count algebra
from the smoothing and optimization assumptions. The structural smoothing theorem uses the same
square-root estimate.

If `Lμ / ε ≤ 0`, the square root vanishes and the oracle estimate forces `N = 0`.
In the nonnegative-radicand branch, positivity of `ε` and `cμ` gives `μ > 0`, and
`Lμ / ε ≤ (CL / cμ) / ε^2`. Monotonicity of the square root and `CF ≥ 0` give the bound.
-/
#check (_root_.Real.natCast_le_inv_scale_of_sqrt_bound :
  ∀ {ε μ Lμ CL CF cμ : ℝ}, 0 < ε → 0 < cμ → 0 ≤ CF →
    cμ * ε ≤ μ → Lμ ≤ CL / μ → ∀ {N : ℕ},
    (N : ℝ) ≤ CF * Real.sqrt (Lμ / ε) →
    (N : ℝ) ≤ (CF * Real.sqrt (CL / cμ)) / ε)
