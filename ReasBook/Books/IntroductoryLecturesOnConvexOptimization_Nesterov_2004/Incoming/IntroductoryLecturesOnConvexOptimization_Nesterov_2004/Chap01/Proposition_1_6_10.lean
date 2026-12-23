/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_2_5
import ReasLib.Analysis.Convergence.RateBound

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Proposition_1_6_10.lean
Proposition 1.6.10 gives a stopping criterion for the sequence `g_N^*` with the
rate estimate `g_N^* ≤ [ω⁻¹ L (f(x₀) - f^*)]^{1/2} / (N + 1)^{1/2}`.
For a positive tolerance `ε`, the threshold `N + 1 ≥ L (f(x₀) - f^*) / (ω ε^2)`
gives `g_N^* ≤ ε`. Applying the positive-index bound to the shifted sequence
`k ↦ gStar (k - 1)` at `k = N + 1` gives the zero-based criterion. When `ω = 0`,
the rate estimate already gives `g_N^* ≤ 0`. A nonnegative radicand lets the
threshold take the form `(c / ε)^2` with `c = Real.sqrt ((L * (f x0 - fStar)) / ω)`.
-/
#check (_root_.le_tol_of_sqrt_rate_bound :
  ∀ {α : Type*} {f : α → ℝ} {x0 : α} {gStar : ℕ → ℝ} {L ω fStar : ℝ},
    (∀ N : ℕ,
      gStar N ≤ Real.sqrt ((L * (f x0 - fStar)) / ω) / Real.sqrt ((N : ℝ) + 1)) →
    ∀ {N : ℕ} {ε : ℝ},
      0 < ε → (L * (f x0 - fStar)) / (ω * ε ^ (2 : ℕ)) ≤ (N : ℝ) + 1 → gStar N ≤ ε)
