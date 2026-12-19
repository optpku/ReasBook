/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_2_5

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Proposition_1_7_4.lean
Proposition 1.7.4 gives a complexity threshold for a real-valued error sequence
`r` with the inverse-square-root bound `r j ≤ c / Real.sqrt (j : ℝ)` at every
positive index `j`, for a real constant `c`. For a positive tolerance `ε`,
the error `r k` is at most `ε` at every positive index `k` at or above
the threshold `(c / ε)^2`. -/
#check (_root_.sqrt_rate_complexity_bound :
  ∀ {r : ℕ → ℝ} {c ε : ℝ},
    (∀ ⦃j : ℕ⦄, 0 < j → r j ≤ c / Real.sqrt (j : ℝ)) →
      0 < ε → ∀ {k : ℕ}, 0 < k → (c / ε) ^ (2 : ℕ) ≤ (k : ℝ) → r k ≤ ε)
