/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.SpecialFunctions.Logarithm

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Proposition_2_33.lean

Proposition 2.33 bounds the total internal iteration count for
`x ∈ (0, 2 * (Q_f - 1))`, positive tolerance `ε`, and positive stage values
`Δ₀, …, Δ_{N+1}`. The terminal cost `j^*` satisfies the bound from Lemma 2.28
with `Δ_{N+1}`, and each internal cost `j(k)` satisfies the step bound from
Proposition 2.32. The sum of the internal costs and the terminal cost is at most
`(N + 2) * (1 + √Q_f * log (2 (Q_f - 1) / x)) + √Q_f * log (Δ₀ / ε)`.

Specializing `Real.sum_range_le_log_ratio_bound` at `L = Q_f`, `μ = 1`, and
`κ = x` bounds the accumulated internal cost. The terminal bound and
`Real.log_mul` combine the ratios `Δ₀ / Δ_{N+1}` and `Δ_{N+1} / ε`,
eliminating the intermediate stage value.
-/
#check (_root_.constrainedMinimization_totalIterationCount_le_logarithmic_bound :
  ∀ (N : ℕ) (j : ℕ → ℝ) (jStar : ℝ) (Δ : ℕ → ℝ) (Qf x ε : ℝ)
    (_ : x ∈ Set.Ioo (0 : ℝ) (2 * (Qf - 1)))
    (_ : 0 < ε)
    (_ : ∀ ⦃k : ℕ⦄, k ≤ N + 1 → 0 < Δ k)
    (_ :
      jStar ≤
        1 + Real.sqrt Qf * Real.log ((2 * (Qf - 1) * Δ (N + 1)) / (x * ε)))
    (_ :
      ∀ ⦃k : ℕ⦄, k ≤ N →
        j k ≤
          1 + Real.sqrt Qf * Real.log (2 * (Qf - 1) / x) +
            Real.sqrt Qf * Real.log (Δ k / Δ (k + 1))),
    jStar + Finset.sum (Finset.range (N + 1)) j ≤
      (N + 2 : ℝ) * (1 + Real.sqrt Qf * Real.log (2 * (Qf - 1) / x)) +
        Real.sqrt Qf * Real.log (Δ 0 / ε))
