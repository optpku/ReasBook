/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.SpecialFunctions.Logarithm

/- For positive stage values, the logarithms of consecutive ratios telescope. -/
#check (_root_.Real.sum_range_log_div_eq_log_div :
  ∀ (N : ℕ) (Δ : ℕ → ℝ), (∀ k ≤ N + 1, 0 < Δ k) →
    Finset.sum (Finset.range (N + 1)) (fun k ↦ Real.log (Δ k / Δ (k + 1))) =
      Real.log (Δ 0 / Δ (N + 1)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Proposition_2_32.lean
Proposition 2.32 bounds the accumulated internal iteration count. For positive stage values
`Δ₀, …, Δ_{N+1}`, if each internal cost `j(k)` satisfies the one-step logarithmic bound
`j(k) ≤ 1 + √Q_f log (2 (L - μ) / (κ μ)) + √Q_f log (Δ_k / Δ_{k+1})`, then summing from
`k = 0` to `N` yields
`∑_{k=0}^N j(k) ≤ (N + 1) * (1 + √Q_f log (2 (L - μ) / (κ μ))) + √Q_f log (Δ_0 / Δ_{N+1})`.
The bound uses `Real.log_div` and `Finset.sum_range_sub'` to telescope the step ratios
and `Finset.sum_le_sum` to accumulate the one-step inequalities. The one-step bound
`accuracyStoppingIndex_le_one_add_sqrt_condition_log_ratio` in `Lemma_2_28.lean`
uses the same logarithmic term.
-/
#check (_root_.Real.sum_range_le_log_ratio_bound :
  ∀ (N : ℕ) (j Δ : ℕ → ℝ) (Qf L μ κ : ℝ),
    (∀ k ≤ N + 1, 0 < Δ k) →
    (∀ k ≤ N,
      j k ≤ 1 + Real.sqrt Qf * Real.log (2 * (L - μ) / (κ * μ)) +
        Real.sqrt Qf * Real.log (Δ k / Δ (k + 1))) →
    Finset.sum (Finset.range (N + 1)) j ≤
      (N + 1 : ℝ) * (1 + Real.sqrt Qf * Real.log (2 * (L - μ) / (κ * μ))) +
        Real.sqrt Qf * Real.log (Δ 0 / Δ (N + 1)))
