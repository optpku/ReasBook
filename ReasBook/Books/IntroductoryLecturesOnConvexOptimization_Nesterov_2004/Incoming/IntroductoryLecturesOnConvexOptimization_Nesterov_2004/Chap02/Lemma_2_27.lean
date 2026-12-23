/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convergence.ExponentialGap

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Lemma_2_27.lean
The one-step logarithmic stopping-index estimate supplies the split logarithmic terms
used in accumulated bounds such as Proposition 2.33. The positive successor gap and
its exponential upper bound imply positivity of the preceding gap.
-/
#check (_root_.Real.stoppingIndex_le_one_add_sqrt_mul_logs :
    ∀ (Qf κ : ℝ) (N : ℕ) (j Δ : ℕ → ℝ),
      1 < Qf → 0 < κ →
      (∀ ⦃k : ℕ⦄, k ≤ N → 0 < Δ (k + 1)) →
      (∀ ⦃k : ℕ⦄, k ≤ N →
        Δ (k + 1) ≤
          (2 * (Qf - 1) / κ) *
            Real.exp (-((j k - 1) / Real.sqrt Qf)) *
            Δ k) →
      ∀ {k : ℕ}, k ≤ N →
        j k ≤
          1 + Real.sqrt Qf * Real.log (2 * (Qf - 1) / κ) +
            Real.sqrt Qf * Real.log (Δ k / Δ (k + 1)))
