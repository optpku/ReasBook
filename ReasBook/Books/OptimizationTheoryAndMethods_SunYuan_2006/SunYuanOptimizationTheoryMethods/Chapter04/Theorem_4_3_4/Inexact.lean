/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_4
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_5

/-! # Inexact steps in 4.3.4
The run-level recurrence from 4.3.5 uses only strong Wolfe steps. This
form needs neither exact ray minimization nor a nonterminating sequence.
-/

namespace ConjugateGradientRun.FletcherReeves

variable {n : ℕ} {f : ConjugateGradientPoint n → ℝ}
  {p : ConjugateGradientRun (ConjugateGradientPoint n) f}

theorem descentDirection (hp : FletcherReeves f p) (hw : StrongWolfePowell f p)
    (k : ℕ) (hk : p.g k ≠ 0) : IsDescentDirectionAt f (p.x k) (p.d k) := by
  have hσ := lt_trans hw.wolfeParameters.rho_pos hw.wolfeParameters.rho_lt_sigma
  have h := (ConjugateGradientRun.fletcherReeves_directionRatio_bounds hp hw k hk).2
  have hg := geometricPartialSum_lt_two_of_nonneg_lt_half hσ.le hw.sigma_lt_half k
  have hn : p.directionRatio k < 0 := by linarith
  unfold directionRatio at hn
  rw [div_lt_iff₀ (pow_pos (norm_pos_iff.mpr hk) 2), zero_mul] at hn
  simpa only [IsDescentDirectionAt, p.gradient_eq] using hn

end ConjugateGradientRun.FletcherReeves
