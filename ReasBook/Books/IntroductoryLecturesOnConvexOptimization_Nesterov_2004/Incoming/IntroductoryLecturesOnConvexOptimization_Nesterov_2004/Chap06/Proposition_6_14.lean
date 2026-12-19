/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_7_16
import ReasLib.Optimization.Problems.SimplexSaddlePoint.EntropyGap

open Matrix
open scoped StandardSimplex Matrix.Norms.L2Operator

/- The pointwise estimate
`ReasLib.Optimization.Duality.gap_mem_Icc_of_smoothed_lower_approximation`
bounds the primal-dual gap by the sum of the approximation budget and the residual bound `r`
when `φ uHat ≤ fμ₂ xHat ≤ f xHat`. Here the budget is the smoothing coefficient times
the range supremum of the normalized entropy prox function. This supremum equals `log m`
by `normalizedEntropyProx_sSup_range`. The scale hypothesis identifies the budget with
`4 ‖A‖ / √(N (N + 1))`. -/

#check (@_root_.SimplexMatrixGame.gap_mem_Icc_of_entropy_norm_bound :
    ∀ {m n : ℕ+} (A : Matrix (Fin (m : ℕ)) (Fin (n : ℕ)) ℝ)
      (f fμ₂ : Δ[n] → ℝ) (φ : Δ[m] → ℝ)
      (N : ℕ) (xHat : Δ[n]) (uHat : Δ[m]) {μ₂ r : ℝ}
      (happrox :
        f xHat - μ₂ * sSup (Set.range (normalizedEntropyProxFunction m)) ≤ fμ₂ xHat)
      (hφ_le : φ uHat ≤ fμ₂ xHat)
      (hsmoothed_gap : fμ₂ xHat - φ uHat ≤ r)
      (hfμ₂_le : fμ₂ xHat ≤ f xHat)
      (hscale :
        μ₂ * sSup (Set.range (normalizedEntropyProxFunction m)) =
          (4 * ‖A‖) / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))),
    f xHat - φ uHat ∈ Set.Icc 0
      (((4 * ‖A‖) / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) + r))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_14.lean
Proposition 6.14 rewrites the Euclidean operator norm in the interval bound using
`Matrix.l2_opNorm_eq_sqrt_sSup_spectrum_transpose_mul_self`. The upper endpoint is
the resulting Gram-spectrum quotient plus the residual bound `r`. -/
#check (@_root_.SimplexMatrixGame.gap_mem_Icc_of_entropy_spectral_bound :
    ∀ {m n : ℕ+} (A : Matrix (Fin (m : ℕ)) (Fin (n : ℕ)) ℝ)
      (f fμ₂ : Δ[n] → ℝ) (φ : Δ[m] → ℝ)
      (N : ℕ) (xHat : Δ[n]) (uHat : Δ[m]) {μ₂ r : ℝ}
      (happrox :
        f xHat - μ₂ * sSup (Set.range (normalizedEntropyProxFunction m)) ≤ fμ₂ xHat)
      (hφ_le : φ uHat ≤ fμ₂ xHat)
      (hsmoothed_gap : fμ₂ xHat - φ uHat ≤ r)
      (hfμ₂_le : fμ₂ xHat ≤ f xHat)
      (hscale :
        μ₂ * sSup (Set.range (normalizedEntropyProxFunction m)) =
          (4 * ‖A‖) / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))),
    f xHat - φ uHat ∈ Set.Icc 0
      ((4 * Real.sqrt (sSup (spectrum ℝ (Aᵀ * A)))) /
        Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) + r))

#check (@_root_.SimplexMatrixGame.gap_nonneg_le_of_entropy_spectral_bound :
    ∀ {m n : ℕ+} (A : Matrix (Fin (m : ℕ)) (Fin (n : ℕ)) ℝ)
      (f fμ₂ : Δ[n] → ℝ) (φ : Δ[m] → ℝ)
      (N : ℕ) (xHat : Δ[n]) (uHat : Δ[m]) {μ₂ r : ℝ}
      (happrox :
        f xHat - μ₂ * sSup (Set.range (normalizedEntropyProxFunction m)) ≤ fμ₂ xHat)
      (hφ_le : φ uHat ≤ fμ₂ xHat)
      (hsmoothed_gap : fμ₂ xHat - φ uHat ≤ r)
      (hfμ₂_le : fμ₂ xHat ≤ f xHat)
      (hscale :
        μ₂ * sSup (Set.range (normalizedEntropyProxFunction m)) =
          (4 * ‖A‖) / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))),
    0 ≤ f xHat - φ uHat ∧
      f xHat - φ uHat ≤
        (4 * Real.sqrt (sSup (spectrum ℝ (Aᵀ * A)))) /
          Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) + r)
