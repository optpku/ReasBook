/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Duality.SmoothedPrimalDualGap

open scoped BigOperators
open ReasLib.Optimization.Duality

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Theorem_6_3.lean
Theorem 6.3 uses the averaging coefficients
`a_i^(N) = 2 (i + 1) / ((N + 1) (N + 2))` and the weighted dual iterate
`\hat u_N = Σ_{i=0}^N a_i^(N) u_i`, realized by `Finset.centerMass`.
At a positive iteration count `N`, the smoothing scale is
`μ(N) = 2 ‖A‖ / √(N (N + 1)) * √(D₁ / D₂)`.
The pointwise lower smoothing estimate and residual gap bound give a raw
interval bound. Balancing the direct and reciprocal smoothing contributions
gives the optimized endpoint checked below. -/
#check (@_root_.ReasLib.Optimization.Duality.gap_mem_Icc_of_balanced_smoothing :
    ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (f fμ : E₁ → ℝ) (φ : E₂ → ℝ)
    (N : ℕ+) (xN : E₁) (u : Fin ((N : ℕ) + 1) → E₂)
    (D₁ D₂ M : ℝ) (hD₁ : 0 ≤ D₁) (hD₂ : 0 < D₂)
    (hxN_approx :
      fμ xN ≥ f xN - balancedSmoothingParameter A D₁ D₂ N * D₂)
    (hφ_le : φ (Finset.univ.centerMass (linearAverageWeights N) u) ≤ fμ xN)
    (hfμ_le : fμ xN ≤ f xN)
    (hsmoothed_gap :
      fμ xN - φ (Finset.univ.centerMass (linearAverageWeights N) u) ≤
        (4 * ‖A‖ ^ (2 : ℕ) * D₁) /
            (balancedSmoothingParameter A D₁ D₂ N * ((N : ℝ) * ((N : ℝ) + 1))) +
          (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1))),
    f xN - φ (Finset.univ.centerMass (linearAverageWeights N) u) ∈ Set.Icc 0
      ((4 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * Real.sqrt (D₁ * D₂) +
        (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1))))

#check (@_root_.ReasLib.Optimization.Duality.linearAverageWeights :
    ∀ (N : ℕ),
    Fin (N + 1) → ℝ)

#check (@_root_.ReasLib.Optimization.Duality.linearAverageWeights_apply :
    ∀ (N : ℕ) (i : Fin (N + 1)),
    linearAverageWeights N i =
      (2 * (((i : ℕ) : ℝ) + 1)) / (((N : ℝ) + 1) * ((N : ℝ) + 2)))

#check (@_root_.ReasLib.Optimization.Duality.sum_linearAverageWeights :
    ∀ (N : ℕ),
    ∑ i, linearAverageWeights N i = 1)

#check (@_root_.ReasLib.Optimization.Duality.centerMass_linearAverageWeights_eq_sum :
    ∀ {E₂ : Type v} [AddCommGroup E₂] [Module ℝ E₂]
    (N : ℕ) (u : Fin (N + 1) → E₂),
    Finset.univ.centerMass (linearAverageWeights N) u =
      ∑ i, linearAverageWeights N i • u i)

#check (@_root_.ReasLib.Optimization.Duality.balancedSmoothingParameter :
    ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (D₁ D₂ : ℝ) (N : ℕ+),
    ℝ)

#check (@_root_.ReasLib.Optimization.Duality.balancedSmoothingParameter_eq :
    ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (D₁ D₂ : ℝ) (N : ℕ+),
    balancedSmoothingParameter A D₁ D₂ N =
      (2 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * Real.sqrt (D₁ / D₂))

#check (@_root_.ReasLib.Optimization.Duality.balancedSmoothingParameter_mul_eq :
    ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (D₁ D₂ : ℝ) (N : ℕ+)
    (hD₁ : 0 ≤ D₁),
    balancedSmoothingParameter A D₁ D₂ N * D₂ =
      (2 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * Real.sqrt (D₁ * D₂))

#check (@_root_.ReasLib.Optimization.Duality.balancedSmoothingParameter_sq_eq :
    ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (D₁ D₂ : ℝ) (N : ℕ+)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 < D₂),
    balancedSmoothingParameter A D₁ D₂ N ^ 2 =
      (4 * ‖A‖ ^ (2 : ℕ) * D₁) / (D₂ * ((N : ℝ) * ((N : ℝ) + 1))))

#check (@_root_.ReasLib.Optimization.Duality.reciprocal_gap_term_eq_balanced_bias :
    ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (D₁ D₂ : ℝ) (N : ℕ+)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 < D₂),
    (4 * ‖A‖ ^ (2 : ℕ) * D₁) /
        (balancedSmoothingParameter A D₁ D₂ N * ((N : ℝ) * ((N : ℝ) + 1))) =
      balancedSmoothingParameter A D₁ D₂ N * D₂)

#check (@_root_.ReasLib.Optimization.Duality.balanced_smoothing_gap_endpoint_eq :
    ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (D₁ D₂ M : ℝ) (N : ℕ+)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 < D₂),
    balancedSmoothingParameter A D₁ D₂ N * D₂ +
        (4 * ‖A‖ ^ (2 : ℕ) * D₁) /
            (balancedSmoothingParameter A D₁ D₂ N * ((N : ℝ) * ((N : ℝ) + 1))) +
        (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1)) =
      ((4 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * Real.sqrt (D₁ * D₂) +
        (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1))))

#check (@_root_.ReasLib.Optimization.Duality.gap_mem_Icc_of_balanced_smoothed_residual :
    ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (f fμ : E₁ → ℝ) (φ : E₂ → ℝ)
    (N : ℕ+) (xN : E₁) (u : Fin ((N : ℕ) + 1) → E₂)
    (D₁ D₂ M : ℝ)
    (hxN_approx :
      fμ xN ≥ f xN - balancedSmoothingParameter A D₁ D₂ N * D₂)
    (hφ_le : φ (Finset.univ.centerMass (linearAverageWeights N) u) ≤ fμ xN)
    (hfμ_le : fμ xN ≤ f xN)
    (hsmoothed_gap :
      fμ xN - φ (Finset.univ.centerMass (linearAverageWeights N) u) ≤
        (4 * ‖A‖ ^ (2 : ℕ) * D₁) /
            (balancedSmoothingParameter A D₁ D₂ N * ((N : ℝ) * ((N : ℝ) + 1))) +
          (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1))),
    f xN - φ (Finset.univ.centerMass (linearAverageWeights N) u) ∈ Set.Icc 0
      (balancedSmoothingParameter A D₁ D₂ N * D₂ +
        (4 * ‖A‖ ^ (2 : ℕ) * D₁) /
            (balancedSmoothingParameter A D₁ D₂ N * ((N : ℝ) * ((N : ℝ) + 1))) +
        (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1))))

#check (@_root_.ReasLib.Optimization.Duality.smoothing_gap_endpoint_le_of_iteration_bound :
    ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂)
    (N : ℕ+) (D₁ D₂ M ε : ℝ) (hε : 0 < ε)
    (hiter :
      (4 * ‖A‖ * Real.sqrt (D₁ * D₂)) / ε + 2 * Real.sqrt (M * D₁ / ε) ≤ (N : ℝ)),
    ((4 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * Real.sqrt (D₁ * D₂) +
      (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1))) ≤ ε)

#check (@_root_.ReasLib.Optimization.Duality.gap_le_of_iteration_bound :
    ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (f : E₁ → ℝ) (φ : E₂ → ℝ)
    (N : ℕ+) (xN : E₁) (u : Fin ((N : ℕ) + 1) → E₂)
    (D₁ D₂ M ε : ℝ) (hε : 0 < ε)
    (hgap :
      f xN - φ (Finset.univ.centerMass (linearAverageWeights N) u) ∈ Set.Icc 0
        ((4 * ‖A‖ / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * Real.sqrt (D₁ * D₂) +
          (4 * M * D₁) / ((N : ℝ) * ((N : ℝ) + 1))))
    (hiter :
      (4 * ‖A‖ * Real.sqrt (D₁ * D₂)) / ε + 2 * Real.sqrt (M * D₁ / ε) ≤ (N : ℝ)),
    f xN - φ (Finset.univ.centerMass (linearAverageWeights N) u) ≤ ε)
