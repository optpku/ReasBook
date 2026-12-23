/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_4
import Mathlib.Tactic.Recall

noncomputable section
open scoped Matrix Matrix.Norms.L2Operator
section
variable {m n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "ConstraintPoint" => EuclideanSpace ℝ (Fin m)
local notation "Multiplier" => EuclideanSpace ℝ (Fin m)
local notation "Jacobian" => Matrix (Fin n) (Fin m) ℝ
local notation "HessianApproximation" => Matrix (Fin n) (Fin n) ℝ
open scoped PowellYuan1364

-- S-105-L186
recall _root_.powellYuanPredictedReductionLowerBound (Pred : ℕ → ℝ)
    (sigma : ℕ → ℝ)
    (c : ℕ → ConstraintPoint)
    (jacobian : Point → Jacobian)
    (x d : ℕ → Point)
    (g : ℕ → Point)
    (lamTrial : ℕ → Multiplier)
    (B : ℕ → HessianApproximation)
    (Δ : ℕ → ℝ)
    (b2 : ℝ)
    (h1362 : PowellYuanAssumption1362 x d jacobian B)
    (h_b2 : 0 ≤ b2)
    (h_sigma : ∀ k : ℕ, 1 ≤ k → 0 ≤ sigma k)
    (h_residualDecreaseSource :
      ∀ k : ℕ, 1 ≤ k →
        ∃ ξk : ℝ,
          IsCdtSolution
            (B k)
            (g k)
            (jacobian (x k))
            (c k)
            (Δ k)
            ξk
            (d k) ∧
          powellYuanSection13325 (c k) (jacobian (x k)) (Δ k) ξk b2)
    (h_pred :
      ∀ k : ℕ, 1 ≤ k →
        Pred k =
          powellYuanPredictedReduction
            (g k)
            (B k)
            (jacobian (x k))
            (c k)
            (powellYuanStageMultiplier
              (g k)
              (B k)
              (jacobian (x k))
              (d k))
            (lamTrial k)
            (sigma k)
            (d k)
            (powellYuanHatDirection
              (P̄[jacobian (x k)])
              (d k)))
    (h_multiplierVariation :
      powellYuanMultiplierVariationBound
        (fun k ↦
          powellYuanStageMultiplier
            (g k)
            (B k)
            (jacobian (x k))
            (d k))
        lamTrial
        d)
    (h_uniformProduct : powellYuanUniformProductBound (jacobian ∘ x) B) :
    ∃ delta1 : ℝ, 0 < delta1 ∧
      ∀ k : ℕ, 1 ≤ k →
        (1 / 4 : ℝ) *
              ‖P̄ḡ[g k, B k, jacobian (x k), d k]‖ *
              min
                (Δ̄[Δ k, jacobian (x k), d k])
                (‖P̄ḡ[g k, B k, jacobian (x k), d k]‖ /
                  (2 * ‖B k‖)) +
            (sigma k / 2 : ℝ) * ‖c k‖ * min ‖c k‖ ((b2 * Δ k) / ‖(jacobian (x k))⁺‖) ≤
          (Pred k -
            (sigma k / 2 : ℝ) *
              powellYuanSigmaUpdateDenominator
                (c k)
                (jacobian (x k))
                (d k) +
            delta1 * ‖d k‖ * ‖c k‖)

end
end
