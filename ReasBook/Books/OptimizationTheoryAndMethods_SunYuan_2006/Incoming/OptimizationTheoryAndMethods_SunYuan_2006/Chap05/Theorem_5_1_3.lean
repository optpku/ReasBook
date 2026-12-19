/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_1_3
import Mathlib.Tactic.Recall

noncomputable section

open Filter
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- S-031-L34
recall _root_.HasLocalLipschitzHessianMatrixAt.exists_ball_norm_bound {f : Point → ℝ} {G : Point → MatrixN} {xStar : Point}
    (h_hessian : HasLocalLipschitzHessianMatrixAt f G xStar) :
    ∃ ε > 0, ∃ M, 0 ≤ M ∧ ∀ x, x ∈ Metric.ball xStar ε → ‖G x‖ ≤ M

-- S-031-L120
recall _root_.sr1InverseHessian_tendsto_limitHessianInverse (f : Point → ℝ) (G : Point → MatrixN) (x : ℕ → Point) (s y : ℕ → Point)
    (H : ℕ → MatrixN) (xStar : Point) (r : ℝ)
    (hC2 : ∃ U ∈ nhds xStar, ContDiffOn ℝ 2 f U)
    (h_hessian : HasLocalLipschitzHessianMatrixAt f G xStar)
    (h_hessian_unit : IsUnit (G xStar))
    (h_s : ∀ k : ℕ, s k = x (k + 1) - x k)
    (h_y : ∀ k : ℕ, y k = gradient f (x (k + 1)) - gradient f (x k))
    (h_tendsto : Tendsto x atTop (nhds xStar))
    (h_skip : ∀ k : ℕ, SR1SkippingRuleHolds (H k) (s k) (y k) r)
    (h_sr1 : IsSR1InverseSequenceWithSkippingRule H s y r)
    (h_steps : HasUniformlyLinearlyIndependentSteps s) :
    Tendsto (fun k ↦ ‖H k - (G xStar)⁻¹‖) atTop (nhds (0 : ℝ))
