/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.InnerProductSpace.PiL2
import SunYuanOptimizationTheoryMethods.Chapter07.Definition_7_3_extra_1
import ReasLib.Optimization.LeastSquares.TrustRegion

open Matrix

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Theorem_7_3_4/Multiplier.lean
The Levenberg–Marquardt trust-region multiplier predicate for a least-squares step. -/
#check (_root_.IsLevenbergMarquardtTrustRegionMultiplier :
  ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m) →
    ℝ → EuclideanSpace ℝ (Fin n) → ℝ → Prop)

#check (_root_.isLevenbergMarquardtTrustRegionMultiplier_iff :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (Δ : ℝ) (sk : EuclideanSpace ℝ (Fin n)) (μ : ℝ),
    _root_.IsLevenbergMarquardtTrustRegionMultiplier J r Δ sk μ ↔
      0 ≤ μ ∧
        _root_.solvesLevenbergMarquardtNormalEquation J (Jᵀ.mulVec r) μ sk ∧
        μ * (Δ - ‖sk‖) = 0 ∧
        ‖sk‖ ≤ Δ)
