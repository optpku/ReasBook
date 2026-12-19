/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_7
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_7.Sharp
import Mathlib.Tactic.Recall

noncomputable section
open Filter
section InexactNewtonMethod
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)

-- The unweighted contraction (3.6.43) fails for a positive definite quadratic.
-- Use the norm induced by the derivative at the solution.
#check @SunYuan.NewtonMinimization.not_eventually_linear

-- S-015-L91
recall _root_.inexactNewton_qLinearlyConvergesTo_of_contDiffGradient_posDef (f : Point → ℝ) (xStar : Point) (U : Set Point)
    (hMin : IsLocalMin f xStar)
    (hxStar_mem : xStar ∈ U)
    (hU_open : IsOpen U)
    (hC1Grad : ContDiffOn ℝ 1 (gradient f) U)
    (hPosDef : ∀ y : Point, y ≠ 0 → 0 < hessianQuadraticAt f xStar y)
    (η : ℝ)
    (hη_lt_one : η < 1) :
    ∃ ε > 0, ∀ x s r : ℕ → Point, ∀ ηSeq : ℕ → ℝ, ‖x 0 - xStar‖ < ε →
      IsInexactNewtonSequence (gradient f) x s r ηSeq →
      HasInexactNewtonForcingBound ηSeq η →
      ∃ c ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto x atTop (nhds xStar) ∧
        ∀ᶠ k in atTop,
          ‖fderiv ℝ (gradient f) xStar (x (k + 1) - xStar)‖ ≤
            c * ‖fderiv ℝ (gradient f) xStar (x k - xStar)‖

-- S-015-L110
recall _root_.inexactNewton_qSuperlinearlyConvergesTo_of_contDiffGradient_posDef (f : Point → ℝ) (xStar : Point) (U : Set Point)
    (hMin : IsLocalMin f xStar)
    (hxStar_mem : xStar ∈ U)
    (hU_open : IsOpen U)
    (hC1Grad : ContDiffOn ℝ 1 (gradient f) U)
    (hPosDef : ∀ y : Point, y ≠ 0 → 0 < hessianQuadraticAt f xStar y)
    (η : ℝ)
    (hη_lt_one : η < 1) :
    ∃ ε > 0, ∀ x s r : ℕ → Point, ∀ ηSeq : ℕ → ℝ, ‖x 0 - xStar‖ < ε →
      IsInexactNewtonSequence (gradient f) x s r ηSeq →
      HasInexactNewtonForcingBound ηSeq η →
      ((fun k ↦ ‖r k‖) =o[atTop] fun k ↦ ‖gradient f (x k)‖) →
      HasSuperlinearConvergenceTo x xStar

-- The example on the real line has an exact Newton step of order 3/2.
-- Local Lipschitz continuity of the Hessian suffices for the asserted quadratic rate.
#check @SunYuan.NewtonMinimization.not_quadratic

-- S-015-L130
recall _root_.inexactNewton_qQuadraticallyConvergesTo_of_contDiffGradient_posDef (f : Point → ℝ) (xStar : Point) (U : Set Point)
    (hMin : IsLocalMin f xStar)
    (hxStar_mem : xStar ∈ U)
    (hU_open : IsOpen U)
    (hC1Grad : ContDiffOn ℝ 1 (gradient f) U)
    (hLipHessian :
      ∃ r > 0, ∃ γ : NNReal, LipschitzOnWith γ (hessianAt f) (Metric.ball xStar r))
    (hPosDef : ∀ y : Point, y ≠ 0 → 0 < hessianQuadraticAt f xStar y)
    (η : ℝ)
    (hη_lt_one : η < 1) :
    ∃ ε > 0, ∀ x s r : ℕ → Point, ∀ ηSeq : ℕ → ℝ, ‖x 0 - xStar‖ < ε →
      IsInexactNewtonSequence (gradient f) x s r ηSeq →
      HasInexactNewtonForcingBound ηSeq η →
      ((fun k ↦ ‖r k‖) =O[atTop] fun k ↦ ‖gradient f (x k)‖ ^ (2 : ℕ)) →
      HasQuadraticConvergenceTo x xStar

end InexactNewtonMethod
end
