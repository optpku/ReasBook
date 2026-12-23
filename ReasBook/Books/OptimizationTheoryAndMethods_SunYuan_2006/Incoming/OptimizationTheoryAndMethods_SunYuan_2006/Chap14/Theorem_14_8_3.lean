/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_8_3
import Mathlib.Tactic.Recall

noncomputable section
open Filter
open scoped GeneralizedJacobian
section Chapter14Theorem1483
variable {n : ℕ}

-- S-124-L86
recall _root_.semismoothNewtonWellDefinedOnClosedBall_iff (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    SemismoothNewtonWellDefinedOnClosedBall F xStar r ↔
      (∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄, x ∈ Metric.closedBall xStar r →
        ((∂ F) x).Nonempty) ∧
      (∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄, x ∈ Metric.closedBall xStar r →
        ∀ ⦃V : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)⦄, V ∈ (∂ F) x → V.IsInvertible) ∧
      (∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄, x ∈ Metric.closedBall xStar r →
        ∀ ⦃V : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)⦄, (hV : V ∈ (∂ F) x) → (hVInv : V.IsInvertible) →
          generalizedNewtonStep F x V hVInv ∈
            Metric.closedBall xStar r)

-- S-124-L113
recall _root_.semismoothNewtonConvergesOnClosedBall_iff (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    SemismoothNewtonConvergesOnClosedBall F xStar r ↔
      SemismoothNewtonWellDefinedOnClosedBall F xStar r ∧
      (∀ method : NonsmoothNewtonMethod n,
        method.map = F →
        method.initialPoint ∈ Metric.closedBall xStar r →
          Tendsto method.iterate atTop (nhds xStar))

-- S-124-L151
recall _root_.semismoothNewtonHasEventualRpowErrorEstimateOnClosedBall_iff (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin n)) (p r : ℝ) :
    SemismoothNewtonHasEventualRpowErrorEstimateOnClosedBall F xStar p r ↔
      SemismoothNewtonWellDefinedOnClosedBall F xStar r ∧
      (∀ method : NonsmoothNewtonMethod n,
        method.map = F →
        method.initialPoint ∈ Metric.closedBall xStar r →
          ∃ C ∈ Set.Ioi (0 : ℝ),
            ∀ᶠ k in atTop,
              ‖method.iterate (k + 1) - xStar‖ ≤
                C * Real.rpow ‖method.iterate k - xStar‖ (1 + p))

-- S-124-L181
recall _root_.semismoothNewtonHasQOrderConvergenceOnClosedBall_iff (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin n)) (p r : ℝ) :
    SemismoothNewtonHasQOrderConvergenceOnClosedBall F xStar p r ↔
      SemismoothNewtonWellDefinedOnClosedBall F xStar r ∧
      (∀ method : NonsmoothNewtonMethod n,
        method.map = F →
        method.initialPoint ∈ Metric.closedBall xStar r →
          ∃ β : ℝ, HasQOrderConvergenceTo method.iterate xStar (1 + p) β)

end Chapter14Theorem1483
end

noncomputable section
open scoped GeneralizedJacobian
section Chapter14Theorem1483
variable {n : ℕ}

-- S-124-L202
recall _root_.semismoothNewton_exists_wellDefined_closedBall (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin n))
    (h_assumptions : HasSemismoothNewtonLocalConvergenceAssumptions F xStar) :
    ∃ r : ℝ, 0 < r ∧
      SemismoothNewtonWellDefinedOnClosedBall F xStar r

-- S-124-L211
recall _root_.semismoothNewton_exists_converges_closedBall (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin n))
    (h_assumptions : HasSemismoothNewtonLocalConvergenceAssumptions F xStar) :
    ∃ r ∈ Set.Ioi (0 : ℝ),
      SemismoothNewtonConvergesOnClosedBall F xStar r

-- S-124-L223
recall _root_.semismoothNewton_exists_orderConvergence_closedBall_of_orderSemismooth (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (xStar : EuclideanSpace ℝ (Fin n)) (p : ℝ)
    (h_assumptions : HasSemismoothNewtonLocalConvergenceAssumptions F xStar)
    (h_order : OrderSemismoothAt F xStar p) :
    ∃ r ∈ Set.Ioi (0 : ℝ),
      SemismoothNewtonConvergesOnClosedBall F xStar r ∧
      SemismoothNewtonHasEventualRpowErrorEstimateOnClosedBall F xStar p r

end Chapter14Theorem1483
end
