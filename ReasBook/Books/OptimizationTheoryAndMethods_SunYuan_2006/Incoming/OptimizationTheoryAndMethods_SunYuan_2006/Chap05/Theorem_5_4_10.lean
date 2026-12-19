/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_4_1
import ReasLib.Analysis.Convergence.RRate
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_10.Update
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_10.Iteration
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_10.Convergence
import Mathlib.Analysis.InnerProductSpace.PiL2
import ReasLib.Optimization.QuasiNewton.SmallStart

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Theorem_5_4_10.lean
Under Assumption 5.4.1, let `U` be a set-valued inverse quasi-Newton update rule.
The additive estimate (5.4.60) or the σ-controlled estimate (5.4.61), together
with small-start admissibility and update well-definedness, gives positive
radii about the selected zero and its inverse derivative. Every start within
these radii admits an inverse quasi-Newton run, and every valid run from that
start converges linearly to the zero. The Jacobian realization uses the
domain and rule induced by inversion and starts with the inverse of the
initial inverse approximation. The stronger radius statement also gives
admissibility and invertibility of each starting pair.
-/
#check (@_root_.InverseJacobianQuasiNewtonSmallStartConvergence.ofUpdateCondition :
  ∀ {n : ℕ}
  {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
  (domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))))
  (U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n)))
  (h_update :
    (∃ γ : ℝ,
      SatisfiesInverseAdditiveLocalUpdateBound U F hF.xStar hF.referenceInverse domU γ) ∨
    ∃ α₁ α₂ : ℝ,
      SatisfiesInverseSigmaLocalUpdateBound U F hF.xStar hF.referenceInverse domU α₁ α₂),
  ∃ ε > 0, ∃ δ > 0,
    ∀ x0 : EuclideanSpace ℝ (Fin n), ∀ H0 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      ‖x0 - hF.xStar‖ < ε →
      ‖H0 - hF.referenceInverse‖ < δ →
        InverseJacobianQuasiNewtonSmallStartConvergence D F domU U hF.xStar x0 H0)

#check (@_root_.JacobianQuasiNewtonSmallStartConvergence.ofInverseUpdateCondition :
  ∀ {n : ℕ}
  {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
  (domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))))
  (U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n)))
  (h_update :
    (∃ γ : ℝ,
      SatisfiesInverseAdditiveLocalUpdateBound U F hF.xStar hF.referenceInverse domU γ) ∨
    ∃ α₁ α₂ : ℝ,
      SatisfiesInverseSigmaLocalUpdateBound U F hF.xStar hF.referenceInverse domU α₁ α₂),
  ∃ ε > 0, ∃ δ > 0,
    ∀ x0 : EuclideanSpace ℝ (Fin n), ∀ H0 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      ‖x0 - hF.xStar‖ < ε →
      ‖H0 - hF.referenceInverse‖ < δ →
        JacobianQuasiNewtonSmallStartConvergence D F (jacobianDomOfInverse domU)
          (jacobianUpdateOfInverse U) hF.xStar x0 H0.inverse)

#check (@_root_.QuasiNewton.exists_inverseSmallStart_convergence :
  ∀ {n : ℕ}
  {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
  (domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))))
  (U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n)))
  (h_update :
    (∃ γ : ℝ,
      SatisfiesInverseAdditiveLocalUpdateBound U F hF.xStar hF.referenceInverse domU γ) ∨
    ∃ α₁ α₂ : ℝ,
      SatisfiesInverseSigmaLocalUpdateBound U F hF.xStar hF.referenceInverse domU α₁ α₂),
  ∃ ε > 0, ∃ δ > 0,
    ∀ x0 : EuclideanSpace ℝ (Fin n), ∀ H0 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      ‖x0 - hF.xStar‖ < ε →
      ‖H0 - hF.referenceInverse‖ < δ →
        (x0, H0) ∈ domU ∧
          H0.IsInvertible ∧
            InverseJacobianQuasiNewtonSmallStartConvergence D F domU U hF.xStar x0 H0)
