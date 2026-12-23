/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_4_extra_1
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_3
import ReasLib.Optimization.QuasiNewton.SmallStart

/- The fixed-start criterion for Corollary 5.4.12 uses the inverse update bounds of Theorem
5.4.10. From an invertible initial inverse approximation and the fixed-start convergence
guarantee, a run whose inverse-error norms have a subsequence tending to zero converges
Q-superlinearly to the selected zero. -/
#check (_root_.InverseJacobianQuasiNewtonSmallStartConvergence.qSuperlinear_of_inverseErrorSubseq :
  ∀ {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))}
    {U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n))}
    {x0 : EuclideanSpace ℝ (Fin n)} {H0 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (_h_update :
      (∃ γ : ℝ,
        SatisfiesInverseAdditiveLocalUpdateBound U F hF.xStar hF.referenceInverse domU γ) ∨
      ∃ α₁ α₂ : ℝ,
        SatisfiesInverseSigmaLocalUpdateBound U F hF.xStar hF.referenceInverse domU α₁ α₂)
    (_hsmall :
      InverseJacobianQuasiNewtonSmallStartConvergence D F domU U hF.xStar x0 H0)
    (_hH0inv : H0.IsInvertible)
    (A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0)
    (_h_vanishing :
      HasSubsequenceTendstoTo (fun k ↦ ‖A.H k - hF.referenceInverse‖) 0),
    HasQSuperlinearConvergenceTo A.x hF.xStar)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Corollary_5_4_12.lean
Corollary 5.4.12. In the small-start regime of Theorem 5.4.10, each inverse-side quasi-Newton
run whose inverse-approximation errors `‖H k - hF.referenceInverse‖` have a subsequence
converging to zero converges Q-superlinearly to `hF.xStar`. The same two radii furnish the
fixed-start convergence guarantee. -/
#check (_root_.QuasiNewton.smallStart_qSuperlinear_of_inverseErrorSubseq :
  ∀ {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    (domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))))
    (U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n)))
    (_h_update :
      (∃ γ : ℝ,
        SatisfiesInverseAdditiveLocalUpdateBound U F hF.xStar hF.referenceInverse domU γ) ∨
      ∃ α₁ α₂ : ℝ,
        SatisfiesInverseSigmaLocalUpdateBound U F hF.xStar hF.referenceInverse domU α₁ α₂),
    ∃ ε > 0, ∃ δ > 0,
      ∀ x0 : EuclideanSpace ℝ (Fin n), ∀ H0 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
        ‖x0 - hF.xStar‖ < ε →
        ‖H0 - hF.referenceInverse‖ < δ →
          InverseJacobianQuasiNewtonSmallStartConvergence D F domU U hF.xStar x0 H0 ∧
            ∀ A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0,
              HasSubsequenceTendstoTo (fun k ↦ ‖A.H k - hF.referenceInverse‖) 0 →
                HasQSuperlinearConvergenceTo A.x hF.xStar)
