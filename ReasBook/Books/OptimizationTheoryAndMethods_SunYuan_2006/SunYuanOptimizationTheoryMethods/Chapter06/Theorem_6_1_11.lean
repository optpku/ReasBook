/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Tactic.NormNum
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_4
import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_11.Path
import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_2
import ReasLib.Optimization.Algorithms.TrustRegion.Dogleg
import ReasLib.Optimization.Algorithms.TrustRegion.CauchyPoint
import Mathlib.Tactic.Recall

noncomputable section

section

variable {n : ℕ}

-- Local declaration justification (source-local notation): this item follows the book's fixed
-- trust-region step space `ℝ^n`, and keeping `Point` file-local avoids exporting a redundant
-- public alias solely for theorem readability.
local notation "Point" => EuclideanSpace ℝ (Fin n)

-- Domain sampling for this refine pass:
-- * Primary domain: step-space trust-region geometry for the Chapter 6 owner
--   `TrustRegionSubproblem`.
-- * Inspected owner/data declarations: `TrustRegionSubproblem.quadraticModel`,
--   `TrustRegionSubproblem.cauchyPoint`, `TrustRegionSubproblem.newtonStep`, and
--   `TrustRegionSubproblem.doglegPath`.
-- * Primitive owner data already lives in `TrustRegionSubproblem`; the Cauchy point and Newton
--   step are derived owner API.
-- * The reusable double-dogleg ratio/path and breakpoint API now lives in the item-owned
--   foundation module `Theorem_6_1_11.Path`.
-- * This file keeps only the source-facing monotonicity theorems and theorem-local proof helpers
--   in the positive-definite Hessian regime. Translated `xk + …` points remain bridge
--   expressions for source-facing distance statements.

namespace TrustRegionSubproblem

recall _root_.TrustRegionSubproblem.inner_cauchyPoint_intermediateNewtonStep_sub_nonneg (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (h_gamma_le_eta : P.doubleDoglegGamma h_hessianApprox_posDef.isUnit ≤ η) :
    0 ≤ dotProduct P.cauchyPoint.ofLp
      ((P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η -
          P.cauchyPoint).ofLp)

recall _root_.TrustRegionSubproblem.norm_doubleDoglegPath_monotoneOn (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (h_gamma_le_eta : P.doubleDoglegGamma h_hessianApprox_posDef.isUnit ≤ η)
    (h_eta_le_one : η ≤ 1) :
    MonotoneOn (fun τ : ℝ ↦ ‖P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ‖)
      (Set.Icc (0 : ℝ) 2)

#check @_root_.TrustRegionSubproblem.quadraticModel_cauchyPoint_le_quadraticModel_zero

variable (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
variable (h_gamma_le_eta : P.doubleDoglegGamma h_hessianApprox_posDef.isUnit ≤ η)
variable (h_eta_le_one : η ≤ 1)

recall _root_.TrustRegionSubproblem.hessianApprox_mulVec_newtonStep_eq_neg_gradient :
    P.hessianApprox.mulVec (P.newtonStep h_hessianApprox_posDef.isUnit) = -P.gradient

#check @_root_.TrustRegionSubproblem.quadraticModel_antitoneOn_cauchy_ray

recall _root_.TrustRegionSubproblem.quadraticModel_scaled_newtonStep_eq (t : ℝ)
    :
    P (t • P.newtonStep h_hessianApprox_posDef.isUnit) =
      P 0 -
        (t - t ^ (2 : ℕ) / 2) *
          (-dotProduct P.gradient (P.newtonStep h_hessianApprox_posDef.isUnit))

recall _root_.TrustRegionSubproblem.quadraticModel_antitoneOn_scaled_newtonStep :
    AntitoneOn (fun t : ℝ ↦ P (t • P.newtonStep h_hessianApprox_posDef.isUnit))
      (Set.Icc η 1)

recall _root_.TrustRegionSubproblem.quadraticModel_antitoneOn_cauchy_to_intermediate (h_gamma_le_eta : P.doubleDoglegGamma h_hessianApprox_posDef.isUnit ≤ η)
    (h_eta_le_one : η ≤ 1)
    :
    AntitoneOn
      (fun t : ℝ ↦
        P
          (P.cauchyPoint + t •
            (P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η -
              P.cauchyPoint)))
      (Set.Icc (0 : ℝ) 1)

recall _root_.TrustRegionSubproblem.doubleDoglegPath_eq_cauchyPoint_add_smul_of_one_le_of_le_two (τ : ℝ) (hτ₁ : 1 ≤ τ) (hτ₂ : τ ≤ 2)
    :
    P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ =
      P.cauchyPoint + (τ - 1) •
        (P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η - P.cauchyPoint)

recall _root_.TrustRegionSubproblem.quadraticModel_antitoneOn_doubleDoglegPath_firstLeg :
    AntitoneOn (fun τ : ℝ ↦ P (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ))
      (Set.Icc (0 : ℝ) 1)

recall _root_.TrustRegionSubproblem.quadraticModel_antitoneOn_doubleDoglegPath_secondLeg (h_gamma_le_eta : P.doubleDoglegGamma h_hessianApprox_posDef.isUnit ≤ η)
    (h_eta_le_one : η ≤ 1)
    :
    AntitoneOn (fun τ : ℝ ↦ P (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ))
      (Set.Icc (1 : ℝ) 2)

/-- Helper for Chapter06 Theorem 6.1.11: on the third double-dogleg leg, the path is an affine
reparameterization of the Newton ray. -/
theorem doubleDoglegPath_eq_smul_newtonStep_of_two_lt
    (τ : ℝ) (hτ : 2 < τ)
    :
    P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ =
      (η + (τ - 2) * (1 - η)) • P.newtonStep h_hessianApprox_posDef.isUnit := by
  let sN : Point := P.newtonStep h_hessianApprox_posDef.isUnit
  rw [P.doubleDoglegPath_eq_intermediateNewtonStep_add_smul_of_two_lt
    h_hessianApprox_posDef.isUnit η τ hτ]
  change η • sN + (τ - 2) • (sN - η • sN) =
    (η + (τ - 2) * (1 - η)) • sN
  calc
    η • sN + (τ - 2) • (sN - η • sN)
        = η • sN + ((τ - 2) • sN - (τ - 2) • (η • sN)) := by
            rw [smul_sub]
    _ = η • sN + ((τ - 2) • sN + (τ - 2) • (-η • sN)) := by
          simp [sub_eq_add_neg]
    _ = η • sN + ((τ - 2) • sN + (-((τ - 2) * η)) • sN) := by
          simp [smul_smul]
    _ = (η + ((τ - 2) + -((τ - 2) * η))) • sN := by
          rw [← add_smul, ← add_smul]
    _ = (η + (τ - 2) * (1 - η)) • sN := by
          congr 1
          ring

recall _root_.TrustRegionSubproblem.doubleDoglegPath_eq_smul_newtonStep_of_two_le (τ : ℝ) (hτ : 2 ≤ τ)
    :
    P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ =
      (η + (τ - 2) * (1 - η)) • P.newtonStep h_hessianApprox_posDef.isUnit

recall _root_.TrustRegionSubproblem.quadraticModel_antitoneOn_doubleDoglegPath_thirdLeg (h_eta_le_one : η ≤ 1)
    :
    AntitoneOn (fun τ : ℝ ↦ P (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ))
      (Set.Icc (2 : ℝ) 3)

recall _root_.TrustRegionSubproblem.quadraticModel_intermediate_le_cauchy (h_gamma_le_eta : P.doubleDoglegGamma h_hessianApprox_posDef.isUnit ≤ η)
    (h_eta_le_one : η ≤ 1)
    :
    P (P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η) ≤
      P P.cauchyPoint

recall _root_.TrustRegionSubproblem.quadraticModel_newtonStep_le_intermediate (h_eta_le_one : η ≤ 1)
    :
    P (P.newtonStep h_hessianApprox_posDef.isUnit) ≤
      P (P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η)

recall _root_.TrustRegionSubproblem.quadraticModel_antitoneOn_doubleDoglegPath (h_gamma_le_eta : P.doubleDoglegGamma h_hessianApprox_posDef.isUnit ≤ η)
    (h_eta_le_one : η ≤ 1)
    :
    AntitoneOn (fun τ : ℝ ↦ P (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ))
      (Set.Icc (0 : ℝ) 3)

end TrustRegionSubproblem

end
