/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Tactic.NormNum
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_4
import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_11.Path
import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_2
import ReasLib.Optimization.Algorithms.TrustRegion.Dogleg

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Theorem_6_1_11.lean
For a positive-definite Hessian approximation and double-dogleg scaling `γ ≤ η ≤ 1`,
the step norm is nondecreasing on `[0, 2]` and the quadratic model is nonincreasing
on `[0, 3]`. Translating the step by the current iterate makes its norm the distance
from the translated point to that iterate.
-/
#check (_root_.TrustRegionSubproblem.norm_doubleDoglegPath_monotoneOn :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (h_gamma_le_eta : P.doubleDoglegGamma h_hessianApprox_posDef.isUnit ≤ η)
    (h_eta_le_one : η ≤ 1),
    MonotoneOn (fun τ : ℝ ↦ ‖P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ‖)
      (Set.Icc (0 : ℝ) 2))

#check (_root_.TrustRegionSubproblem.quadraticModel_antitoneOn_doubleDoglegPath :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (h_gamma_le_eta : P.doubleDoglegGamma h_hessianApprox_posDef.isUnit ≤ η)
    (h_eta_le_one : η ≤ 1),
    AntitoneOn (fun τ : ℝ ↦ P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ))
      (Set.Icc (0 : ℝ) 3))

#check (_root_.TrustRegionSubproblem.inner_cauchyPoint_intermediateNewtonStep_sub_nonneg :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (h_gamma_le_eta : P.doubleDoglegGamma h_hessianApprox_posDef.isUnit ≤ η),
    0 ≤ dotProduct P.cauchyPoint.ofLp
      ((P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η -
          P.cauchyPoint).ofLp))

#check (_root_.TrustRegionSubproblem.quadraticModel_cauchyPoint_le_quadraticModel_zero :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n),
    P.quadraticModel P.cauchyPoint ≤ P.quadraticModel 0)

#check (_root_.TrustRegionSubproblem.hessianApprox_mulVec_newtonStep_eq_neg_gradient :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef),
    P.hessianApprox.mulVec (P.newtonStep h_hessianApprox_posDef.isUnit).ofLp = -P.gradient.ofLp)

#check (_root_.TrustRegionSubproblem.quadraticModel_antitoneOn_cauchy_ray :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n),
    AntitoneOn (fun τ : ℝ ↦ P.quadraticModel (τ • P.cauchyPoint)) (Set.Icc (0 : ℝ) 1))

#check (_root_.TrustRegionSubproblem.quadraticModel_scaled_newtonStep_eq :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef)
    (t : ℝ),
    P.quadraticModel (t • P.newtonStep h_hessianApprox_posDef.isUnit) =
      P.quadraticModel 0 -
        (t - t ^ (2 : ℕ) / 2) *
          (-dotProduct P.gradient.ofLp (P.newtonStep h_hessianApprox_posDef.isUnit).ofLp))

#check (_root_.TrustRegionSubproblem.quadraticModel_antitoneOn_scaled_newtonStep :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ),
    AntitoneOn (fun t : ℝ ↦ P.quadraticModel (t • P.newtonStep h_hessianApprox_posDef.isUnit))
      (Set.Icc η 1))

#check (_root_.TrustRegionSubproblem.quadraticModel_antitoneOn_cauchy_to_intermediate :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (h_gamma_le_eta : P.doubleDoglegGamma h_hessianApprox_posDef.isUnit ≤ η)
    (h_eta_le_one : η ≤ 1),
    AntitoneOn
      (fun t : ℝ ↦
        P.quadraticModel
          (P.cauchyPoint + t •
            (P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η -
              P.cauchyPoint)))
      (Set.Icc (0 : ℝ) 1))

#check (_root_.TrustRegionSubproblem.doubleDoglegPath_eq_cauchyPoint_add_smul_of_one_le_of_le_two :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (τ : ℝ) (hτ₁ : 1 ≤ τ) (hτ₂ : τ ≤ 2),
    P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ =
      P.cauchyPoint + (τ - 1) •
        (P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η - P.cauchyPoint))

#check (_root_.TrustRegionSubproblem.quadraticModel_antitoneOn_doubleDoglegPath_firstLeg :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ),
    AntitoneOn (fun τ : ℝ ↦ P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ))
      (Set.Icc (0 : ℝ) 1))

#check (_root_.TrustRegionSubproblem.quadraticModel_antitoneOn_doubleDoglegPath_secondLeg :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (h_gamma_le_eta : P.doubleDoglegGamma h_hessianApprox_posDef.isUnit ≤ η)
    (h_eta_le_one : η ≤ 1),
    AntitoneOn (fun τ : ℝ ↦ P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ))
      (Set.Icc (1 : ℝ) 2))

#check (_root_.TrustRegionSubproblem.doubleDoglegPath_eq_smul_newtonStep_of_two_le :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (τ : ℝ) (hτ : 2 ≤ τ),
    P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ =
      (η + (τ - 2) * (1 - η)) • P.newtonStep h_hessianApprox_posDef.isUnit)

#check (_root_.TrustRegionSubproblem.quadraticModel_antitoneOn_doubleDoglegPath_thirdLeg :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (h_eta_le_one : η ≤ 1),
    AntitoneOn (fun τ : ℝ ↦ P.quadraticModel (P.doubleDoglegPath h_hessianApprox_posDef.isUnit η τ))
      (Set.Icc (2 : ℝ) 3))

#check (_root_.TrustRegionSubproblem.quadraticModel_intermediate_le_cauchy :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (h_gamma_le_eta : P.doubleDoglegGamma h_hessianApprox_posDef.isUnit ≤ η)
    (h_eta_le_one : η ≤ 1),
    P.quadraticModel (P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η) ≤
      P.quadraticModel P.cauchyPoint)

#check (_root_.TrustRegionSubproblem.quadraticModel_newtonStep_le_intermediate :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_posDef : P.hessianApprox.PosDef) (η : ℝ)
    (h_eta_le_one : η ≤ 1),
    P.quadraticModel (P.newtonStep h_hessianApprox_posDef.isUnit) ≤
      P.quadraticModel (P.doubleDoglegIntermediateNewtonStep h_hessianApprox_posDef.isUnit η))
