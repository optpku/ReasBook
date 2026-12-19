/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import SunYuanOptimizationTheoryMethods.Chapter06.Exercise_6_7
import ReasLib.Optimization.Algorithms.TrustRegion.Dogleg
import Mathlib.Tactic.Recall

noncomputable section

section

variable {n : ℕ}

private abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

namespace TrustRegionSubproblem

#check @_root_.TrustRegionSubproblem.doubleDoglegGamma

#check @_root_.TrustRegionSubproblem.doubleDoglegIntermediateNewtonStep

#check @_root_.TrustRegionSubproblem.doubleDoglegPath

recall _root_.TrustRegionSubproblem.doubleDoglegPath_eq_smul_cauchyPoint_of_le_one (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η τ : ℝ)
    (hτ : τ ≤ 1) :
    P.doubleDoglegPath h_hessianApprox_isUnit η τ = τ • P.cauchyPoint

recall _root_.TrustRegionSubproblem.doubleDoglegPath_eq_cauchyPoint_add_smul_of_one_lt_of_le_two (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η τ : ℝ)
    (hτ₁ : 1 < τ) (hτ₂ : τ ≤ 2) :
    P.doubleDoglegPath h_hessianApprox_isUnit η τ =
      P.cauchyPoint + (τ - 1) •
        (P.doubleDoglegIntermediateNewtonStep h_hessianApprox_isUnit η - P.cauchyPoint)

recall _root_.TrustRegionSubproblem.doubleDoglegPath_eq_intermediateNewtonStep_add_smul_of_two_lt (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η τ : ℝ)
    (hτ : 2 < τ) :
    P.doubleDoglegPath h_hessianApprox_isUnit η τ =
      P.doubleDoglegIntermediateNewtonStep h_hessianApprox_isUnit η +
        (τ - 2) •
          (P.newtonStep h_hessianApprox_isUnit -
            P.doubleDoglegIntermediateNewtonStep h_hessianApprox_isUnit η)

recall _root_.TrustRegionSubproblem.doubleDoglegPath_eq_doglegPath_of_le_two (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) {τ : ℝ}
    (hτ : τ ≤ 2) :
    P.doubleDoglegPath h_hessianApprox_isUnit 1 τ = P.doglegPath h_hessianApprox_isUnit τ

recall _root_.TrustRegionSubproblem.doubleDoglegIntermediateNewtonStep_one (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) :
    P.doubleDoglegIntermediateNewtonStep h_hessianApprox_isUnit 1 =
      P.newtonStep h_hessianApprox_isUnit

recall _root_.TrustRegionSubproblem.doubleDoglegPath_zero (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η : ℝ) :
    P.doubleDoglegPath h_hessianApprox_isUnit η 0 = 0

recall _root_.TrustRegionSubproblem.doubleDoglegPath_one (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η : ℝ) :
    P.doubleDoglegPath h_hessianApprox_isUnit η 1 = P.cauchyPoint

recall _root_.TrustRegionSubproblem.doubleDoglegPath_two (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η : ℝ) :
    P.doubleDoglegPath h_hessianApprox_isUnit η 2 =
      P.doubleDoglegIntermediateNewtonStep h_hessianApprox_isUnit η

recall _root_.TrustRegionSubproblem.doubleDoglegPath_three (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η : ℝ) :
    P.doubleDoglegPath h_hessianApprox_isUnit η 3 = P.newtonStep h_hessianApprox_isUnit

end TrustRegionSubproblem

end
