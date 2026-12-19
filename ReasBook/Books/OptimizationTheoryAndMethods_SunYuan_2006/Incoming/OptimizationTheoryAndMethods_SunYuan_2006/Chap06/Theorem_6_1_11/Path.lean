/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.Algorithms.TrustRegion.Dogleg

#check (_root_.TrustRegionSubproblem.doubleDoglegGamma :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox),
      ℝ)

#check (_root_.TrustRegionSubproblem.doubleDoglegIntermediateNewtonStep :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η : ℝ),
      EuclideanSpace ℝ (Fin n))

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Theorem_6_1_11/Path.lean
The double-dogleg path and its branch, agreement, and endpoint laws.
-/
#check (_root_.TrustRegionSubproblem.doubleDoglegPath :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox)
    (η : ℝ) (τ : ℝ),
      EuclideanSpace ℝ (Fin n))

#check (_root_.TrustRegionSubproblem.doubleDoglegPath_eq_smul_cauchyPoint_of_le_one :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η τ : ℝ)
    (hτ : τ ≤ 1),
      P.doubleDoglegPath h_hessianApprox_isUnit η τ = τ • P.cauchyPoint)

#check (_root_.TrustRegionSubproblem.doubleDoglegPath_eq_cauchyPoint_add_smul_of_one_lt_of_le_two :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η τ : ℝ)
    (hτ₁ : 1 < τ) (hτ₂ : τ ≤ 2),
      P.doubleDoglegPath h_hessianApprox_isUnit η τ =
        P.cauchyPoint + (τ - 1) •
          (P.doubleDoglegIntermediateNewtonStep h_hessianApprox_isUnit η - P.cauchyPoint))

#check (_root_.TrustRegionSubproblem.doubleDoglegPath_eq_intermediateNewtonStep_add_smul_of_two_lt :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η τ : ℝ)
    (hτ : 2 < τ),
      P.doubleDoglegPath h_hessianApprox_isUnit η τ =
        P.doubleDoglegIntermediateNewtonStep h_hessianApprox_isUnit η +
          (τ - 2) •
            (P.newtonStep h_hessianApprox_isUnit -
              P.doubleDoglegIntermediateNewtonStep h_hessianApprox_isUnit η))

#check (_root_.TrustRegionSubproblem.doubleDoglegPath_eq_doglegPath_of_le_two :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) {τ : ℝ}
    (hτ : τ ≤ 2),
      P.doubleDoglegPath h_hessianApprox_isUnit 1 τ = P.doglegPath h_hessianApprox_isUnit τ)

#check (_root_.TrustRegionSubproblem.doubleDoglegIntermediateNewtonStep_one :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox),
      P.doubleDoglegIntermediateNewtonStep h_hessianApprox_isUnit 1 =
        P.newtonStep h_hessianApprox_isUnit)

#check (_root_.TrustRegionSubproblem.doubleDoglegPath_zero :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η : ℝ),
      P.doubleDoglegPath h_hessianApprox_isUnit η 0 = 0)

#check (_root_.TrustRegionSubproblem.doubleDoglegPath_one :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η : ℝ),
      P.doubleDoglegPath h_hessianApprox_isUnit η 1 = P.cauchyPoint)

#check (_root_.TrustRegionSubproblem.doubleDoglegPath_two :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η : ℝ),
      P.doubleDoglegPath h_hessianApprox_isUnit η 2 =
        P.doubleDoglegIntermediateNewtonStep h_hessianApprox_isUnit η)

#check (_root_.TrustRegionSubproblem.doubleDoglegPath_three :
    ∀ {n : ℕ}
    (P : TrustRegionSubproblem n) (h_hessianApprox_isUnit : IsUnit P.hessianApprox) (η : ℝ),
      P.doubleDoglegPath h_hessianApprox_isUnit η 3 = P.newtonStep h_hessianApprox_isUnit)
