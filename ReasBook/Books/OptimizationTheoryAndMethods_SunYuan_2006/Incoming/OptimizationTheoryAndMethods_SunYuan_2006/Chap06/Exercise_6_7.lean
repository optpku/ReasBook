/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter06.Definition_6_1_extra_3
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
import ReasLib.Analysis.Matrix.InverseQuadratic
import ReasLib.Optimization.Algorithms.TrustRegion.Dogleg

open scoped InnerProductSpace

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Exercise_6_7.lean
The dogleg path first follows the ray from zero to the Cauchy point at parameter `1`,
then follows the segment from the Cauchy point to the Newton step `-B_k⁻¹ g_k`.
The construction requires an invertible Hessian approximation. With positive definiteness,
the norm along the path is nondecreasing on the standard parameter interval `[0, 2]`.
-/
#check (_root_.TrustRegionSubproblem.norm_doglegPath_monotoneOn :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n) (h : P.hessianApprox.PosDef),
    MonotoneOn (fun τ : ℝ ↦ ‖P.doglegPath h.isUnit τ‖) (Set.Icc (0 : ℝ) 2))

#check (_root_.TrustRegionSubproblem.newtonStep :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n), IsUnit P.hessianApprox → EuclideanSpace ℝ (Fin n))

#check (_root_.TrustRegionSubproblem.doglegPath :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n), IsUnit P.hessianApprox → ℝ → EuclideanSpace ℝ (Fin n))

#check (_root_.TrustRegionSubproblem.doglegPath_eq_smul_cauchyPoint_of_le_one :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n) (h : IsUnit P.hessianApprox) (τ : ℝ),
    τ ≤ 1 → P.doglegPath h τ = τ • P.cauchyPoint)

#check (_root_.TrustRegionSubproblem.doglegPath_eq_cauchyPoint_add_smul_of_one_lt :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n) (h : IsUnit P.hessianApprox) (τ : ℝ),
    1 < τ → P.doglegPath h τ = P.cauchyPoint + (τ - 1) • (P.newtonStep h - P.cauchyPoint))

#check (_root_.TrustRegionSubproblem.ofLp_newtonStep_eq_neg_mulVec_inv :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n) (h : IsUnit P.hessianApprox),
    (P.newtonStep h).ofLp = -((P.hessianApprox⁻¹).mulVec P.gradient.ofLp))

#check (_root_.euclideanSpace_inner_eq_sum_mul :
  ∀ {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)), ⟪x, y⟫_ℝ = dotProduct x.ofLp y.ofLp)

#check (_root_.TrustRegionSubproblem.norm_add_smul_sub_monotoneOn_of_inner_nonneg :
  ∀ {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}, 0 ≤ dotProduct x.ofLp (y - x).ofLp →
    MonotoneOn (fun t : ℝ ↦ ‖x + t • (y - x)‖) (Set.Ici (0 : ℝ)))

#check (_root_.Matrix.PosDef.dotProduct_self_sq_le_mulVec_mulVec_inv :
  ∀ {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}, B.PosDef → ∀ g : Fin n → ℝ,
    (dotProduct g g) ^ 2 ≤ dotProduct g (B.mulVec g) * dotProduct g ((B⁻¹).mulVec g))

#check (_root_.TrustRegionSubproblem.gradientNormFourth_le_gradientCurvature_mul_inverseQuadratic :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n), P.hessianApprox.PosDef →
    ‖P.gradient‖ ^ 4 ≤ P.gradientCurvature *
      dotProduct P.gradient.ofLp ((P.hessianApprox⁻¹).mulVec P.gradient.ofLp))
