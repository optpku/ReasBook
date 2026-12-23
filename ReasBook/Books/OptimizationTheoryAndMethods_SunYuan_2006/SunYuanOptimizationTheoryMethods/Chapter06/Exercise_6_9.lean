/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Exercise_6_10
import SunYuanOptimizationTheoryMethods.Chapter06.Definition_6_1_extra_3
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_4
import Mathlib.Order.Filter.Extr
import Mathlib.LinearAlgebra.Matrix.ToLin
import ReasLib.Optimization.Algorithms.TrustRegion.WeightedCauchyPoint
import Mathlib.Tactic.Recall

noncomputable section

-- Domain sampling:
-- * primary domain: weighted trust-region subproblems and Cauchy-point constructions;
-- * inspected declarations:
--   `Mathlib.Order.Filter.Extr.IsMinOn`,
--   `TrustRegionSubproblem.gradientBoundaryStep`,
--   `TrustRegionSubproblem.IsLinearizedSolution`,
--   `TrustRegionSubproblem.gradientRayFeasibleSet`,
--   `TrustRegionSubproblem.IsCauchyPointOnGradientRay`;
-- * source/core/bridge triage:
--   the Exercise 6.10 owner `GeneralizedTrustRegionSubproblem` is the core/canonical primitive
--   data layer for weighted trust-region models in this chapter,
--   this Exercise 6.9 file is source-facing and adds the generalized steepest-descent and
--   generalized Cauchy-point formulas,
--   and the weighted-gradient ray and scale feasible sets below are bridge/view data derived
--   from that owner rather than new primitive fields.
-- Primitive-vs-derived check:
-- * `fAtCenter`, `gradient`, `hessianApprox`, `scalingMatrix`, `scalingMatrixInv`, and `radius`
--   already live in the upstream owner;
-- * `quadraticModel`, `weightedNorm`, `feasibleSet`, and the owner-level weighted metric
--   `Dᵀ D` already live there conceptually;
-- * this file therefore keeps only the Exercise 6.9-specific linearized/ray-minimization API,
--   phrased through the canonical minimizer owner `IsMinOn` and the weighted geometry
--   `(Dᵀ D)⁻¹` and `D⁻ᵀ g`.

section

namespace GeneralizedTrustRegionSubproblem

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

#check @_root_.GeneralizedTrustRegionSubproblem.linearizedModel

#check @_root_.GeneralizedTrustRegionSubproblem.inverseWeightMatrix

#check @_root_.GeneralizedTrustRegionSubproblem.inverseTransposeScaledGradient

#check @_root_.GeneralizedTrustRegionSubproblem.generalizedGradientDirection

#check @_root_.GeneralizedTrustRegionSubproblem.generalizedGradientCurvature

#check @_root_.GeneralizedTrustRegionSubproblem.scalingMatrixInv_transpose_eq_of_isSymm

/-- If `D` is symmetric, then the dual weighted gradient `D⁻ᵀ g_k` reduces to the source vector
`D⁻¹ g_k`. -/
theorem inverseTransposeScaledGradient_eq_inverseScaledGradient_of_isSymm
    (P : GeneralizedTrustRegionSubproblem n) (h_scalingMatrix_symm : P.scalingMatrix.IsSymm) :
    P.inverseTransposeScaledGradient = Matrix.toEuclideanLin P.scalingMatrixInv P.gradient := by
  -- Route correction: first normalize the stored inverse to a symmetric matrix, then rewrite the
  -- transported gradient with that stable normal form.
  have h_inv_transpose : P.scalingMatrixInv.transpose = P.scalingMatrixInv :=
    P.scalingMatrixInv_transpose_eq_of_isSymm h_scalingMatrix_symm
  -- The weighted dual gradient now uses the ordinary inverse matrix.
  rw [inverseTransposeScaledGradient, h_inv_transpose]

#check @_root_.GeneralizedTrustRegionSubproblem.inverseWeightMatrix_eq_inverseSquareMatrix_of_isSymm

#check @_root_.GeneralizedTrustRegionSubproblem.IsLinearizedSolution

#check @_root_.GeneralizedTrustRegionSubproblem.isLinearizedSolution_iff_mem_feasibleSet_and_isMinOn

#check @_root_.GeneralizedTrustRegionSubproblem.isLinearizedSolution_iff

#check @_root_.GeneralizedTrustRegionSubproblem.generalizedGradientBoundaryStep

#check @_root_.GeneralizedTrustRegionSubproblem.generalizedGradientBoundaryStep_eq_of_ne_zero

#check @_root_.GeneralizedTrustRegionSubproblem.generalizedGradientBoundaryStep_eq_zero_of_eq_zero

#check @_root_.GeneralizedTrustRegionSubproblem.generalizedGradientRaySet

#check @_root_.GeneralizedTrustRegionSubproblem.generalizedGradientRayFeasibleSet

#check @_root_.GeneralizedTrustRegionSubproblem.generalizedGradientScaleFeasibleSet

#check @_root_.GeneralizedTrustRegionSubproblem.generalizedGradientScaleFeasibleSet_eq_of_eq_zero

#check @_root_.GeneralizedTrustRegionSubproblem.IsGeneralizedCauchyScale

/-- `IsGeneralizedCauchyScale` keeps the source-facing positivity/feasibility clause and
packages ray minimization through `IsMinOn` on the feasible scale set. -/
theorem isGeneralizedCauchyScale_iff_mem_generalizedGradientScaleFeasibleSet_and_isMinOn
    (P : GeneralizedTrustRegionSubproblem n) (τk : ℝ) :
    P.IsGeneralizedCauchyScale τk ↔
      τk ∈ P.generalizedGradientScaleFeasibleSet ∧
        IsMinOn
          (fun τ : ℝ ↦ P.quadraticModel (τ • P.generalizedGradientBoundaryStep))
          P.generalizedGradientScaleFeasibleSet τk :=
  Iff.rfl

#check @_root_.GeneralizedTrustRegionSubproblem.isGeneralizedCauchyScale_iff_of_eq_zero

/-- Helper for Chapter06 Exercise 6.9: the standardized gradient is exactly the weighted dual
gradient `D⁻ᵀ g_k`. -/
theorem toTrustRegionSubproblem_gradient_eq_inverseTransposeScaledGradient
    (P : GeneralizedTrustRegionSubproblem n) :
    P.toTrustRegionSubproblem.gradient = P.inverseTransposeScaledGradient := by
  -- Both sides are the same Euclidean-space image of `D⁻ᵀ g_k`.
  rfl

recall _root_.GeneralizedTrustRegionSubproblem.linearizedModel_eq_standardized_linearizedModel (P : GeneralizedTrustRegionSubproblem n) (s : Point) :
    P.linearizedModel s =
      P.fAtCenter + dotProduct P.toTrustRegionSubproblem.gradient (P.standardizeStep s)

#check @_root_.GeneralizedTrustRegionSubproblem.isLinearizedSolution_iff_standardized_isLinearizedSolution

#check @_root_.GeneralizedTrustRegionSubproblem.inverseTransposeScaledGradient_ne_zero_of_ne_zero

recall _root_.GeneralizedTrustRegionSubproblem.standardizeStep_generalizedGradientDirection (P : GeneralizedTrustRegionSubproblem n) :
    P.standardizeStep P.generalizedGradientDirection = P.toTrustRegionSubproblem.gradient

#check @_root_.GeneralizedTrustRegionSubproblem.standardizeStep_generalizedGradientBoundaryStep

namespace TrustRegionSubproblem

/-- Helper for Chapter06 Exercise 6.9: on the ordinary Euclidean ball, a nonzero-gradient
linearized minimizer is the boundary steepest-descent step. -/
theorem gradientBoundaryStep_eq_of_isLinearizedSolution
    (Q : TrustRegionSubproblem n) {y : Point} (h_gradient : Q.gradient ≠ 0)
    (h_y : Q.IsLinearizedSolution y) :
    y = Q.gradientBoundaryStep := by
  rw [Q.isLinearizedSolution_iff] at h_y
  rcases h_y with ⟨hy_feasible, hmin⟩
  have hy_norm_le : ‖y‖ ≤ Q.radius :=
    (Q.mem_feasibleSet_iff y).1 hy_feasible
  have hlin :
      ∀ s : Point, s ∈ Q.feasibleSet → 0 ≤ dotProduct (s - y) Q.gradient := by
    intro s hs
    have hcompare : dotProduct Q.gradient y ≤ dotProduct Q.gradient s :=
      hmin s hs
    have hsub : 0 ≤ dotProduct Q.gradient s - dotProduct Q.gradient y :=
      sub_nonneg.mpr hcompare
    simpa [dotProduct_sub, dotProduct_comm, sub_eq_add_neg, add_comm, add_left_comm,
      add_assoc] using hsub
  -- The closed-ball normal-cone lemma packages the equality case of the linear minimization.
  rcases Q.exists_multiplier_of_ballLinearMin hy_norm_le hlin with
    ⟨lambdaStar, hlambda_nonneg, hresidual, hcomplementarity⟩
  have hlambda_ne : lambdaStar ≠ 0 := by
    intro hlambda_zero
    apply h_gradient
    simp [hresidual, hlambda_zero]
  have hlambda_pos : 0 < lambdaStar :=
    lt_of_le_of_ne hlambda_nonneg (Ne.symm hlambda_ne)
  have hy_boundary : ‖y‖ = Q.radius := by
    have hgap_zero : Q.radius - ‖y‖ = 0 := by
      exact (eq_zero_or_eq_zero_of_mul_eq_zero hcomplementarity).resolve_left hlambda_ne
    linarith
  have hgrad_norm :
      ‖Q.gradient‖ = lambdaStar * Q.radius := by
    calc
      ‖Q.gradient‖ = ‖-lambdaStar • y‖ := by rw [hresidual]
      _ = |(-lambdaStar : ℝ)| * ‖y‖ := norm_smul _ _
      _ = lambdaStar * Q.radius := by
            rw [abs_of_nonpos (neg_nonpos.mpr hlambda_nonneg), neg_neg, hy_boundary]
  have hscale :
      (Q.radius / ‖Q.gradient‖) * lambdaStar = 1 := by
    have hgrad_norm_ne : ‖Q.gradient‖ ≠ 0 :=
      norm_ne_zero_iff.mpr h_gradient
    calc
      (Q.radius / ‖Q.gradient‖) * lambdaStar = (Q.radius * lambdaStar) / ‖Q.gradient‖ := by ring
      _ = ‖Q.gradient‖ / ‖Q.gradient‖ := by rw [hgrad_norm, mul_comm]
      _ = 1 := by exact div_self hgrad_norm_ne
  have hy_formula :
      y = -((Q.radius / ‖Q.gradient‖) : ℝ) • Q.gradient := by
    -- Rescale the normal-cone identity to recover the explicit boundary-step formula.
    calc
      y = ((Q.radius / ‖Q.gradient‖) * lambdaStar) • y := by rw [hscale, one_smul]
      _ = -((Q.radius / ‖Q.gradient‖) : ℝ) • Q.gradient := by
            rw [hresidual]
            simp [smul_smul]
  -- Rescale the normal-cone identity to recover the explicit boundary step formula.
  calc
    y = -((Q.radius / ‖Q.gradient‖) : ℝ) • Q.gradient := hy_formula
    _ = Q.gradientBoundaryStep := by
      symm
      exact Q.gradientBoundaryStep_eq_of_ne_zero h_gradient

end TrustRegionSubproblem

#check @_root_.GeneralizedTrustRegionSubproblem.isGeneralizedCauchyScale_iff

#check @_root_.GeneralizedTrustRegionSubproblem.IsGeneralizedCauchyPointOnGradientRay

/-- `IsGeneralizedCauchyPointOnGradientRay` keeps the source-facing feasible-ray clause and
packages weighted ray minimization through the canonical `IsMinOn` owner. -/
theorem
    isGeneralizedCauchyPointOnGradientRay_iff_mem_generalizedGradientRayFeasibleSet_and_isMinOn
    (P : GeneralizedTrustRegionSubproblem n) (sC : Point) :
    P.IsGeneralizedCauchyPointOnGradientRay sC ↔
      sC ∈ P.generalizedGradientRayFeasibleSet ∧
        IsMinOn P.quadraticModel P.generalizedGradientRayFeasibleSet sC :=
  Iff.rfl

#check @_root_.GeneralizedTrustRegionSubproblem.isGeneralizedCauchyPointOnGradientRay_iff

#check @_root_.GeneralizedTrustRegionSubproblem.generalizedCauchyScale

#check @_root_.GeneralizedTrustRegionSubproblem.generalizedCauchyPoint

section

variable (P : GeneralizedTrustRegionSubproblem n)

#check @_root_.GeneralizedTrustRegionSubproblem.generalizedGradientBoundaryStep_eq_of_isLinearizedSolution

/-- Helper for Chapter06 Exercise 6.9: the standardized curvature scalar is exactly the weighted
curvature `g_kᵀ (Dᵀ D)⁻¹ B_k (Dᵀ D)⁻¹ g_k`. -/
theorem toTrustRegionSubproblem_gradientCurvature_eq_generalizedGradientCurvature :
    P.toTrustRegionSubproblem.gradientCurvature = P.generalizedGradientCurvature := by
  -- Evaluate both quadratic forms in raw coordinates and collapse the two `D⁻¹` factors into
  -- the stored inverse-weight matrix.
  rw [TrustRegionSubproblem.gradientCurvature,
    GeneralizedTrustRegionSubproblem.generalizedGradientCurvature]
  calc
    dotProduct P.toTrustRegionSubproblem.gradient
        (P.toTrustRegionSubproblem.hessianApprox.mulVec P.toTrustRegionSubproblem.gradient)
      =
        dotProduct (P.scalingMatrixInv.transpose.mulVec P.gradient.ofLp)
          (P.scalingMatrixInv.transpose.mulVec
            ((P.hessianApprox * P.inverseWeightMatrix).mulVec P.gradient.ofLp)) := by
          simp [GeneralizedTrustRegionSubproblem.toTrustRegionSubproblem,
            GeneralizedTrustRegionSubproblem.inverseWeightMatrix, Matrix.mulVec_mulVec,
            Matrix.mul_assoc]
    _ =
        dotProduct P.gradient.ofLp
          (P.scalingMatrixInv.mulVec
            ((P.scalingMatrixInv.transpose.mulVec
              ((P.hessianApprox * P.inverseWeightMatrix).mulVec P.gradient.ofLp)))) := by
          rw [dotProduct_comm]
          simpa using
            (Matrix.dotProduct_transpose_mulVec (A := P.scalingMatrixInv)
              (x := P.scalingMatrixInv.transpose.mulVec
                ((P.hessianApprox * P.inverseWeightMatrix).mulVec P.gradient.ofLp))
              (y := P.gradient.ofLp))
    _ =
        dotProduct P.gradient.ofLp
          ((P.inverseWeightMatrix * P.hessianApprox * P.inverseWeightMatrix).mulVec
            P.gradient.ofLp) := by
          rw [Matrix.mul_assoc]
          simp [GeneralizedTrustRegionSubproblem.inverseWeightMatrix,
            Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct P.gradient
          (Matrix.toEuclideanLin
            (P.inverseWeightMatrix * P.hessianApprox * P.inverseWeightMatrix) P.gradient) := by
          rw [Matrix.mul_assoc]
          rfl

/-- Helper for Chapter06 Exercise 6.9: the weighted explicit scale is exactly the ordinary
Cauchy-point scale of the standardized problem. -/
theorem generalizedCauchyScale_eq_toTrustRegionSubproblem_cauchyPointScale :
    P.generalizedCauchyScale = P.toTrustRegionSubproblem.cauchyPointScale := by
  -- Rewrite the weighted source formula through the standardized gradient and curvature bridges.
  rw [GeneralizedTrustRegionSubproblem.generalizedCauchyScale,
    TrustRegionSubproblem.cauchyPointScale,
    P.toTrustRegionSubproblem_gradientCurvature_eq_generalizedGradientCurvature]
  rw [P.toTrustRegionSubproblem_gradient_eq_inverseTransposeScaledGradient]
  simp [GeneralizedTrustRegionSubproblem.toTrustRegionSubproblem]

#check @_root_.GeneralizedTrustRegionSubproblem.standardizeStep_smul_generalizedGradientBoundaryStep

#check @_root_.GeneralizedTrustRegionSubproblem.smul_generalizedGradientBoundaryStep_mem_feasibleSet_iff

#check @_root_.GeneralizedTrustRegionSubproblem.generalizedCauchyScale_isGeneralizedCauchyScale

/-- Part (2) of Chapter06 Exercise 6.9: the generalized Cauchy point `s_k^c` is characterized by the
source minimization property
`q^(k) (s_k^c) = min { q^(k) (s) | s = τ s_k^G, ‖D s‖ ≤ Δ_k }`
along the positive ray through `s_k^G`. -/
theorem generalizedCauchyPoint_isGeneralizedCauchyPointOnGradientRay :
    P.IsGeneralizedCauchyPointOnGradientRay P.generalizedCauchyPoint := by
  -- Repackage the scale-level minimizer directly as a point-level minimizer on the same ray.
  have h_scale_min : P.IsGeneralizedCauchyScale P.generalizedCauchyScale :=
    P.generalizedCauchyScale_isGeneralizedCauchyScale
  rw [P.isGeneralizedCauchyPointOnGradientRay_iff]
  rw [P.isGeneralizedCauchyScale_iff] at h_scale_min
  rcases h_scale_min with ⟨hτ_pos, hτ_feasible, hτ_min⟩
  refine ⟨?_, P.generalizedCauchyScale, hτ_pos, rfl, ?_⟩
  · simpa [GeneralizedTrustRegionSubproblem.generalizedCauchyPoint] using hτ_feasible
  · intro s hs_ray hs_feasible
    rcases hs_ray with ⟨τ, hτ, rfl⟩
    simpa [GeneralizedTrustRegionSubproblem.generalizedCauchyPoint] using
      hτ_min τ hτ hs_feasible

#check @_root_.GeneralizedTrustRegionSubproblem.generalizedCauchyPoint_eq

#check @_root_.GeneralizedTrustRegionSubproblem.eq_generalizedCauchyScale_of_isGeneralizedCauchyScale

#check @_root_.GeneralizedTrustRegionSubproblem.generalizedCauchyScale_eq_piecewise

end

end GeneralizedTrustRegionSubproblem

end
