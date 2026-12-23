/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Order.Filter.Extr
import SunYuanOptimizationTheoryMethods.Chapter06.Definition_6_1_extra_1
import ReasLib.Optimization.Algorithms.TrustRegion.CauchyPoint
import Mathlib.Tactic.Recall

noncomputable section

open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

-- Chapter 6 already owns the trust-region quadratic model, feasible set, and predicted reduction
-- through `Definition_6_1_extra_1`.
-- Relevant minimizer style in this domain:
-- * `Mathlib.Order.Filter.Extr.IsMinOn` / `isMinOn_iff` is the canonical minimizer API.
-- * `TrustRegionSubproblem.isSolution_iff_mem_feasibleSet_and_isMinOn`
--   already uses that API for trust-region solutions.
-- This file therefore keeps the source-facing linearized and Cauchy-point predicates, but
-- organizes their minimization clauses around `IsMinOn` instead of a parallel `∀`-based owner.

#check @_root_.TrustRegionSubproblem.gradientCurvature

#check @_root_.TrustRegionSubproblem.IsLinearizedSolution

recall _root_.TrustRegionSubproblem.isLinearizedSolution_iff_mem_feasibleSet_and_isMinOn (P : TrustRegionSubproblem n) (sG : Point) :
    P.IsLinearizedSolution sG ↔
      sG ∈ P.feasibleSet ∧
        IsMinOn (fun s : Point ↦ dotProduct P.gradient s) P.feasibleSet sG

recall _root_.TrustRegionSubproblem.isLinearizedSolution_iff (P : TrustRegionSubproblem n) (sG : Point) :
    P.IsLinearizedSolution sG ↔
      sG ∈ P.feasibleSet ∧
        ∀ s : Point, s ∈ P.feasibleSet →
          dotProduct P.gradient sG ≤ dotProduct P.gradient s

#check @_root_.TrustRegionSubproblem.gradientBoundaryStep

recall _root_.TrustRegionSubproblem.gradientBoundaryStep_eq_of_ne_zero (P : TrustRegionSubproblem n) (h_grad : P.gradient ≠ 0) :
    P.gradientBoundaryStep = -((P.radius / ‖P.gradient‖) : ℝ) • P.gradient

recall _root_.TrustRegionSubproblem.gradientBoundaryStep_eq_zero_of_eq_zero (P : TrustRegionSubproblem n) (h_grad : P.gradient = 0) :
    P.gradientBoundaryStep = 0

recall _root_.TrustRegionSubproblem.gradientBoundaryStep_norm_eq_radius_of_ne_zero (P : TrustRegionSubproblem n) (h_grad : P.gradient ≠ 0) :
    ‖P.gradientBoundaryStep‖ = P.radius

#check @_root_.TrustRegionSubproblem.gradientBoundaryStep_isLinearizedSolution

#check @_root_.TrustRegionSubproblem.gradientRaySet

#check @_root_.TrustRegionSubproblem.gradientRayFeasibleSet

#check @_root_.TrustRegionSubproblem.cauchyPointScale

#check @_root_.TrustRegionSubproblem.cauchyPointScale_eq_one_of_nonpos_curvature

recall _root_.TrustRegionSubproblem.cauchyPointScale_eq_min_of_pos_curvature (P : TrustRegionSubproblem n)
    (h_curv : 0 < P.gradientCurvature) :
    P.cauchyPointScale =
      min ((‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature)) 1

#check @_root_.TrustRegionSubproblem.cauchyPointScale_nonneg

#check @_root_.TrustRegionSubproblem.cauchyPointScale_le_one

#check @_root_.TrustRegionSubproblem.cauchyPoint

#check @_root_.TrustRegionSubproblem.IsCauchyPointOnGradientRay

#check @_root_.TrustRegionSubproblem.isCauchyPointOnGradientRay_iff_mem_gradientRayFeasibleSet_and_isMinOn

#check @_root_.TrustRegionSubproblem.isCauchyPointOnGradientRay_iff

recall _root_.TrustRegionSubproblem.nonneg_smul_gradientBoundaryStep_mem_feasibleSet_iff (P : TrustRegionSubproblem n) (h_grad : P.gradient ≠ 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    τ • P.gradientBoundaryStep ∈ P.feasibleSet ↔ τ ≤ 1

recall _root_.TrustRegionSubproblem.predictedReduction_smul_gradientBoundaryStep_eq_of_ne_zero (P : TrustRegionSubproblem n) (h_grad : P.gradient ≠ 0) (τ : ℝ) :
    P.predictedReduction (τ • P.gradientBoundaryStep) =
      τ * P.radius * ‖P.gradient‖ -
        (1 / 2 : ℝ) * τ ^ (2 : ℕ) * P.radius ^ (2 : ℕ) * P.gradientCurvature /
          (‖P.gradient‖ ^ (2 : ℕ))

/-- Helper for Chapter06 Definition 6.1-extra-3: among feasible nonnegative multiples of the
boundary steepest-descent step, the stored Cauchy scale gives the smallest quadratic-model
value. -/
lemma TrustRegionSubproblem.cauchyPoint_onGradientRay_le_of_feasible
    (P : TrustRegionSubproblem n) (h_grad : P.gradient ≠ 0)
    {τ : ℝ} (hτ : 0 ≤ τ) (hfeas : τ • P.gradientBoundaryStep ∈ P.feasibleSet) :
    P (P.cauchyPointScale • P.gradientBoundaryStep) ≤ P (τ • P.gradientBoundaryStep) := by
  have hnorm_pos : 0 < ‖P.gradient‖ := norm_pos_iff.mpr h_grad
  have hτ_le_one : τ ≤ 1 :=
    (P.nonneg_smul_gradientBoundaryStep_mem_feasibleSet_iff h_grad hτ).1 hfeas
  have hpred :
      P.predictedReduction (τ • P.gradientBoundaryStep) ≤
        P.predictedReduction (P.cauchyPointScale • P.gradientBoundaryStep) := by
    by_cases h_curv : P.gradientCurvature ≤ 0
    · have hτk_eq : P.cauchyPointScale = 1 :=
        P.cauchyPointScale_eq_one_of_nonpos_curvature h_curv
      have hboundary_formula (u : ℝ) :
          P.predictedReduction ((1 : ℝ) • P.gradientBoundaryStep) -
              P.predictedReduction (u • P.gradientBoundaryStep) =
            P.radius * (1 - u) *
                (2 * ‖P.gradient‖ ^ (3 : ℕ) - P.radius * P.gradientCurvature * (1 + u)) /
              (2 * ‖P.gradient‖ ^ (2 : ℕ)) := by
        rw [P.predictedReduction_smul_gradientBoundaryStep_eq_of_ne_zero h_grad (1 : ℝ),
          P.predictedReduction_smul_gradientBoundaryStep_eq_of_ne_zero h_grad u]
        field_simp [pow_two, hnorm_pos.ne']
        ring
      have hfactor_nonneg :
          0 ≤ 2 * ‖P.gradient‖ ^ (3 : ℕ) - P.radius * P.gradientCurvature * (1 + τ) := by
        have hcurv_term_nonpos :
            P.radius * P.gradientCurvature * (1 + τ) ≤ 0 := by
          have hradius_curv_nonpos : P.radius * P.gradientCurvature ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos P.radius_pos.le h_curv
          exact mul_nonpos_of_nonpos_of_nonneg hradius_curv_nonpos (by nlinarith [hτ])
        have hnorm_cube_pos : 0 < ‖P.gradient‖ ^ (3 : ℕ) := pow_pos hnorm_pos _
        nlinarith
      have hden_nonneg : 0 ≤ 2 * ‖P.gradient‖ ^ (2 : ℕ) := by
        have hnorm_sq_pos : 0 < ‖P.gradient‖ ^ (2 : ℕ) := pow_pos hnorm_pos _
        nlinarith
      have hdiff_nonneg :
          0 ≤ P.predictedReduction ((1 : ℝ) • P.gradientBoundaryStep) -
            P.predictedReduction (τ • P.gradientBoundaryStep) := by
        rw [hboundary_formula τ]
        exact div_nonneg
          (mul_nonneg (mul_nonneg P.radius_pos.le (sub_nonneg.mpr hτ_le_one)) hfactor_nonneg)
          hden_nonneg
      rw [hτk_eq]
      linarith
    · have h_curv_pos : 0 < P.gradientCurvature := lt_of_not_ge h_curv
      let ρ : ℝ := (‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature)
      have hρ_pos : 0 < ρ := by
        unfold ρ
        exact div_pos (pow_pos hnorm_pos _) (mul_pos P.radius_pos h_curv_pos)
      by_cases hρ_le_one : ρ ≤ 1
      · have hτk_eq : P.cauchyPointScale = ρ := by
          rw [P.cauchyPointScale_eq_min_of_pos_curvature h_curv_pos, min_eq_left hρ_le_one]
        have hcoeff_pos : 0 < (P.radius * ‖P.gradient‖) / (2 * ρ) := by
          have hnum_pos : 0 < P.radius * ‖P.gradient‖ := mul_pos P.radius_pos hnorm_pos
          have hden_pos : 0 < 2 * ρ := by nlinarith
          exact div_pos hnum_pos hden_pos
        have hsquare_formula (u : ℝ) :
            P.predictedReduction (ρ • P.gradientBoundaryStep) -
                P.predictedReduction (u • P.gradientBoundaryStep) =
              ((P.radius * ‖P.gradient‖) / (2 * ρ)) * (u - ρ) ^ (2 : ℕ) := by
          rw [P.predictedReduction_smul_gradientBoundaryStep_eq_of_ne_zero h_grad ρ,
            P.predictedReduction_smul_gradientBoundaryStep_eq_of_ne_zero h_grad u]
          unfold ρ
          field_simp [ρ, pow_two, hnorm_pos.ne', (ne_of_gt P.radius_pos), h_curv_pos.ne']
          ring_nf
        have hdiff_nonneg :
            0 ≤ P.predictedReduction (ρ • P.gradientBoundaryStep) -
              P.predictedReduction (τ • P.gradientBoundaryStep) := by
          rw [hsquare_formula τ]
          exact mul_nonneg hcoeff_pos.le (sq_nonneg _)
        rw [hτk_eq]
        linarith
      · have hρ_gt_one : 1 < ρ := lt_of_not_ge hρ_le_one
        have hτk_eq : P.cauchyPointScale = 1 := by
          rw [P.cauchyPointScale_eq_min_of_pos_curvature h_curv_pos,
            min_eq_right (le_of_lt hρ_gt_one)]
        have hboundary_formula (u : ℝ) :
            P.predictedReduction ((1 : ℝ) • P.gradientBoundaryStep) -
                P.predictedReduction (u • P.gradientBoundaryStep) =
              P.radius * (1 - u) *
                  (2 * ‖P.gradient‖ ^ (3 : ℕ) - P.radius * P.gradientCurvature * (1 + u)) /
                (2 * ‖P.gradient‖ ^ (2 : ℕ)) := by
          rw [P.predictedReduction_smul_gradientBoundaryStep_eq_of_ne_zero h_grad (1 : ℝ),
            P.predictedReduction_smul_gradientBoundaryStep_eq_of_ne_zero h_grad u]
          field_simp [pow_two, hnorm_pos.ne']
          ring
        have hρ_bound : P.radius * P.gradientCurvature < ‖P.gradient‖ ^ (3 : ℕ) := by
          have hden_pos : 0 < P.radius * P.gradientCurvature := mul_pos P.radius_pos h_curv_pos
          unfold ρ at hρ_gt_one
          rcases (one_lt_div_iff).mp hρ_gt_one with hpos | hneg
          · exact hpos.2
          · linarith
        have hfactor_nonneg :
            0 ≤ 2 * ‖P.gradient‖ ^ (3 : ℕ) - P.radius * P.gradientCurvature * (1 + τ) := by
          have hone_add_le : 1 + τ ≤ 2 := by nlinarith
          have hcurv_coeff_nonneg : 0 ≤ P.radius * P.gradientCurvature := by
            exact mul_nonneg P.radius_pos.le h_curv_pos.le
          have hcurv_scaled_le :
              P.radius * P.gradientCurvature * (1 + τ) ≤
                P.radius * P.gradientCurvature * 2 := by
            exact mul_le_mul_of_nonneg_left hone_add_le hcurv_coeff_nonneg
          have hscaled_lt :
              P.radius * P.gradientCurvature * (1 + τ) < 2 * ‖P.gradient‖ ^ (3 : ℕ) := by
            have hscaled_lt' : P.radius * P.gradientCurvature * 2 < 2 * ‖P.gradient‖ ^ (3 : ℕ) := by
              nlinarith [hρ_bound]
            exact lt_of_le_of_lt hcurv_scaled_le hscaled_lt'
          have hfactor_pos :
              0 < 2 * ‖P.gradient‖ ^ (3 : ℕ) - P.radius * P.gradientCurvature * (1 + τ) := by
            nlinarith [hscaled_lt]
          exact hfactor_pos.le
        have hden_nonneg : 0 ≤ 2 * ‖P.gradient‖ ^ (2 : ℕ) := by
          have hnorm_sq_pos : 0 < ‖P.gradient‖ ^ (2 : ℕ) := pow_pos hnorm_pos _
          nlinarith
        have hdiff_nonneg :
            0 ≤ P.predictedReduction ((1 : ℝ) • P.gradientBoundaryStep) -
              P.predictedReduction (τ • P.gradientBoundaryStep) := by
          rw [hboundary_formula τ]
          exact div_nonneg
            (mul_nonneg (mul_nonneg P.radius_pos.le (sub_nonneg.mpr hτ_le_one)) hfactor_nonneg)
            hden_nonneg
        rw [hτk_eq]
        linarith
  -- Convert the predicted-reduction comparison back to the quadratic-model comparison.
  rw [TrustRegionSubproblem.predictedReduction_eq,
    TrustRegionSubproblem.predictedReduction_eq] at hpred
  linarith

#check @_root_.TrustRegionSubproblem.cauchyPoint_isCauchyPointOnGradientRay

#check @_root_.TrustRegionSubproblem.cauchyPoint_eq

recall _root_.TrustRegionSubproblem.cauchyPoint_eq_of_ne_zero (P : TrustRegionSubproblem n) (h_grad : P.gradient ≠ 0) :
    P.cauchyPoint =
      -((P.cauchyPointScale * P.radius / ‖P.gradient‖) : ℝ) • P.gradient
