/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Support
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_16
import ReasLib.Optimization.QuasiNewton.BroydenConvergence
import ReasLib.Optimization.Broyden.ScaledTrace

/-!
# Scaled potential for the actual restricted Broyden update
-/

open Filter Topology RestrictedBroydenAmbient Matrix QuasiNewton.Broyden
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace RestrictedBroydenAnalysis

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "M" => Matrix (Fin n) (Fin n) ℝ

open SunYuanBFGS

def potential (T B : M) : ℝ :=
  (T * B * Tᵀ).trace - Real.log (T * B * Tᵀ).det

theorem potential_nonneg {T B : M} (hT : IsUnit T) (hB : B.PosDef) :
    0 ≤ potential T B :=
  posDefTraceSubLogDetNonnegLocal _ (hB.congruence_real hT)

theorem dot_inner (s y : V) : dotProduct s y = inner ℝ s y := by
  rw [dotProduct_eq_inner_assumptions, real_inner_comm]

theorem dot_action (s : V) (B : M) : dotProduct s (B.mulVec s) = ⟪s,B.toEuclideanLin s⟫ :=
  dot_inner s (B.toEuclideanLin s)

/-- Direction of the correction in the coordinates selected by T. -/
theorem correction_sq (T B : M) (s y : V)
    (hp : 0 < ⟪s,B.toEuclideanLin s⟫) :
    ‖T.toEuclideanLin (restrictedBroydenHessianDirection B s y)‖ ^ 2 =
      ‖T.toEuclideanLin (B.toEuclideanLin s) -
        (⟪s,B.toEuclideanLin s⟫ / ⟪s,y⟫) • T.toEuclideanLin y‖ ^ 2 /
          ⟪s,B.toEuclideanLin s⟫ := by
  let p := ⟪s,B.toEuclideanLin s⟫
  let d := ⟪s,y⟫
  have hp' : 0 < p := hp
  let P := T.toEuclideanLin (B.toEuclideanLin s)
  let Y := T.toEuclideanLin y
  have he : d⁻¹ • Y - p⁻¹ • P = -(p⁻¹ • (P - (p / d) • Y)) := by
    rw [smul_sub, smul_smul, ← mul_div_assoc, inv_mul_cancel₀ hp'.ne',
      one_div, neg_sub]
  rw [restrictedBroydenHessianDirection, dot_action, dot_inner, map_smul,
    map_sub, map_smul, map_smul]
  change ‖Real.sqrt p • (d⁻¹ • Y - p⁻¹ • P)‖ ^ 2 = ‖P - (p / d) • Y‖ ^ 2 / p
  rw [he, norm_smul, norm_neg, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (inv_pos.mpr hp'),
    mul_pow, Real.sq_sqrt hp'.le]
  field_simp

theorem det_lower {B : M} (hB : B.PosDef) (s y : V)
    (hd : 0 < ⟪s,y⟫) {θ : ℝ} (hθ : 0 ≤ θ) :
    B.det * (⟪s,y⟫ / ⟪s,B.toEuclideanLin s⟫) ≤
      (restrictedBroydenHessianUpdate B s y θ).det := by
  have hsy : 0 < dotProduct s y := (dot_inner s y).symm ▸ hd
  have hb := bfgsHessianUpdate_posDef_of_posDef_of_curvature B hB s y hsy
  have hsymm : B.IsSymm := by simpa using hB.isHermitian
  have hu : restrictedBroydenHessianUpdate B s y θ = bfgsHessianUpdate B s y +
      θ • Matrix.vecMulVec (restrictedBroydenHessianDirection B s y)
        (restrictedBroydenHessianDirection B s y) := by
    unfold restrictedBroydenHessianUpdate bfgsHessianUpdate
    rw [dotProduct_comm y.ofLp s.ofLp, symmetricSandwich_eq_rankOneOfMulVec_local B hsymm s]
    rfl
  rw [hu, ← dot_inner, ← dot_inner s (B.toEuclideanLin s),
    ← bfgsHessianUpdate_det_eq_secantCurvatureRatio B hB s y hsy]
  exact hb.det_le_det_add_smul_vecMulVec _ hθ

theorem log_det_lower {T B C : M} (hT : IsUnit T) (hB : B.PosDef)
    {r : ℝ} (hr : 0 < r) (hdet : B.det * r⁻¹ ≤ C.det) :
    Real.log (T * B * Tᵀ).det - Real.log r ≤ Real.log (T * C * Tᵀ).det := by
  have hd : 0 < (T * B * Tᵀ).det := (hB.congruence_real hT).det_pos
  rw [← Real.log_div hd.ne' hr.ne']
  apply Real.log_le_log (div_pos hd hr)
  simp only [Matrix.det_mul, Matrix.det_transpose, div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left hdet (sq_nonneg T.det)]

theorem change_bound {T B : M} (hT : IsUnit T) (hB : B.PosDef)
    (s y : V) (hd : 0 < ⟪s,y⟫) (hp : 0 < ⟪s,B.toEuclideanLin s⟫)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    let P := T.toEuclideanLin (B.toEuclideanLin s)
    let Y := T.toEuclideanLin y
    let p := ⟪s,B.toEuclideanLin s⟫
    let d := ⟪s,y⟫
    potential T (restrictedBroydenHessianUpdate B s y θ) - potential T B ≤
      ‖Y‖ ^ 2 / d - ‖P‖ ^ 2 / p + θ * (‖P - (p / d) • Y‖ ^ 2 / p) + Real.log (p / d) := by
  dsimp only
  have ht := log_det_lower hT hB (div_pos hp hd) (by
    rw [inv_div]; exact det_lower hB s y hd hθ : _ ≤ (restrictedBroydenHessianUpdate B s y θ).det)
  have he : (T * restrictedBroydenHessianUpdate B s y θ * Tᵀ).trace =
      (T * B * Tᵀ).trace + ⟪s,y⟫⁻¹ * ‖T.toEuclideanLin y‖ ^ 2 -
        ⟪s,B.toEuclideanLin s⟫⁻¹ * ‖T.toEuclideanLin (B.toEuclideanLin s)‖ ^ 2 +
        θ * ‖T.toEuclideanLin (restrictedBroydenHessianDirection B s y)‖ ^ 2 := by
    unfold restrictedBroydenHessianUpdate
    rw [dot_inner, dot_action]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.trace_add, Matrix.trace_sub]
    rw [Matrix.trace_congruence_smul_vecMulVec, Matrix.trace_congruence_smul_vecMulVec,
      Matrix.trace_congruence_smul_vecMulVec]
    rfl
  rw [correction_sq T B s y hp] at he
  unfold potential
  rw [he]
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

end RestrictedBroydenAnalysis

end
