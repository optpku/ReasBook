/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_7.Geometry
import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_6_8.ProjectionLimit

noncomputable section

open Filter
open scoped Matrix Matrix.Norms.L2Operator PowellYuan1364

namespace PowellYuanTrustRegionMethod

variable {m n : ℕ}

local notation "Pt" => EuclideanSpace ℝ (Fin n)
local notation "Ct" => EuclideanSpace ℝ (Fin m)
local notation "Jac" => Matrix (Fin n) (Fin m) ℝ
local notation "Hess" => Matrix (Fin n) (Fin n) ℝ
local notation "Run" => @ActualAlgorithmRun m n


/-- Unpenalized part of the model in (13.6.7). -/
def tangentModel (A : Jac) (B : Hess) (g d : Pt) (c v : Ct) : ℝ :=
  -inner ℝ ((P̄[A]).toEuclideanLin g) d -
    1 / 2 * inner ℝ d (B.toEuclideanLin ((P̄[A]).toEuclideanLin d)) +
    inner ℝ v (c + (1 / 2 : ℝ) • A.transpose.toEuclideanLin d)

theorem tangentModel_add_penalty (A : Jac) (B : Hess) (g d : Pt) (c lam trial : Ct)
    (hlam : lam = A⁺.toEuclideanLin g) (σ : ℝ) :
    powellYuanPredictedReduction g B A c lam trial σ d ((P̄[A]).toEuclideanLin d) =
      tangentModel A B g d c (trial - lam) + σ * powellYuanSigmaUpdateDenominator c A d := by
  have h : g - A.toEuclideanLin lam = (P̄[A]).toEuclideanLin g := by
    rw [hlam, ← sub_powellYuanProjector_apply]
    abel
  rw [powellYuanPredictedReduction_eq, h, tangentModel, powellYuanSigmaUpdateDenominator_eq]
  ring

private theorem inner_tangent_eq (A : Jac) (g d : Pt) :
    inner ℝ ((P̄[A]).toEuclideanLin g) d =
      inner ℝ g d - inner ℝ g (powellYuanHatDirection (P̄[A]) d) := by
  have h1 := (Submodule.mem_orthogonal _ _).mp (tangent_mem_perp A d)
    _ (normal_mem_range A g)
  have h2 := (Submodule.mem_orthogonal' _ _).mp (tangent_mem_perp A g)
    _ (normal_mem_range A d)
  simp only [powellYuanHatDirection, inner_sub_left, inner_sub_right] at h1 h2 ⊢
  linarith

theorem tangentModel_lower (A : Jac) (B : Hess) (g d : Pt) (c v : Ct)
    {Δ M U L a : ℝ} (hΔ : ‖d‖ ≤ Δ) (hM : ‖B‖ ≤ M) (hU : ‖A⁺‖ ≤ U)
    (hL : 0 ≤ L) (hv : ‖v‖ ≤ L * ‖d‖) (hc : ‖cdtConstraintResidual c A d‖ ≤ ‖c‖)
    (hgain : a * Δ ≤ inner ℝ g (powellYuanHatDirection (P̄[A]) d) -
      cdtObjective B g d + M * Δ * ‖powellYuanHatDirection (P̄[A]) d‖) :
    a * Δ - (3 * M * U + L) * Δ * ‖c‖ ≤ tangentModel A B g d c v := by
  let N := powellYuanHatDirection (P̄[A]) d
  have hd := (norm_nonneg _).trans hΔ
  have hM' := (norm_nonneg _).trans hM
  have hN : ‖N‖ ≤ 2 * U * ‖c‖ :=
    (normal_le_residual A c d hc).trans (by gcongr)
  have hq : -(Δ * (M * ‖N‖)) ≤ inner ℝ d (B.toEuclideanLin N) := by
    apply (abs_le.mp ((inner_model_bound B d N).trans ?_)).1
    gcongr
  have hv' : -(L * Δ * ‖c‖) ≤ inner ℝ v
      (c + (1 / 2 : ℝ) • A.transpose.toEuclideanLin d) := by
    apply (abs_le.mp ((abs_real_inner_le_norm _ _).trans ?_)).1
    exact mul_le_mul (hv.trans (mul_le_mul_of_nonneg_left hΔ hL))
      (midpoint_le c A d hc) (norm_nonneg _) (mul_nonneg hL hd)
  have hproj : (P̄[A]).toEuclideanLin d = d - N := by
    dsimp [N, powellYuanHatDirection]
    abel
  rw [tangentModel, inner_tangent_eq, hproj, map_sub, inner_sub_right]
  rw [cdtObjective] at hgain
  change a * Δ ≤ inner ℝ g N - _ + M * Δ * ‖N‖ at hgain
  linarith only [hgain, hq, hv', mul_le_mul_of_nonneg_left hN (mul_nonneg hM' hd)]

theorem cdt_nonnegative_gain (A : Jac) (B : Hess) (g d : Pt) (c : Ct) {Δ ξ M : ℝ}
    (hB : ‖B‖ ≤ M) (hd : IsCdtSolution B g A c Δ ξ d) :
    0 * Δ ≤ inner ℝ g (powellYuanHatDirection (P̄[A]) d) -
      cdtObjective B g d + M * Δ * ‖powellYuanHatDirection (P̄[A]) d‖ := by
  obtain ⟨hdΔ, hdc, hmin⟩ := (isPowellYuanSubproblemSolution_iff ..).mp hd
  have hN := (normal_le A d).trans hdΔ
  have hcmp := hmin _ hN (by rw [normal_same_residual]; exact hdc)
  let N := powellYuanHatDirection (P̄[A]) d
  have hn : ‖N‖ ≤ Δ := hN
  have hM := (norm_nonneg _).trans hB
  have h1 := model_upper B hB N
  have h2 := mul_le_mul_of_nonneg_left hn (mul_nonneg hM (norm_nonneg N))
  change cdtObjective B g d ≤ inner ℝ g N + 1 / 2 * inner ℝ N (B.toEuclideanLin N) at hcmp
  change 0 * Δ ≤ inner ℝ g N - _ + M * Δ * ‖N‖
  linarith only [hcmp, h1, h2, mul_nonneg hM (sq_nonneg ‖N‖)]

end PowellYuanTrustRegionMethod

end
