/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.Algorithms.TrustRegion.TangentTrial
import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_4
import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_7.ActualAlgorithm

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


theorem normal_same_residual (A : Jac) (c : Ct) (d : Pt) :
    cdtConstraintResidual c A (powellYuanHatDirection (P̄[A]) d) =
      cdtConstraintResidual c A d := by
  simp only [cdtConstraintResidual, powellYuanHatDirection, map_sub,
    transpose_zero_of_perp A (tangent_mem_perp A d), sub_zero]

private theorem cdt_trial_feasible (A : Jac) (c : Ct) (N z u : Pt) (ξ : ℝ)
    (hN : ‖cdtConstraintResidual c A N‖ ≤ ξ) (hz : ‖cdtConstraintResidual c A z‖ ≤ ξ)
    (hu : A.transpose.toEuclideanLin u = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (r : ℝ) :
    ‖cdtConstraintResidual c A (((1 - t) • N + r • u) + t • z)‖ ≤ ξ := by
  have he :
      cdtConstraintResidual c A (((1 - t) • N + r • u) + t • z) =
        (1 - t) • cdtConstraintResidual c A N + t • cdtConstraintResidual c A z := by
    simp only [cdtConstraintResidual, map_add, map_smul, hu, smul_zero, add_zero]
    module
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht'), abs_of_nonneg ht]
  linarith only [mul_le_mul_of_nonneg_left hN (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hz ht]

theorem inner_model_bound (B : Hess) (x y : Pt) :
    |inner ℝ x (B.toEuclideanLin y)| ≤ ‖x‖ * (‖B‖ * ‖y‖) := by
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simpa [Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec (A := B) y

theorem model_upper (B : Hess) {M : ℝ} (hB : ‖B‖ ≤ M) (w : Pt) :
    inner ℝ w (B.toEuclideanLin w) ≤ M * ‖w‖ ^ 2 := by
  have h := (abs_le.mp (inner_model_bound B w w)).2
  linarith only [h, mul_le_mul_of_nonneg_right hB (sq_nonneg ‖w‖)]

/-- A form of (13.6.61) for the quadratic subproblem. The competitor of
norm at most b₁ Δ encodes the lower endpoint in (13.3.25). -/
theorem cdt_tangential_gain {b G M D ε : ℝ}
    (hb : 0 ≤ b) (hb' : b < 1) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ (A : Jac) (B : Hess) (g d : Pt) (c : Ct) (Δ ξ : ℝ),
      Δ ≤ D → ‖g‖ ≤ G → ‖B‖ ≤ M → IsCdtSolution B g A c Δ ξ d →
      (∃ z : Pt, ‖z‖ ≤ b * Δ ∧ ‖cdtConstraintResidual c A z‖ ≤ ξ) →
      ε ≤ ‖(P̄[A]).toEuclideanLin g‖ →
      a * Δ ≤ inner ℝ g (powellYuanHatDirection (P̄[A]) d) -
        cdtObjective B g d + M * Δ * ‖powellYuanHatDirection (P̄[A]) d‖ := by
  obtain ⟨a, ha, H⟩ := TrustRegion.exists_tangential_decrease
    (E := Pt) hb hb' hG hM hD hε
  refine ⟨a, ha, ?_⟩
  rintro A B g d c Δ ξ hΔ hg hB hd ⟨z, hz, hzc⟩ hp
  obtain ⟨hdΔ, hdc, hmin⟩ := (isPowellYuanSubproblemSolution_iff ..).mp hd
  let p := (P̄[A]).toEuclideanLin g
  let N := powellYuanHatDirection (P̄[A]) d
  let u := -‖p‖⁻¹ • p
  have hp' : 0 < ‖p‖ := hε.trans_le hp
  have hu : ‖u‖ ≤ 1 := by
    simp [u, norm_smul, Real.norm_eq_abs, abs_of_pos hp', hp'.ne']
  have hperp : u ∈ A.toEuclideanLin.rangeᗮ :=
    Submodule.smul_mem _ _ (tangent_mem_perp A g)
  have hNu : inner ℝ N u = 0 :=
    (Submodule.mem_orthogonal _ _).mp hperp N (normal_mem_range A d)
  have hgu : inner ℝ g u ≤ -ε := by
    have hgp : inner ℝ g p = ‖p‖ ^ 2 := inner_tangent A g
    dsimp only [u]
    rw [real_inner_smul_right, hgp]
    calc
      _ = -‖p‖ := by field_simp
      _ ≤ -ε := neg_le_neg hp
  refine H Δ N z u g (fun w => inner ℝ w (B.toEuclideanLin w)) (cdtObjective B g d)
    hΔ ((normal_le A d).trans hdΔ) hz hu hNu hg hgu (model_upper B hB) ?_
  rintro t ht ht' r _ rfl hw
  exact hmin _ hw (cdt_trial_feasible A c N z u ξ
    (by rw [show N = powellYuanHatDirection (P̄[A]) d from rfl, normal_same_residual]; exact hdc)
    hzc (transpose_zero_of_perp A hperp) ht ht' r)


end PowellYuanTrustRegionMethod

end
