/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_7.Descent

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


private theorem model_identity (A : Jac) (B : Hess) (g d : Pt) (c y l v : Ct)
    (F F' σ : ℝ) :
    (F - inner ℝ l c + σ * ‖c‖ ^ 2) - (F' - inner ℝ v y + σ * ‖y‖ ^ 2) -
      powellYuanPredictedReduction g B A c l v σ d ((P̄[A]).toEuclideanLin d) =
    -(F' - F - inner ℝ g d) +
      inner ℝ v (y - cdtConstraintResidual c A d) +
      1 / 2 * inner ℝ (v - l) (A.transpose.toEuclideanLin d) +
      1 / 2 * inner ℝ d (B.toEuclideanLin ((P̄[A]).toEuclideanLin d)) -
      σ * (‖y‖ ^ 2 - ‖cdtConstraintResidual c A d‖ ^ 2) := by
  have hadj : A.transpose.toEuclideanLin = A.toEuclideanLin.adjoint := by
    simpa using Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  have h : inner ℝ (A.toEuclideanLin l) d = inner ℝ l (A.transpose.toEuclideanLin d) := by
    rw [hadj, LinearMap.adjoint_inner_right]
  simp only [powellYuanPredictedReduction, cdtConstraintResidual, inner_sub_left,
    inner_add_right, inner_sub_right, real_inner_smul_right, h]
  ring

/-- One-sided quadratic model error. This controls the acceptance ratio from
below without assuming any agreement between the two reductions. -/
theorem model_error (A : Jac) (B : Hess) (g d : Pt) (c y l v : Ct)
    {F F' L M G σ : ℝ} (hL : 0 < L) (hM : 0 < M) (hG : 0 < G) (hσ : 0 < σ)
    (hd : ‖d‖ ≤ 1) (hb : ‖B‖ ≤ M)
    (hf : |F' - F - inner ℝ g d| ≤ L * ‖d‖ ^ 2)
    (hv : ‖v‖ ≤ L * G) (hvl : ‖v - l‖ ≤ L * ‖d‖)
    (hy : ‖y‖ ≤ G) (hc : ‖cdtConstraintResidual c A d‖ ≤ G)
    (hyc : ‖y - c‖ ≤ L * ‖d‖) (he : ‖y - cdtConstraintResidual c A d‖ ≤ L * ‖d‖ ^ 2) :
    -((L + L ^ 2 * G + L ^ 2 + M + 2 * σ * G * L) * ‖d‖ ^ 2) ≤
      (F - inner ℝ l c + σ * ‖c‖ ^ 2) - (F' - inner ℝ v y + σ * ‖y‖ ^ 2) -
        powellYuanPredictedReduction g B A c l v σ d ((P̄[A]).toEuclideanLin d) := by
  rw [model_identity]
  have ha : ‖A.transpose.toEuclideanLin d‖ ≤ 2 * L * ‖d‖ := by
    have hx : A.transpose.toEuclideanLin d =
        (y - c) - (y - cdtConstraintResidual c A d) := by
      rw [cdtConstraintResidual]
      abel
    rw [hx]
    refine (norm_sub_le _ _).trans ?_
    have hsq := mul_le_mul_of_nonneg_right hd (norm_nonneg d)
    linarith only [hyc, he, mul_le_mul_of_nonneg_left hsq hL.le]
  have h1 := (abs_le.mp ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hv he (norm_nonneg _) (mul_nonneg hL.le hG.le)))).1
  have h2 := (abs_le.mp ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hvl ha (norm_nonneg _) (by positivity)))).1
  have h3 := (abs_le.mp ((inner_model_bound B d ((P̄[A]).toEuclideanLin d)).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul hb (tangent_le A d) (norm_nonneg _) hM.le) (norm_nonneg _)))).1
  have h4 : ‖y‖ ^ 2 - ‖cdtConstraintResidual c A d‖ ^ 2 ≤ L * ‖d‖ ^ 2 * (2 * G) := by
    rw [sq_sub_sq]
    rw [mul_comm]
    apply mul_le_mul ((norm_sub_norm_le _ _).trans he) _ (by positivity) (by positivity)
    linarith only [hy, hc]
  linarith only [h1, h2, h3, (abs_le.mp hf).2,
    mul_le_mul_of_nonneg_left h4 hσ.le, mul_nonneg hM.le (sq_nonneg ‖d‖)]

namespace ActualAlgorithmRun

variable {r : @ActualAlgorithmRun m n} {h : r.satisfiesAssumption1362} {s : r.Source h}


theorem Regular.agreement (d : Regular s) {σ : ℝ} (hσ : 0 < σ) :
    ∃ K : ℝ, 0 < K ∧ ∀ k, 1 ≤ k → ¬ r.terminatedAt k → r.sigma k = σ →
      r.radius k ≤ 1 →
      -(K * r.radius k ^ 2) ≤ r.actualReduction k - r.predictedReduction k := by
  obtain ⟨G, hG, hbound⟩ := s.bounds
  obtain ⟨M, hM, hB⟩ := hessianApproximationNormBound_of_assumption1362
    r.toPowellYuanTrustRegionMethod h
  let K := d.L + d.L ^ 2 * G + d.L ^ 2 + M + 2 * σ * G * d.L
  have hL := d.pos
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, ?_⟩
  intro k hk hn heq hr
  have hx := h.iterate_mem_omega k hk
  have hy := h.trialPoint_mem_omega k hk
  have hd := (r.direction_subproblem_at hk hn).1
  have hc := (d.stage_decrease hk hn).1
  rw [r.constraintResidual_eq_at hk, r.constraintJacobian_eq_at hk] at hc
  have hv := d.multiplier_step hk hn
  rw [s.trial k hk hn, r.multiplier_spec hk] at hv
  rw [s.actual k hk hn, r.predictedReduction_spec k hk hn, r.projectedDirection_eq_tangent k hk,
    r.multiplier_spec hk, s.trial k hk hn, r.constraintResidual_eq_at hk,
    r.constraintJacobian_eq_at hk, r.gradient_eq_at hk, heq]
  refine (neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2)
    hK.le)).trans ?_
  exact model_error _ _ _ _ _ _ _ _ hL hM hG hσ (hd.trans hr) (hB k hk)
    (d.objective_taylor _ hx _ hy) (d.multiplier_bound hy (hbound _ hy).1) hv
    (hbound _ hy).2.1 (hc.trans (hbound _ hx).2.1)
    (by simpa using d.residuals _ hx _ hy) (d.constraint_taylor _ hx _ hy)

/-- For small radii compare the linear predicted decrease with the quadratic
model error. No bound on the ratio itself is assumed. -/
theorem Regular.good_steps (d : Regular s) (hn : ¬ r.finitelyTerminates)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (he : ∀ᶠ k in atTop, r.sigma k = σ) (ht : Tendsto r.radius atTop (nhds 0)) :
    ∀ᶠ k in atTop, α * r.radius k ≤ r.predictedReduction k → r.tau2 ≤ r.ratio k := by
  obtain ⟨K, hK, hest⟩ := d.agreement hσ
  have htail : Tendsto (fun k => K * r.radius k) atTop (nhds 0) := by
    simpa using ht.const_mul K
  have hτ := sub_pos.mpr r.tau2_lt_one
  filter_upwards [eventually_ge_atTop 1, he, ht.eventually_lt_const zero_lt_one,
    htail.eventually_lt_const (mul_pos hτ hα)] with k hk heq hsmall hδ
  intro hp
  have hd := r.radius_pos k hk
  have hact := hest k hk (r.active hn hk) heq hsmall.le
  rw [r.ratio_eq_at hk (r.active hn hk), powellYuanReductionRatio]
  apply (le_div_iff₀ ((mul_pos hα hd).trans_le hp)).mpr
  linarith only [hact, mul_le_mul_of_nonneg_right hδ.le hd.le,
    mul_le_mul_of_nonneg_left hp hτ.le]

end ActualAlgorithmRun

end PowellYuanTrustRegionMethod

end
