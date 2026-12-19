/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_7.Model
import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_7.Correction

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


/-- Uniform version of (13.6.51), allowing a zero-dimensional constraint space. -/
theorem denominator_lower (A : Jac) (c : Ct) (d : Pt) {Δ ξ b U : ℝ}
    (hr : Matrix.rank A = m) (hU : 0 < U) (hu : ‖A⁺‖ ≤ U)
    (hb : 0 ≤ b) (hΔ : 0 ≤ Δ)
    (hsec : powellYuanSection13325 c A Δ ξ b)
    (hd : ‖cdtConstraintResidual c A d‖ ≤ ξ) :
    ‖cdtConstraintResidual c A d‖ ≤ ‖c‖ ∧
      ‖c‖ * min ‖c‖ (b / U * Δ) ≤ powellYuanSigmaUpdateDenominator c A d := by
  have hdecr : min ‖c‖ (b / U * Δ) ≤ ‖c‖ - ‖cdtConstraintResidual c A d‖ := by
    rcases eq_or_lt_of_le (norm_nonneg A⁺) with he|hne
    · have hzero : A⁺ = 0 := norm_eq_zero.mp he.symm
      have h0 : ξ = 0 := hsec.1 (by simpa [hzero] using mul_nonneg hb hΔ)
      rw [h0] at hd
      exact (min_le_left _ _).trans (by linarith only [hd])
    · refine le_trans (min_le_min le_rfl ?_)
        (powellYuanConstraintResidualDecreaseLowerBound c A d Δ ξ b hb hΔ hr hsec hd)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (mul_nonneg hb hΔ) hne hu
  have hle : ‖cdtConstraintResidual c A d‖ ≤ ‖c‖ :=
    sub_nonneg.mp (le_trans (by positivity) hdecr)
  refine ⟨hle, ?_⟩
  rw [powellYuanSigmaUpdateDenominator]
  linarith only [mul_le_mul_of_nonneg_left hdecr (norm_nonneg c),
    mul_le_mul_of_nonneg_left hle (norm_nonneg (cdtConstraintResidual c A d))]

namespace ActualAlgorithmRun

def base (r : Run) (k : ℕ) : ℝ :=
  tangentModel (r.constraintJacobian k) (r.hessianApproximation k)
    (r.gradient k) (r.direction k) (r.constraintResidual k)
    (r.trialMultiplier k - r.multiplier k)

def slope (r : Run) (k : ℕ) : ℝ :=
  powellYuanSigmaUpdateDenominator (r.constraintResidual k)
    (r.constraintJacobian k) (r.direction k)

theorem prediction (r : Run) {k : ℕ} (hk : 1 ≤ k) (hn : ¬ r.terminatedAt k) :
    r.predictedReduction k = r.base k + r.sigma k * r.slope k := by
  rw [r.predictedReduction_spec k hk hn, r.projectedDirection_eq_tangent k hk]
  exact tangentModel_add_penalty _ _ _ _ _ _ _ (r.multiplier_eq_leastSquares k hk) _

theorem step3 (r : Run) {k : ℕ} (hk : 1 ≤ k) (hn : ¬ r.terminatedAt k) :
    Step3 (r.base k) (r.slope k) (r.sigmaCandidate k) (r.sigma k) := by
  have hp : r.predictedReductionCandidate k = r.base k + r.sigmaCandidate k * r.slope k := by
    rw [r.predictedReductionCandidate_spec k hk hn, r.projectedDirection_eq_tangent k hk]
    exact tangentModel_add_penalty _ _ _ _ _ _ _ (r.multiplier_eq_leastSquares k hk) _
  constructor
  · intro h
    apply r.sigma_eq_candidate_of_step3 k hk hn
    rw [powellYuanStep3AcceptanceCondition, hp]
    exact h
  · intro h
    have hfail : ¬ r.step3AcceptsAt k := by
      rw [step3AcceptsAt, powellYuanStep3AcceptanceCondition, hp]
      exact h
    refine ⟨r.sigmaUpdateDenominator_ne_zero_at hk hn hfail, ?_⟩
    rw [r.sigma_eq_update_of_not_step3 k hk hn hfail, hp]
    rfl

theorem active (r : Run) (h : ¬ r.finitelyTerminates) {k : ℕ} (hk : 1 ≤ k) :
    ¬ r.terminatedAt k := fun ht => h ⟨k, hk, ht⟩

theorem candidate_le (r : Run) (h : ¬ r.finitelyTerminates)
    (hσ : 0 < r.sigmaCandidate 1) {k : ℕ} (hk : 1 ≤ k) :
    r.sigmaCandidate 1 ≤ r.sigmaCandidate k := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hn := r.active h hk
    rw [r.sigmaCandidate_succ_eq hk hn]
    exact ih.trans ((r.step3 hk hn).mono (hσ.le.trans ih))

end ActualAlgorithmRun

end PowellYuanTrustRegionMethod

end
