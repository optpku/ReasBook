/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_7.Stage
import SunYuanOptimizationTheoryMethods.Chapter13.Corollary_13_6_5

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


namespace ActualAlgorithmRun

def multiplierAt (r : Run) (x : Pt) : Ct :=
  (r.constraintJacobianAt x)⁺.toEuclideanLin (r.gradientAt x)

/-- Fletcher's merit function (13.6.4) with the penalty held fixed. -/
def merit (r : Run) (f : Pt → ℝ) (σ : ℝ) (x : Pt) : ℝ :=
  f x - inner ℝ (r.multiplierAt x) (r.constraintResidualAt x) +
    σ * ‖r.constraintResidualAt x‖ ^ 2

theorem multiplier_spec (r : Run) {k : ℕ} (hk : 1 ≤ k) :
    r.multiplier k = r.multiplierAt (r.iterate k) := by
  rw [r.multiplier_eq_leastSquares k hk, r.constraintJacobian_eq_at hk, r.gradient_eq_at hk]
  rfl

/-- Data used by (13.6.1)–(13.6.13) beyond the compactness and rank
conditions in Assumption 13.6.2. Both bounds for the linearized constraint
in (13.3.25) are needed. The actual reduction compares the trial point to
the current point also when the trial is rejected. -/
structure Source (r : Run) (h : r.satisfiesAssumption1362) where
  objective : Pt → ℝ
  objective_cont : ContinuousOn objective h.omega
  constraint_cont : ContinuousOn r.constraintResidualAt h.omega
  gradient_cont : ContinuousOn r.gradientAt h.omega
  jacobian_cont : ContinuousOn r.constraintJacobianAt h.omega
  has_gradient : ∀ x ∈ h.omega, HasGradientAt objective (r.gradientAt x) x
  has_jacobian : ∀ x ∈ h.omega, HasFDerivAt r.constraintResidualAt
    (r.constraintJacobianAt x).transpose.toEuclideanLin.toContinuousLinearMap x
  b₁ : ℝ
  b₂ : ℝ
  b₂_pos : 0 < b₂
  b₂_le : b₂ ≤ b₁
  b₁_lt : b₁ < 1
  interior_step : ∀ k, 1 ≤ k → ¬ r.terminatedAt k →
    ∃ z : Pt, ‖z‖ ≤ b₁ * r.radius k ∧
      ‖cdtConstraintResidual (r.constraintResidual k) (r.constraintJacobian k) z‖ ≤
        r.constraintBound k
  residual_step : ∀ k, 1 ≤ k → ¬ r.terminatedAt k →
    powellYuanSection13325 (r.constraintResidual k) (r.constraintJacobian k)
      (r.radius k) (r.constraintBound k) b₂
  initial_penalty : 0 < r.sigmaCandidate 1
  thresholds : r.tau0 < r.tau2 ∧ r.tau2 ≤ r.tau4
  trial : ∀ k, 1 ≤ k → ¬ r.terminatedAt k →
    r.trialMultiplier k = r.multiplierAt (r.iterate k + r.direction k)
  actual : ∀ k, 1 ≤ k → ¬ r.terminatedAt k →
    r.actualReduction k = r.merit objective (r.sigma k) (r.iterate k) -
      r.merit objective (r.sigma k) (r.iterate k + r.direction k)

/-- Quantitative smoothness on the compact set. These are estimates for the
input functions alone, independent of the progress of the algorithm. -/
structure Regular {r : Run} {h : r.satisfiesAssumption1362} (s : r.Source h) where
  L : ℝ
  pos : 0 < L
  inverse : ∀ x ∈ h.omega, ‖(r.constraintJacobianAt x)⁺‖ ≤ L
  multipliers : ∀ x ∈ h.omega, ∀ y ∈ h.omega,
    ‖r.multiplierAt y - r.multiplierAt x‖ ≤ L * ‖y - x‖
  residuals : ∀ x ∈ h.omega, ∀ y ∈ h.omega,
    ‖r.constraintResidualAt y - r.constraintResidualAt x‖ ≤ L * ‖y - x‖
  objective_taylor : ∀ x ∈ h.omega, ∀ d, x + d ∈ h.omega →
    |s.objective (x + d) - s.objective x - inner ℝ (r.gradientAt x) d| ≤ L * ‖d‖ ^ 2
  constraint_taylor : ∀ x ∈ h.omega, ∀ d, x + d ∈ h.omega →
    ‖r.constraintResidualAt (x + d) -
      cdtConstraintResidual (r.constraintResidualAt x) (r.constraintJacobianAt x) d‖ ≤
      L * ‖d‖ ^ 2

variable {r : @ActualAlgorithmRun m n} {h : r.satisfiesAssumption1362} {s : r.Source h}

theorem compact (h : r.satisfiesAssumption1362) : IsCompact h.omega :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨h.omega_closed, h.omega_bounded⟩

theorem Regular.inverse_at (d : Regular s) {k : ℕ} (hk : 1 ≤ k) :
    ‖(r.constraintJacobian k)⁺‖ ≤ d.L := by
  rw [r.constraintJacobian_eq_at hk]
  exact d.inverse _ (h.iterate_mem_omega k hk)

theorem Regular.multiplier_step (d : Regular s) {k : ℕ} (hk : 1 ≤ k)
    (hn : ¬ r.terminatedAt k) :
    ‖r.trialMultiplier k - r.multiplier k‖ ≤ d.L * ‖r.direction k‖ := by
  rw [s.trial k hk hn, r.multiplier_spec hk]
  simpa using d.multipliers _ (h.iterate_mem_omega k hk) _ (h.trialPoint_mem_omega k hk)

theorem Regular.stage_decrease (d : Regular s) {k : ℕ} (hk : 1 ≤ k)
    (hn : ¬ r.terminatedAt k) :
    ‖cdtConstraintResidual (r.constraintResidual k) (r.constraintJacobian k)
      (r.direction k)‖ ≤ ‖r.constraintResidual k‖ ∧
    ‖r.constraintResidual k‖ * min ‖r.constraintResidual k‖
      (s.b₂ / d.L * r.radius k) ≤ r.slope k := by
  have hr : Matrix.rank (r.constraintJacobian k) = m := by
    rw [r.constraintJacobian_eq_at hk]
    exact h.jacobian_fullColumnRank _ (h.iterate_mem_omega k hk)
  exact denominator_lower _ _ _ hr d.pos (d.inverse_at hk) s.b₂_pos.le
    (r.radius_pos k hk).le (s.residual_step k hk hn) (r.direction_subproblem_at hk hn).2.1

theorem radius_bound (h : r.satisfiesAssumption1362) (hn : ¬ r.finitelyTerminates) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, 1 ≤ k → r.radius k ≤ D := by
  obtain ⟨X, hX⟩ := (compact h).exists_bound_of_continuousOn (continuousOn_id)
  let D := max r.initialRadius (r.tau1 * (X + X))
  refine ⟨D, lt_of_lt_of_le r.initialRadius_pos (le_max_left _ _), ?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact r.radius_one.le.trans (le_max_left _ _)
  | succ k hk ih =>
    have hd : ‖r.direction k‖ ≤ X + X := by
      have h1 : ‖r.iterate k + r.direction k‖ ≤ X := hX _ (h.trialPoint_mem_omega k hk)
      have h2 : ‖r.iterate k‖ ≤ X := hX _ (h.iterate_mem_omega k hk)
      simpa using (norm_sub_le (r.iterate k + r.direction k) (r.iterate k)).trans
        (add_le_add h1 h2)
    rw [r.radius_succ_eq_nextRadius hk (r.active hn hk), nextRadiusAt, powellYuanRadiusUpdate]
    split
    · exact max_le ((mul_le_mul_of_nonneg_left hd (zero_le_one.trans r.tau1_gt_one.le)).trans
        (le_max_right _ _)) ih
    · split
      · exact ih
      · exact (min_le_left _ _).trans
          ((div_le_self (r.radius_pos _ hk).le r.tau1_gt_one.le).trans ih)

end ActualAlgorithmRun

end PowellYuanTrustRegionMethod

end
