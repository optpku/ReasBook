/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_7.Error
import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_7.Smooth

/-!
# Sun–Yuan, Lemma 13.6.7

The proof works before the finite-termination argument. In particular, an
unsuccessful step is allowed a negative actual reduction. The decrease is
used only for the accepted steps. We work at the original positive tolerance
or, more generally, with a positive lower bound on the residual on a tail.
-/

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

variable {r : @ActualAlgorithmRun m n} {h : r.satisfiesAssumption1362} {s : r.Source h}


theorem tolerance_le_of_active (r : Run) {k : ℕ} (hk : 1 ≤ k)
    (hn : ¬ r.terminatedAt k) : r.tolerance ≤ r.projectedGradientResidualAt k := by
  rw [← r.stoppingResidual_eq_projectedGradientResidual k hk]
  exact le_of_not_ge hn

theorem residual_lower (r : Run) (hn : ¬ r.finitelyTerminates) :
    ∀ᶠ k in atTop, r.tolerance ≤ r.projectedGradientResidualAt k :=
  (eventually_ge_atTop 1).mono fun _ hk => r.tolerance_le_of_active hk (r.active hn hk)

/-- The stability assertion of 13.6.6 for the textbook multiplier and
tangential step. The proof allows arbitrary increases before stabilization. -/
theorem Regular.penalty_eventually_constant (d : Regular s) (htol : 0 < r.tolerance)
    (hn : ¬ r.finitelyTerminates) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ k in atTop, r.sigmaCandidate k = σ ∧ r.sigma k = σ := by
  obtain ⟨σ, _, hσ, _, he⟩ := d.stable_and_predicted hn htol (r.residual_lower hn)
  exact ⟨σ, hσ, he.mono fun _ hx => ⟨hx.1, hx.2.1⟩⟩

private theorem Regular.residual_payment (d : Regular s)
    {σ α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) (hn : ¬ r.terminatedAt k)
    (heq : r.sigma k = σ) (hp : α * r.radius k ≤ r.predictedReduction k)
    (hs : r.tau2 ≤ r.ratio k) :
    ‖r.constraintResidual k‖ - ‖r.constraintResidual (k+1)‖ ≤
      d.L / (r.tau2 * α) * (s.values σ k - s.values σ (k+1)) := by
  have htrial : r.iterate (k+1) = r.iterate k + r.direction k := by
    rw [r.iterate_succ_eq_acceptedPoint hk hn, acceptedPointAt, powellYuanAcceptedPoint,
      if_pos (s.thresholds.1.trans_le hs)]
  have hpay := (s.merit_step hα hk hn heq hp).2 hs
  have hdk := (r.direction_subproblem_at hk hn).1
  have hdiff : ‖r.constraintResidual (k+1) - r.constraintResidual k‖ ≤
      d.L * ‖r.direction k‖ := by
    rw [r.constraintResidual_eq_at hk, r.constraintResidual_eq_at (show 1 ≤ k+1 by omega),
      htrial]
    simpa using d.residuals _ (h.iterate_mem_omega k hk) _ (h.trialPoint_mem_omega k hk)
  refine (norm_sub_norm_le _ _).trans ?_
  rw [norm_sub_rev]
  refine hdiff.trans ((mul_le_mul_of_nonneg_left hdk d.pos.le).trans ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos r.tau2_pos hα)]
  linarith only [mul_le_mul_of_nonneg_left hpay d.pos.le]

/-- Equations (13.6.45) and (13.6.46). To prove the second limit it suffices
to estimate the ratio on stages where the constraint norm is large. -/
theorem Regular.limits (d : Regular s) (hn : ¬ r.finitelyTerminates)
    {ε : ℝ} (hε : 0 < ε) (hr : ∀ᶠ k in atTop, ε ≤ r.projectedGradientResidualAt k) :
    Tendsto r.radius atTop (nhds 0) ∧
      Tendsto (fun k => ‖r.constraintResidual k‖) atTop (nhds 0) := by
  obtain ⟨σ, α, hσ, hα, he⟩ := d.stable_and_predicted hn hε hr
  obtain ⟨ht, L, hlim⟩ := d.radius_and_merit hn hσ hα (he.mono fun _ hx => hx.2)
  refine ⟨ht, ?_⟩
  apply TrustRegion.residual_tendsto_zero (C := d.L / (r.tau2 * α))
    ((eventually_ge_atTop 1).mono fun k hk => r.radius_pos k hk) ht hlim
    (Eventually.of_forall fun k => norm_nonneg _)
  intro δ hδ
  obtain ⟨β, _, hβ, hu⟩ := d.uniform hn hδ
  have ha := d.good_steps hn hσ hβ (he.mono fun _ hx => hx.2.1) ht
  filter_upwards [eventually_ge_atTop 1, he, ha] with k hk he' ha'
  intro hc
  have hres : δ ≤ r.projectedGradientResidualAt k :=
    hc.trans (le_add_of_nonneg_right (norm_nonneg _))
  have hratio := ha' (hu k hk hres).1
  exact ⟨r.radius_grows hk (r.active hn hk) hratio,
    d.residual_payment hα hk (r.active hn hk) he'.2.1 he'.2.2 hratio⟩

end ActualAlgorithmRun

/-- Chapter 13, Lemma 13.6.7. At positive tolerance, nontermination keeps
the stopping residual uniformly positive, so both limits follow. -/
theorem tendsto_radius_and_constraintResidualNorm_zero (method : Run)
    (h1362 : method.satisfiesAssumption1362)
    {s : method.Source h1362} (d : ActualAlgorithmRun.Regular s)
    (htol : 0 < method.tolerance) (hNoTerminate : ¬ method.finitelyTerminates) :
    Tendsto (fun k : ℕ ↦ method.radius (k + 1)) atTop (nhds 0) ∧
      Tendsto (fun k : ℕ ↦ ‖method.constraintResidual (k + 1)‖) atTop (nhds 0) := by
  have ht := d.limits hNoTerminate htol (method.residual_lower hNoTerminate)
  exact ⟨(tendsto_add_atTop_iff_nat 1).mpr ht.1, (tendsto_add_atTop_iff_nat 1).mpr ht.2⟩

theorem tendsto_radius_zero_of_not_finitelyTerminates (method : Run)
    (h1362 : method.satisfiesAssumption1362)
    {s : method.Source h1362} (d : ActualAlgorithmRun.Regular s)
    (htol : 0 < method.tolerance) (hNoTerminate : ¬ method.finitelyTerminates) :
    Tendsto (fun k : ℕ ↦ method.radius (k + 1)) atTop (nhds 0) :=
  (tendsto_radius_and_constraintResidualNorm_zero method h1362 d htol hNoTerminate).1

theorem tendsto_constraintResidualNorm_zero_of_not_finitelyTerminates (method : Run)
    (h1362 : method.satisfiesAssumption1362)
    {s : method.Source h1362} (d : ActualAlgorithmRun.Regular s)
    (htol : 0 < method.tolerance) (hNoTerminate : ¬ method.finitelyTerminates) :
    Tendsto (fun k : ℕ ↦ ‖method.constraintResidual (k + 1)‖) atTop (nhds 0) :=
  (tendsto_radius_and_constraintResidualNorm_zero method h1362 d htol hNoTerminate).2

/-- Smooth-data form of Lemma 13.6.7. -/
theorem tendsto_radius_and_constraintResidualNorm_zero_of_C2 (method : Run)
    (h1362 : method.satisfiesAssumption1362)
    (s : method.Source h1362) (hs : s.C2)
    (htol : 0 < method.tolerance) (hNoTerminate : ¬ method.finitelyTerminates) :
    Tendsto (fun k : ℕ ↦ method.radius (k + 1)) atTop (nhds 0) ∧
      Tendsto (fun k : ℕ ↦ ‖method.constraintResidual (k + 1)‖) atTop (nhds 0) := by
  obtain ⟨d⟩ := s.regular hs.1 hs.2
  exact tendsto_radius_and_constraintResidualNorm_zero method h1362 d htol hNoTerminate

end PowellYuanTrustRegionMethod

end
