/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_7.Uniform
import ReasLib.Optimization.Algorithms.TrustRegion.RadiusLimit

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


def Source.values (s : r.Source h) (σ : ℝ) (k : ℕ) : ℝ :=
  r.merit s.objective σ (r.iterate k)

theorem Source.bounds (s : r.Source h) :
    ∃ G : ℝ, 0 < G ∧ ∀ x ∈ h.omega,
      ‖r.gradientAt x‖ ≤ G ∧ ‖r.constraintResidualAt x‖ ≤ G ∧ |s.objective x| ≤ G := by
  obtain ⟨A, hA⟩ := (compact h).exists_bound_of_continuousOn s.gradient_cont
  obtain ⟨B, hB⟩ := (compact h).exists_bound_of_continuousOn s.constraint_cont
  obtain ⟨C, hC⟩ := (compact h).exists_bound_of_continuousOn s.objective_cont
  refine ⟨max 1 (max A (max B C)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx
  rw [← Real.norm_eq_abs]
  exact ⟨(hA _ hx).trans (le_max_of_le_right (le_max_left _ _)),
    (hB _ hx).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
    (hC _ hx).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩

theorem Regular.multiplier_bound (d : Regular s) {G : ℝ} {x : Pt}
    (hx : x ∈ h.omega) (hg : ‖r.gradientAt x‖ ≤ G) : ‖r.multiplierAt x‖ ≤ d.L * G := by
  have hn : ‖r.multiplierAt x‖ ≤ ‖(r.constraintJacobianAt x)⁺‖ * ‖r.gradientAt x‖ := by
    simpa [multiplierAt, Matrix.toLpLin_apply] using
      Matrix.l2_opNorm_mulVec (A := (r.constraintJacobianAt x)⁺) (r.gradientAt x)
  exact hn.trans (mul_le_mul (d.inverse _ hx) hg (norm_nonneg _) d.pos.le)

theorem Regular.merit_bounded (d : Regular s) {σ : ℝ} (hσ : 0 < σ) :
    ∃ B : ℝ, ∀ᶠ k in atTop, B ≤ s.values σ k := by
  obtain ⟨G, hG, hbound⟩ := s.bounds
  refine ⟨-G - d.L * G * G, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hx := h.iterate_mem_omega k hk
  obtain ⟨hg, hc, hf⟩ := hbound _ hx
  have hin := (abs_le.mp ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (d.multiplier_bound hx hg) hc (norm_nonneg _) (mul_nonneg d.pos.le hG.le)))).2
  rw [Source.values, merit]
  linarith only [hin, (abs_le.mp hf).1,
    mul_nonneg hσ.le (sq_nonneg ‖r.constraintResidualAt (r.iterate k)‖)]

theorem Source.accepted (s : r.Source h) {σ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hn : ¬ r.terminatedAt k) (heq : r.sigma k = σ)
    (hs : r.tau0 < r.ratio k) :
    s.values σ k - s.values σ (k+1) = r.actualReduction k := by
  rw [s.actual k hk hn, heq, Source.values, Source.values,
    r.iterate_succ_eq_acceptedPoint hk hn, acceptedPointAt, powellYuanAcceptedPoint, if_pos hs]

theorem radius_grows (r : @ActualAlgorithmRun m n) {k : ℕ}
    (hk : 1 ≤ k) (hn : ¬ r.terminatedAt k) (hs : r.tau2 ≤ r.ratio k) :
    r.radius k ≤ r.radius (k+1) := by
  rw [r.radius_succ_eq_nextRadius hk hn, nextRadiusAt, powellYuanRadiusUpdate]
  split
  · exact le_max_right _ _
  · exact le_rfl

/-- Rejection leaves the merit unchanged even when the trial reduction is negative. -/
theorem Source.merit_step (s : r.Source h) {σ α : ℝ} (hα : 0 < α) {k : ℕ}
    (hk : 1 ≤ k) (hn : ¬ r.terminatedAt k) (heq : r.sigma k = σ)
    (hp : α * r.radius k ≤ r.predictedReduction k) :
    s.values σ (k+1) ≤ s.values σ k ∧
    (r.tau2 ≤ r.ratio k →
      r.tau2 * α * r.radius k ≤ s.values σ k - s.values σ (k+1)) := by
  have hpos := (mul_pos hα (r.radius_pos k hk)).trans_le hp
  have hratio : r.ratio k = r.actualReduction k / r.predictedReduction k := r.ratio_eq_at hk hn
  constructor
  · by_cases ha : r.tau0 < r.ratio k
    · apply sub_nonneg.mp
      rw [s.accepted hk hn heq ha]
      have hq := r.tau0_nonneg.trans ha.le
      rw [hratio] at hq
      simpa using (le_div_iff₀ hpos).mp hq
    · rw [Source.values, Source.values, r.iterate_succ_eq_acceptedPoint hk hn,
        acceptedPointAt, powellYuanAcceptedPoint, if_neg ha]
  · intro hs
    rw [s.accepted hk hn heq (s.thresholds.1.trans_le hs), mul_assoc]
    rw [hratio] at hs
    exact (mul_le_mul_of_nonneg_left hp r.tau2_pos.le).trans ((le_div_iff₀ hpos).mp hs)

theorem Source.radius_step (s : r.Source h) {σ α : ℝ} (hα : 0 < α) {k : ℕ}
    (hk : 1 ≤ k) (hn : ¬ r.terminatedAt k) (heq : r.sigma k = σ)
    (hp : α * r.radius k ≤ r.predictedReduction k) :
    r.radius (k+1) ≤ r.tau1 / (r.tau2 * α) * (s.values σ k - s.values σ (k+1)) ∨
    r.radius (k+1) ≤ (1 / r.tau1) * r.radius k := by
  have ht := zero_lt_one.trans r.tau1_gt_one
  rw [r.radius_succ_eq_nextRadius hk hn, nextRadiusAt, powellYuanRadiusUpdate]
  by_cases hs : r.tau2 ≤ r.ratio k
  · left
    have hlo := (s.merit_step hα hk hn heq hp).2 hs
    have hb : r.tau1 * r.radius k ≤
        r.tau1 / (r.tau2 * α) * (s.values σ k - s.values σ (k+1)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos r.tau2_pos hα)]
      linarith only [mul_le_mul_of_nonneg_left hlo ht.le]
    have hb' := (le_mul_of_one_le_left (r.radius_pos k hk).le r.tau1_gt_one.le).trans hb
    split
    · exact max_le ((mul_le_mul_of_nonneg_left (r.direction_subproblem_at hk hn).1
        ht.le).trans hb) hb'
    · exact hb'
  · right
    rw [if_neg (not_lt.mpr ((le_of_not_ge hs).trans s.thresholds.2)), if_neg hs]
    exact (min_le_left _ _).trans (by rw [one_div, div_eq_inv_mul])

theorem Regular.radius_and_merit (d : Regular s) (hn : ¬ r.finitelyTerminates)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (he : ∀ᶠ k in atTop, r.sigma k = σ ∧ α * r.radius k ≤ r.predictedReduction k) :
    Tendsto r.radius atTop (nhds 0) ∧ ∃ L : ℝ, Tendsto (s.values σ) atTop (nhds L) := by
  obtain ⟨B, hb⟩ := d.merit_bounded hσ
  obtain ⟨L, ht⟩ := TrustRegion.merit_converges hb (by
    filter_upwards [he, eventually_ge_atTop 1] with k he' hk
    exact (s.merit_step hα hk (r.active hn hk) he'.1 he'.2).1)
  refine ⟨?_, L, ht⟩
  have ht1 := zero_lt_one.trans r.tau1_gt_one
  apply TrustRegion.radius_tendsto_zero_of_merit
    (C := r.tau1 / (r.tau2 * α)) (q := 1 / r.tau1)
    (by positivity) ((div_lt_one ht1).mpr r.tau1_gt_one) ht
  · exact (eventually_ge_atTop 1).mono fun k hk => (r.radius_pos k hk).le
  filter_upwards [he, eventually_ge_atTop 1] with k he' hk
  exact s.radius_step hα hk (r.active hn hk) he'.1 he'.2

end ActualAlgorithmRun

end PowellYuanTrustRegionMethod

end
