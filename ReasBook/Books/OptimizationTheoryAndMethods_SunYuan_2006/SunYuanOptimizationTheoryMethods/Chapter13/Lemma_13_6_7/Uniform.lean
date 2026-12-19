/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_7.Data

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


/-- The constants in (13.6.61) can be chosen on *all* active stages with
residual above ε. On the small-constraint branch compare to the mixed trial
from (13.3.25). Else use the squared decrease of the linearized constraints.
The same bounds furnish a threshold beyond which Step 3 leaves σ unchanged. -/
theorem Regular.uniform (d : Regular s) (hn : ¬ r.finitelyTerminates)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α K : ℝ, 0 < α ∧ ∀ k : ℕ, 1 ≤ k → ε ≤ r.projectedGradientResidualAt k →
      α * r.radius k ≤ r.predictedReduction k ∧
        (K ≤ r.sigmaCandidate k → r.sigma k = r.sigmaCandidate k) := by
  obtain ⟨D, hD, hΔ⟩ := radius_bound h hn
  obtain ⟨M, hM, hB⟩ := hessianApproximationNormBound_of_assumption1362
    r.toPowellYuanTrustRegionMethod h
  obtain ⟨G, hg⟩ := (compact h).exists_bound_of_continuousOn s.gradient_cont
  have hG := (norm_nonneg _).trans (hg _ (h.iterate_mem_omega 1 le_rfl))
  obtain ⟨a, ha, gain⟩ := cdt_tangential_gain (m := m) (n := n)
    (s.b₂_pos.le.trans s.b₂_le) s.b₁_lt hG hM.le hD.le (half_pos hε)
  have hL := d.pos
  have hC : 0 < 3 * M * d.L + d.L := by positivity
  obtain ⟨α, K, hα, threshold⟩ := Step3.thresholds hD hC ha
    (div_pos s.b₂_pos hL) (half_pos hε) s.initial_penalty
  refine ⟨α, K, hα, ?_⟩
  intro k hk hr
  have hn' := r.active hn hk
  have hstep := r.direction_isCdtSolution_at hk hn'
  have hdk := (r.direction_subproblem_at hk hn').1
  have hdecr := d.stage_decrease hk hn'
  have hGk : ‖r.gradient k‖ ≤ G := by
    rw [r.gradient_eq_at hk]
    exact hg _ (h.iterate_mem_omega k hk)
  rw [r.prediction hk hn']
  refine threshold (r.radius_pos k hk) (hΔ k hk) (norm_nonneg (r.constraintResidual k))
    (r.candidate_le hn s.initial_penalty hk) ?_ ?_ hdecr.2 (r.step3 hk hn')
  · have h0 := tangentModel_lower _ _ _ _ _ _ hdk (hB k hk) (d.inverse_at hk)
      hL.le (d.multiplier_step hk hn') hdecr.1
      (cdt_nonnegative_gain _ _ _ _ _ (hB k hk) hstep)
    simpa only [zero_mul, zero_sub, base] using h0
  · intro hsmall
    rw [projectedGradientResidualAt_eq, projectedGradientProjectorAt_eq] at hr
    have hest := gain _ _ _ _ _ _ _ (hΔ k hk) hGk (hB k hk) hstep
      (s.interior_step k hk hn') (by linarith only [hr, hsmall])
    exact tangentModel_lower _ _ _ _ _ _ hdk (hB k hk) (d.inverse_at hk)
      hL.le (d.multiplier_step hk hn') hdecr.1 hest

/-- Increases are at least doublings, and a sufficiently large penalty is
never increased. This forces exact stabilization, including the case of
arbitrarily long stretches with no updates. -/
private theorem stabilized {x : ℕ → ℝ} (h1 : 0 < x 1)
    (hm : ∀ k, 1 ≤ k → x k ≤ x (k + 1))
    (hdouble : ∀ k, 1 ≤ k → x (k + 1) = x k ∨ 2 * x k ≤ x (k + 1))
    {K : ℝ} (hK : ∀ᶠ k : ℕ in atTop, K ≤ x k → x (k + 1) = x k) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ k in atTop, x k = σ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hK
  have hm' : Monotone (fun i => x (i + 1)) :=
    monotone_nat_of_le_succ (fun i => hm (i+1) (by omega))
  have hb (k : ℕ) (hk : 1 ≤ k) : x 1 ≤ x k := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (hm k hk)
  suffices he : ∀ᶠ k in atTop, x (k + 1) = x k by
    obtain ⟨n, hn⟩ := eventually_atTop.mp he
    refine ⟨x (n + 1), h1.trans_le (hb _ (by omega)), eventually_atTop.mpr ⟨n + 1, ?_⟩⟩
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (hn k (by omega)).trans ih
  by_cases hcross : ∃ k, N ≤ k ∧ K ≤ x k
  · obtain ⟨k, hk, hKk⟩ := hcross
    refine eventually_atTop.mpr ⟨k, ?_⟩
    intro i hi
    apply hN i (hk.trans hi)
    induction i, hi using Nat.le_induction with
    | base => exact hKk
    | succ i hi ih => rwa [hN i (hk.trans hi) ih]
  have hbound : BddAbove (Set.range fun i => x (i + 1)) := by
    refine ⟨K, ?_⟩
    rintro _ ⟨i, rfl⟩
    apply (hm' (show i ≤ i + N by omega)).trans
    exact le_of_not_ge fun hi => hcross ⟨_, by omega, hi⟩
  have hx := tendsto_atTop_ciSup hm' hbound
  have hdiff : Tendsto (fun i => x (i+1+1) - x (i+1)) atTop (nhds 0) := by
    simpa using (hx.comp (tendsto_add_atTop_nat 1)).sub hx
  obtain ⟨i, hi⟩ := eventually_atTop.mp (hdiff.eventually_lt_const h1)
  refine eventually_atTop.mpr ⟨i + 1, ?_⟩
  rintro (_ | k) hk
  · omega
  rcases hdouble (k+1) (by omega) with he|he
  · exact he
  · linarith only [he, hb (k+1) (by omega), hi k (by omega)]

theorem Regular.stable_and_predicted (d : Regular s) (hn : ¬ r.finitelyTerminates)
    {ε : ℝ} (hε : 0 < ε) (hr : ∀ᶠ k in atTop, ε ≤ r.projectedGradientResidualAt k) :
    ∃ σ α : ℝ, 0 < σ ∧ 0 < α ∧
      ∀ᶠ k in atTop, r.sigmaCandidate k = σ ∧ r.sigma k = σ ∧
        α * r.radius k ≤ r.predictedReduction k := by
  obtain ⟨α, K, hα, hest⟩ := d.uniform hn hε
  have hK : ∀ᶠ k in atTop, K ≤ r.sigmaCandidate k →
      r.sigmaCandidate (k + 1) = r.sigmaCandidate k := by
    filter_upwards [eventually_ge_atTop 1, hr] with k hk hres
    rw [r.sigmaCandidate_succ_eq hk (r.active hn hk)]
    exact (hest k hk hres).2
  obtain ⟨σ, hσ, he⟩ := stabilized s.initial_penalty
    (by
      intro k hk
      rw [r.sigmaCandidate_succ_eq hk (r.active hn hk)]
      exact (r.step3 hk (r.active hn hk)).mono
        (s.initial_penalty.le.trans (r.candidate_le hn s.initial_penalty hk)))
    (by
      intro k hk
      rw [r.sigmaCandidate_succ_eq hk (r.active hn hk)]
      exact (r.step3 hk (r.active hn hk)).same_or_double)
    hK
  refine ⟨σ, α, hσ, hα, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hr, he, (tendsto_add_atTop_nat 1).eventually he]
    with k hk hres heq hsucc
  exact ⟨heq, (r.sigmaCandidate_succ_eq hk (r.active hn hk)).symm.trans hsucc,
    (hest k hk hres).1⟩

end ActualAlgorithmRun

end PowellYuanTrustRegionMethod

end
