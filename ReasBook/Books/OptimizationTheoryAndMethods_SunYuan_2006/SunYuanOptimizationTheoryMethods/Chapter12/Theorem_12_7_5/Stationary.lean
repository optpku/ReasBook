/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_7_2.Increase

/-!
# The zero-error case in Theorem 12.7.5

If the run never stops, the limit is a KKT point. At such a point the
quadratic subproblem has only the zero solution. Thus an infinite run
cannot visit its limit at any positive stage. If the run stops, the
source direction is eventually zero. This handles the totalized ratio
in (12.7.19) without a separate assumption on its denominator.
-/

noncomputable section

namespace AdaptivePowellYuan

open Filter

variable {n m : ℕ} {q : EqualityConstrainedProblem n m} {p : SmoothExactPenaltyMethod n m}
  {jump cutoff : ℝ} {z : Point n}

theorem Regular.not_kkt_at_live (h : Regular q p)
    (hf : ContDiff ℝ 1 q.objective) (hc : ∀ i, ContDiff ℝ 1 (q.constraint i))
    {k : ℕ} (hk : p.Live k) {y : Point m} :
    ¬ q.IsKKTPoint (p.iterate k) y := by
  intro hy
  obtain ⟨δ,hδ,hu⟩ := h.curvature
  have hg := hy.objective_gradient q (hf.differentiable one_ne_zero _)
    (fun i => (hc i).differentiable one_ne_zero _)
  have hd := (h.subproblem hk.1).eq_zero_of_stationary hy.feasible hg (by
    intro v hv hv0
    exact lt_of_lt_of_le (mul_pos hδ (pow_pos (norm_pos_iff.mpr hv0) 2))
      (Regular.curvature_at hu hk v hv))
  apply hk.2 k hk.1 le_rfl
  rw [PowellYuanMethod.terminatedAt,hd,norm_zero]
  exact p.tolerance_nonneg

theorem infinite_avoids_limit (h : Regular q p) (hr : p.PenaltyPolicy jump cutoff)
    (hf : ContDiff ℝ 1 q.objective) (hc : ∀ i, ContDiff ℝ 1 (q.constraint i))
    (hz : Tendsto p.sourceIterate atTop (nhds z)) (ha : InfiniteRun p) :
    ∀ k, 1 ≤ k → p.sourceIterate k ≠ z := by
  have hx : p.sourceIterate = p.iterate :=
    funext fun k => p.sourceIterate_eq_iterate_of_no_terminatedAt (ha.through k)
  rw [hx] at hz ⊢
  have hcl : GeneratedCluster p z := ⟨id,strictMono_id,fun _ j hj _ => ha j hj,
    (tendsto_add_atTop_iff_nat 1).mpr hz⟩
  obtain ⟨y,hy⟩ := cluster_isKKT h hr hf hc hcl
  intro k hk he
  apply h.not_kkt_at_live hf hc (k := k) (y := y) ⟨hk,fun j hj _ => ha j hj⟩
  rwa [he]

theorem zero_compatible (h : Regular q p) (hr : p.PenaltyPolicy jump cutoff)
    (hf : ContDiff ℝ 1 q.objective) (hc : ∀ i, ContDiff ℝ 1 (q.constraint i))
    (hz : Tendsto p.sourceIterate atTop (nhds z)) :
    ∀ᶠ k in atTop, p.sourceIterate k = z →
      p.sourceIterate k + p.sourceSearchDirection k = z := by
  by_cases ha : InfiniteRun p
  · filter_upwards [eventually_ge_atTop 1] with k hk he
    exact (infinite_avoids_limit h hr hf hc hz ha k hk he).elim
  obtain ⟨j,_,_,hfr⟩ := frozen ha
  filter_upwards [eventually_gt_atTop j] with k hk he
  rw [(hfr _ hk).2.1,add_zero,he]

/-- Theorem 12.7.5 under a penalty policy. The printed ratio assumption
needs no supplementary premise about zero denominators. -/
theorem full_and_superlinear (h : Regular q p) (hr : p.PenaltyPolicy jump cutoff)
    (hf : ContDiff ℝ 2 q.objective) (hc : ∀ i, ContDiff ℝ 2 (q.constraint i))
    (hz : Tendsto p.sourceIterate atTop (nhds z))
    (ht : HasSuperlinearlyConvergentStep p.sourceIterate p.sourceSearchDirection z) :
    (∀ᶠ i in atTop, p.sourceIterate (i+1) =
      p.sourceIterate i + p.sourceSearchDirection i) ∧
      HasQSuperlinearConvergenceTo p.sourceIterate z :=
  full_and_superlinear_of_zero h hr hf hc hz
    (zero_compatible h hr (hf.of_le (by norm_num)) (fun i => (hc i).of_le (by norm_num)) hz) ht

/-- The same result when the only additional algorithmic information
is the local rule for retaining or increasing the penalty. -/
theorem full_and_superlinear_of_reuse (h : Regular q p) (hr : ReusePassing p jump)
    (hf : ContDiff ℝ 2 q.objective) (hc : ∀ i, ContDiff ℝ 2 (q.constraint i))
    (hz : Tendsto p.sourceIterate atTop (nhds z))
    (ht : HasSuperlinearlyConvergentStep p.sourceIterate p.sourceSearchDirection z) :
    (∀ᶠ i in atTop, p.sourceIterate (i+1) =
      p.sourceIterate i + p.sourceSearchDirection i) ∧
      HasQSuperlinearConvergenceTo p.sourceIterate z := by
  obtain ⟨_,hp⟩ := h.policy hr hf hc
  exact full_and_superlinear h hp hf hc hz ht

theorem fixed_policy (u : SmoothExactPenaltyMethodRunFor q) :
    u.toSmoothExactPenaltyMethod.PenaltyPolicy 1 0 := by
  exact ⟨zero_lt_one,fun k hk => u.sigma_pos_of_live k hk.1 (hk.2 k hk.1 le_rfl),
    fun k hk => Or.inl (u.sigma_eq_sigmaStart_of_live k hk.1 (hk.2 k hk.1 le_rfl))⟩

end AdaptivePowellYuan
