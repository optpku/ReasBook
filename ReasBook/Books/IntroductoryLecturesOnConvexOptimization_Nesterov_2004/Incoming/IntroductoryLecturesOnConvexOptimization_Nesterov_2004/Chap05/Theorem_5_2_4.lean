/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_4.Gap

/-! Theorem 5.2.4, pp. 362–363. We give the finite-prefix theorem first.
A direct comparison of the tilted objective at the last iterate and at the
minimizer avoids assuming either the existence of an entire central path or
forward invariance of the Newton region under a tilted Newton update. -/

open scoped Gradient NewtonDecrement IntermediateNewtonQuadraticConvergenceRegion
open SelfConcordantPathFollowingProcess SelfConcordantPathFollowingSegment

noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {dom : Set E} {f : E → ℝ} {Mf : NNRealˣ} [IsSelfConcordantOnWith dom (Mf : NNReal) f]
  [HasPositiveDefiniteHessianOn dom f] [Fact (ClosedConvexFunction (fenchelPrimalExtension dom f))]

/-- For any finite run of (5.2.16), the explicit threshold (5.2.22)
guarantees that the terminal iterate belongs to the quadratic convergence region. -/
theorem SelfConcordantPathFollowingSegment.mem_quadratic_region
    {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 0.23) (y0 xStar : dom)
    (hmin : IsMinOn f dom (xStar : E)) {N : ℕ}
    (p : SelfConcordantPathFollowingSegment f Mf y0 τ N)
    (hN : pathFollowingQuadraticRegionEntryBound f (Mf : NNReal) y0 xStar τ ≤ (N : ℝ)) :
    p.y N ∈ 𝒟[f | dom, Mf] := by
  rw [mem_intermediateNewtonQuadraticConvergenceRegion_iff (p.mem_domain N)]
  by_contra! hlarge
  have hM : 0 < (Mf : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero Mf))
  have hw := p.weight_lower ht.le hu hlarge
  have hp : ∀ k < N, 0 < p.weight k := fun k hk => lt_of_lt_of_le (by norm_num) (hw k hk.le)
  have hdrop : ∀ k < N, pathFollowingKappa τ * p.weight k ≤
      (Mf : ℝ)^2 * (f (p.y k) - f (p.y (k+1))) :=
    fun k hk => p.weighted_drop ht.le hu k hk (hw k hk.le)
  have hdecay := p.decay_of_drops ht.le hu y0 xStar hmin hp hdrop
  have hlev : f (p.y N) ≤ f y0 := by
    have hstep : ∀ k ≤ N, f (p.y k) ≤ f y0 := by
      intro k hk
      induction k with
      | zero => rw [p.y_zero]
      | succ k ih =>
        have hn : k < N := hk
        have hκ := (parameter_bounds ht.le hu).2.2.1
        have h0 := (mul_nonneg hκ (hp k hn).le).trans (hdrop k hn)
        exact (sub_nonneg.mp (nonneg_of_mul_nonneg_right h0 (by positivity))).trans (ih hn.le)
    exact hstep N le_rfl
  let β := pathFollowingCenteringBeta τ
  let v := (1 - β) * (1 - 2 * β) / 2
  let c := v - Real.log (1 + v)
  let D := (Mf : ℝ)^2 * (f y0 - f xStar)
  let P := (Mf : ℝ) * pathFollowingLevelSetDiameter f y0 * (selfConcordantOmegaInverse D : ℝ)
  obtain ⟨hb, hub, ha⟩ := entry_parameters ht hu
  obtain ⟨hc, hm⟩ := entry_margin hb hub
  have hhalf : 1 / 2 ≤ (Mf : ℝ) * λ[f; p.y N | p.mem_domain N] := by
    linarith [(div_le_iff₀ (by positivity : 0 < 2 * (Mf : ℝ))).mp hlarge]
  have hl : 1 / 2 - Real.log (1 + 1 / 2) ≤ (Mf : ℝ)^2 * (f (p.y N) - f xStar) := by
    refine le_trans ?_ (selfConcordant_omega_decrement_le_scaled_gap
      (M := Mf) (p.mem_domain N) xStar hmin)
    exact SelfConcordantAuxiliaryFunction.strictMonoOn_omega.monotoneOn
      (show 0 ≤ (1 : ℝ) / 2 by norm_num) (by exact le_trans (by norm_num) hhalf) hhalf
  have hd : 0 < D := by
    have hlog := Real.log_lt_sub_one_of_pos
      (by norm_num : (0 : ℝ) < 1 + 1 / 2) (by norm_num)
    unfold D
    linarith only [hlog, hl, mul_le_mul_of_nonneg_left hlev (sq_nonneg (Mf : ℝ))]
  have hbig : c < (p.t N : ℝ) * P := by
    have hgap := p.terminal_gap ht hu xStar hmin hlev
    exact lt_of_add_lt_add_left ((add_comm _ _).trans_lt ((hm.trans_le hl).trans_le hgap))
  have hP : 0 < P :=
    pos_of_mul_pos_right (hc.trans hbig) (p.t N).2.1
  have hsmall := time_threshold (c := c) (P := P) (D := D) hc hP ha hd hdecay hN
  exact hbig.not_ge ((le_div_iff₀ hP).mp hsmall)

/-- Theorem 5.2.4 for a trajectory defined at all indices. -/
theorem selfConcordantPathFollowing_mem_intermediateNewtonQuadraticConvergenceRegion_of_large_index
    {τ : ℝ} (ht : 0 < τ) (htau : τ ≤ 0.23) (y0 xStar : dom)
    (hmin : IsMinOn f dom (xStar : E))
    (process : SelfConcordantPathFollowingProcess f Mf y0 τ) {N : ℕ}
    (hN : pathFollowingQuadraticRegionEntryBound f (Mf : NNReal) y0 xStar τ ≤ (N : ℝ)) :
    process.y N ∈ 𝒟[f | dom, Mf] :=
  (process.prefix N).mem_quadratic_region ht htau y0 xStar hmin hN

end
