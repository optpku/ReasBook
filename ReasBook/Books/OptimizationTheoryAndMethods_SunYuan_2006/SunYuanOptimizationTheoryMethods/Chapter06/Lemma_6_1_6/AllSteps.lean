/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_6

/-! The remainder in Lemma 6.1.6 on the entire executed part of a run. -/

noncomputable section

open Filter

variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)

namespace TrustRegionAlgorithm

/-- Lemma 6.1.6 on every attempted step. Continuity on the trial points, including
large rejected steps, gives a bounded extension of the local error on each compact
set. No claim is made about arbitrary entries of a run after it has stopped. -/
theorem trustRegionQuadraticModelErrorBound_allSteps
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [h : TrustRegionAssumptionA0ModelErrorNeighborhood f A.x0 A.subproblem A.s]
    (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ C : ℝ → ℝ, Tendsto C (nhds 0) (nhds 0) ∧
      A.HasQuadraticModelErrorControl M C := by
  obtain ⟨M₀, hM₀, c, hc, δ, hδ, hloc⟩ := A.trustRegionQuadraticModelErrorBound
  obtain ⟨L, hL⟩ := h.hessianOperatorNorm_bounded
  let M := max M₀ L
  let K := closure (lowerLevelSetOn Set.univ f A.x0)
  have hK : IsCompact K := h.levelSet_bounded.isCompact_closure
  obtain ⟨D, ho, hKD, hd⟩ := h.exists_closureTrialNeighborhood
  have hg := (hd.continuousOn_fderiv_of_isOpen ho le_rfl).mono hKD
  let err (p : Point × Point) := f (p.1 + p.2) - f p.1 - fderiv ℝ f p.1 p.2
  have hbound (t : ℝ) : ∃ b, ∀ p ∈ K ×ˢ Metric.closedBall (0 : Point) t, ‖err p‖ ≤ b := by
    apply (hK.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
    exact ((hf.comp (continuous_fst.add continuous_snd)).sub
      (hf.comp continuous_fst)).continuousOn.sub
        ((hg.comp continuous_fst.continuousOn (fun _ hp => hp.1)).clm_apply
          continuous_snd.continuousOn)
  choose b hb using hbound
  let C := fun t => if t < δ then c t else b t / t
  refine ⟨M, hM₀.trans (le_max_left _ _), C, hc.congr' ?_, ?_⟩
  · filter_upwards [gt_mem_nhds hδ] with t ht using (if_pos ht).symm
  intro k hk
  by_cases hs : ‖A.s k‖ < δ
  · simp only [C, if_pos hs]
    apply (hloc k hk hs).trans
    have hle : M₀ ≤ M := le_max_left _ _
    gcongr
  · have ht : 0 < ‖A.s k‖ := hδ.trans_le (le_of_not_gt hs)
    have hx : A.x k ∈ K := subset_closure
      (A.iterate_mem_lowerLevelSetOn_of_allActivePrefix le_rfl hk)
    have hbk := hb ‖A.s k‖ (A.x k, A.s k) ⟨hx, by simp [Metric.mem_closedBall]⟩
    have hdot : fderiv ℝ f (A.x k) (A.s k) = dotProduct (A.g k) (A.s k) := by
      rw [(A.hasGradientAt k).hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply,
        real_inner_comm]
      simpa using EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℝ) (A.s k) (A.g k)
    simp only [err, hdot, Real.norm_eq_abs] at hbk
    simp only [C, if_neg hs, div_mul_cancel₀ _ ht.ne']
    refine (A.modelAgreementError_le_linearizationError_add_quadraticTerm k).trans ?_
    rw [add_comm]
    exact add_le_add (A.quadraticModelMatrixTerm_bound (hessianBound := M)
      (fun i => (hL i).trans (le_max_right _ _)) k) hbk

end TrustRegionAlgorithm
