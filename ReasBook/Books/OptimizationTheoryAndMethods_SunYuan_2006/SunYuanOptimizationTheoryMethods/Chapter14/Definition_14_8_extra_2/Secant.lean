/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Calculus.LipschitzSegment
import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_8_extra_2.Core

noncomputable section

open Filter Metric Set Topology
open scoped GeneralizedJacobian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {s : Set E} {K : NNReal} {x u : E}

/-- Near a point of local Lipschitz continuity all regular derivatives eventually
belong to any open set containing the generalized Jacobian. -/
theorem LipschitzOnWith.eventually_fderiv_mem (hf : LipschitzOnWith K f s)
    (hx : x ∈ interior s) {U : Set (E →L[ℝ] F)} (ho : IsOpen U)
    (hu : (∂ f) x ⊆ U) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z → fderiv ℝ f z ∈ U := by
  by_contra hn
  rw [not_eventually] at hn
  let B := {z | ¬ (DifferentiableAt ℝ f z → fderiv ℝ f z ∈ U)}
  have hm : x ∈ closure B := mem_closure_iff_frequently.mpr hn
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.mp hm
  have hb : ∀ᶠ i in atTop, fderiv ℝ f (z i) ∈ closedBall (0 : E →L[ℝ] F) (K : ℝ) := by
    filter_upwards [hlim.eventually (isOpen_interior.eventually_mem hx)] with i hi
    simpa [Metric.mem_closedBall] using
      norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hi) hf
  obtain ⟨A, -, φ, hφ, ha⟩ := (isCompact_closedBall _ _).tendsto_subseq' hb.frequently
  have hA : A ∈ (∂ f) x := by
    rw [mem_generalizedJacobian_iff]
    exact subset_convexHull ℝ _ ⟨z ∘ φ, hlim.comp hφ.tendsto_atTop,
      fun i => (Classical.not_imp.mp (hz (φ i))).1, ha⟩
  obtain ⟨i, hi⟩ := (ha.eventually (ho.eventually_mem (hu hA))).exists
  exact (Classical.not_imp.mp (hz (φ i))).2 hi

/-- A bound for all generalized Jacobians along the ray yields a matching
bound for the secant, including when the whole ray is an exceptional set. -/
theorem LipschitzOnWith.norm_sub_segment_le_of_generalizedJacobian
    (hf : LipschitzOnWith K f s) {t c : ℝ} {w : F} (ht : 0 < t) (hc : 0 ≤ c)
    (hmem : ∀ a ∈ Icc 0 t, x + a • u ∈ interior s)
    (hd : ∀ a ∈ Ioc 0 t, ∀ A ∈ (∂ f) (x + a • u), ‖A u - w‖ ≤ c) :
    ‖f (x + t • u) - f x - t • w‖ ≤ t * c := by
  by_contra! h
  obtain ⟨b, hb, hb'⟩ := exists_between ((lt_div_iff₀ ht).mpr (by rwa [mul_comm] : c * t < _))
  refine (not_le_of_gt ((lt_div_iff₀ ht).mp hb')) ?_
  rw [mul_comm b]
  refine hf.norm_sub_segment_le ht (hc.trans hb.le) hmem ?_
  intro a ha
  have he := hf.eventually_fderiv_mem (hmem a ⟨ha.1.le, ha.2⟩)
    (U := {A : E →L[ℝ] F | ‖A u - w‖ < b}) (isOpen_lt (by fun_prop) continuous_const)
    (fun A hA => (hd _ ha _ hA).trans_lt hb)
  filter_upwards [he] with z hz hreg
  exact le_of_lt (hz hreg)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Uniform control of every admissible selection over a product neighborhood. -/
theorem hasSemismoothLinearizationLimit.eventually_eval {w : F}
    (h : hasSemismoothLinearizationLimit f x u w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : E × ℝ in 𝓝 u ×ˢ 𝓝[>] (0 : ℝ),
      ∀ A ∈ (∂ f) (x + p.2 • p.1), ‖A p.1 - w‖ < ε := by
  have he : ∀ᶠ q in semismoothSelectionFilter f x u, ‖semismoothLinearization q - w‖ < ε :=
    by simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp h ε hε
  rw [semismoothSelectionFilter, inf_comm, eventually_inf_principal, eventually_comap] at he
  exact he.mono fun p hp A hA => hp (A, p) rfl hA

/-- Equation (14.8.7). In finite dimensions the joint generalized-Jacobian
limit implies the joint difference-quotient limit with the same value. -/
theorem hasSemismoothLinearizationLimit.tendsto_quotient {w : F}
    (h : hasSemismoothLinearizationLimit f x u w) (hlip : LocallyLipschitzAt f x) :
    Tendsto (semismoothDifferenceQuotient f x) (𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 w) := by
  obtain ⟨r, hr, K, hf⟩ := locallyLipschitzAt_iff.mp hlip
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht0 : Tendsto (fun p : E × ℝ => p.2) (𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have ht : Tendsto (fun p : E × ℝ => x + p.2 • p.1)
      (𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (ht0.smul tendsto_fst)
  obtain ⟨U, hu, T, hT, hgood⟩ := mem_prod_iff.mp
    ((h.eventually_eval (half_pos hε)).and (ht.eventually (ball_mem_nhds x hr)))
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.mp hT
  filter_upwards [prod_mem_prod hu (Ioo_mem_nhdsGT hδ)] with p hp
  rcases p with ⟨v, t⟩
  obtain ⟨hv, htpos, htδ⟩ := hp
  have hpair (a : ℝ) (ha : a ∈ Ioc 0 t) : (v, a) ∈ U ×ˢ T := by
    refine ⟨hv, hd ⟨mem_ball.mpr ?_, ha.1⟩⟩
    simpa [Real.dist_eq, abs_of_pos ha.1] using ha.2.trans_lt htδ
  have hmem (a : ℝ) (ha : a ∈ Icc 0 t) : x + a • v ∈ interior (closedBall x r) := by
    apply interior_maximal ball_subset_closedBall isOpen_ball
    rcases ha.1.eq_or_lt with h0 | hpos
    · simpa [← h0] using mem_ball_self hr (x := x)
    exact (hgood (hpair a ⟨hpos, ha.2⟩)).2
  have he := hf.norm_sub_segment_le_of_generalizedJacobian (w := w) htpos
    (half_pos hε).le hmem (fun a ha A hA => ((hgood (hpair a ha)).1 A hA).le)
  rw [dist_eq_norm, semismoothDifferenceQuotient_apply, one_div,
    ← show t⁻¹ • (t • w) = w from inv_smul_smul₀ htpos.ne' w,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos htpos,
    inv_mul_lt_iff₀ htpos]
  exact he.trans_lt (mul_lt_mul_of_pos_left (half_lt_self hε) htpos)

theorem SemismoothAt.existsCommonLimitFinite (hf : SemismoothAt f x) (u : E) :
    ∃ w, hasSemismoothLinearizationLimit f x u w ∧
      Tendsto (semismoothDifferenceQuotient f x) (𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 w) := by
  obtain ⟨w, hw⟩ := hf.exists_linearization_limit u
  exact ⟨w, hw, hw.tendsto_quotient hf.toLocallyLipschitzAt⟩
