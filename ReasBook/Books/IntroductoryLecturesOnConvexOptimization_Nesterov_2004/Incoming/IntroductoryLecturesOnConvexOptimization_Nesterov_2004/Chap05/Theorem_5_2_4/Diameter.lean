/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Y. Nesterov, Lectures on Convex Optimization, pp. 362–363.
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_4.Core

open SelfConcordantPathFollowingProcess

open InnerProductSpace
open scoped Gradient NewtonDecrement HessianLocalNorm SelfConcordantAuxiliaryFunction

noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {dom : Set E} {f : E → ℝ} {Mf : NNRealˣ} [hs : IsSelfConcordantOnWith dom (Mf : NNReal) f]
  [HasPositiveDefiniteHessianOn dom f] [Fact (ClosedConvexFunction (fenchelPrimalExtension dom f))]

private theorem sqrt_pairing_le (H : E →L[ℝ] E) (v : E) :
    Real.sqrt (inner ℝ v (H v)) ≤ (‖H‖ + 1) * ‖v‖ := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ‖v‖ * ‖H v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖H‖ * ‖v‖) := mul_le_mul_of_nonneg_left (H.le_opNorm v) (norm_nonneg _)
    _ = ‖H‖ * ‖v‖ ^ 2 := by ring
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg H]) (sq_nonneg _)

include hs

private theorem norm_le_scaled_local {x : E} (hx : x ∈ dom) (v : E) :
    ‖v‖ ≤ (‖(hessian f x).inverse‖ + 1) * ‖v‖[f; x] := by
  have hd : (hessian f x).det ≠ 0 := HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem hx
  have he := abs_toDual_apply_le_dualLocalNorm_mul_hessianLocalNorm
    (Mf := Mf) (v := v) (z := v) hx hd
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _),
    HessianDualLocalNorm.ofDetNeZero_def, LinearIsometryEquiv.symm_apply_apply,
    InnerProductSpace.toDual_apply_apply] at he
  have hr := hessianLocalNorm_nonneg f x v
  rcases (norm_nonneg v).eq_or_lt with h | h
  · rw [← h]; positivity
  · apply le_of_mul_le_mul_left _ h
    have hle := mul_le_mul_of_nonneg_right (sqrt_pairing_le (hessian f x).inverse v) hr
    linarith only [he, hle]

/-- A minimizer gives a bound on the initial sublevel in its own Hessian norm. -/
theorem scaled_local_distance_to_minimizer_le_inverse
    (y0 xStar : dom) (hmin : IsMinOn f dom (xStar : E)) {z : E}
    (hz : z ∈ dom) (hle : f z ≤ f y0) :
    (Mf : ℝ) * ‖z - xStar‖[f; (xStar : E)] ≤
      (selfConcordantOmegaInverse ((Mf : ℝ)^2 * (f y0 - f xStar)) : ℝ) := by
  have hM : 0 < (Mf : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero Mf))
  have hg := gradient_eq_zero_at_selfconcordant_minimizer hs.isOpen_domain xStar hmin
  have h := selfConcordant_taylorLowerBound_fromBaseByLocalDistance_nonzero
    (g := f) (Units.ne_zero Mf) xStar.2 hz
  dsimp only [selfConcordantOmega, selfConcordantOmegaArg] at h
  rw [hg, inner_zero_left, add_zero] at h
  have he := mul_le_mul_of_nonneg_left (h.trans hle) (sq_nonneg (Mf : ℝ))
  rw [mul_add, ← mul_assoc _ (1 / _), mul_one_div_cancel (by positivity), one_mul] at he
  apply le_selfConcordantOmegaInverse (mul_nonneg hM.le (hessianLocalNorm_nonneg _ _ _))
  linarith only [he]

/-- The supremum defining D is bounded, so its use does not depend on the
totalization of the real supremum outside the bounded case. -/
theorem pathFollowingLevelSetDiameter_ge (y0 xStar : dom) (hmin : IsMinOn f dom (xStar : E))
    {x y : E} (hx : x ∈ dom) (hy : y ∈ dom) (hx0 : f x ≤ f y0) (hy0 : f y ≤ f y0) :
    ‖x - y‖[f; (y0 : E)] ≤ pathFollowingLevelSetDiameter f y0 := by
  let B := (selfConcordantOmegaInverse ((Mf : ℝ)^2 * (f y0 - f xStar)) : ℝ)
  let R := (‖(hessian f (xStar : E)).inverse‖ + 1) * (B / (Mf : ℝ))
  have hM : 0 < (Mf : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero Mf))
  have hb : ∀ z ∈ dom, f z ≤ f y0 → ‖z - xStar‖ ≤ R := by
    intro z hz hle
    refine (norm_le_scaled_local (Mf := Mf) (f := f) xStar.2 _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [le_div_iff₀ hM, mul_comm]
    exact scaled_local_distance_to_minimizer_le_inverse (Mf := Mf) y0 xStar hmin hz hle
  rw [pathFollowingLevelSetDiameter_def]
  apply le_csSup
  · refine ⟨(‖hessian f (y0 : E)‖ + 1) * (R + R), ?_⟩
    rintro _ ⟨⟨v,w⟩, ⟨hv,hw,hv₀,hw₀⟩,rfl⟩
    change ‖v - w‖[f; (y0 : E)] ≤ _
    rw [hessianLocalNorm_def]
    refine (sqrt_pairing_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← sub_sub_sub_cancel_right v w (xStar : E)]
    exact (norm_sub_le _ _).trans (add_le_add (hb v hv hv₀) (hb w hw hw₀))
  · exact ⟨(x,y), ⟨hx,hy,hx0,hy0⟩, rfl⟩

lemma pathFollowingLevelSetDiameter_pos_of_scaled_suboptimality_pos
    (y0 : dom) (xStar : E) (hxStar : xStar ∈ dom) (hmin : IsMinOn f dom xStar)
    (hscaled : 0 < selfConcordantScaledSuboptimality f (Mf : NNReal) (y0 : E) (f xStar)) :
    0 < pathFollowingLevelSetDiameter f y0 := by
  have hne : (y0 : E) ≠ xStar := by
    intro he
    simp [selfConcordantScaledSuboptimality, he] at hscaled
  refine lt_of_lt_of_le ?_ (pathFollowingLevelSetDiameter_ge (Mf := Mf)
    y0 ⟨xStar,hxStar⟩ hmin y0.2 hxStar le_rfl (hmin y0.2))
  rw [hessianLocalNorm_def]
  exact Real.sqrt_pos.mpr (HasPositiveDefiniteHessianOn.posdef y0.2 (sub_ne_zero.mpr hne))

end
